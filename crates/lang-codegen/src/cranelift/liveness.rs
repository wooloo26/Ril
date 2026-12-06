use std::collections::{BTreeSet, HashMap};

use cranelift_codegen::ir::{self, InstBuilder as _, Value, types};
use cranelift_frontend::FunctionBuilder;
use lang_mir::{BlockId, Instruction, Register, Target, Terminator};

use super::{Result, diagnostic};

/// Maps each GC-managed MIR register and stack slot to its compact offset inside the
/// function's intrusive stack-allocated `RootFrame` (`[prev: 8B | count: 8B | slots: N*8B]`).
pub(super) struct RootLayout {
    reg_slot: Vec<Option<i32>>,
    stack_slot_base: usize,
    pub(super) total_slots: usize,
}

impl RootLayout {
    pub(super) fn build(
        function: &lang_mir::Function,
        order: &[BlockId],
        fn_nounwind: &[bool],
    ) -> Self {
        let (live_at_safepoint, live_in) = compute_safepoint_liveness(function, order, fn_nounwind);
        let gc_regs: Vec<Register> = live_at_safepoint
            .into_iter()
            .filter(|r| {
                function
                    .reg_types
                    .get(r.0)
                    .is_some_and(|ty| ty.is_gc_managed())
            })
            .collect();

        let mut reg_slot = vec![None; function.registers];
        let mut num_colors = 0usize;
        if !gc_regs.is_empty() {
            let mut reg_to_idx: HashMap<Register, usize> = HashMap::with_capacity(gc_regs.len());
            for (i, &r) in gc_regs.iter().enumerate() {
                reg_to_idx.insert(r, i);
            }
            let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); gc_regs.len()];
            fn add_clique(adj: &mut [BTreeSet<usize>], nodes: &[usize]) {
                for (i, &a) in nodes.iter().enumerate() {
                    for &b in nodes.iter().skip(i + 1) {
                        if a != b {
                            if let Some(s) = adj.get_mut(a) {
                                s.insert(b);
                            }
                            if let Some(s) = adj.get_mut(b) {
                                s.insert(a);
                            }
                        }
                    }
                }
            }
            fn add_star(
                adj: &mut [BTreeSet<usize>],
                reg_to_idx: &HashMap<Register, usize>,
                center: usize,
                others: &BTreeSet<Register>,
            ) {
                for r in others {
                    if let Some(&b) = reg_to_idx.get(r)
                        && b != center
                    {
                        if let Some(s) = adj.get_mut(center) {
                            s.insert(b);
                        }
                        if let Some(s) = adj.get_mut(b) {
                            s.insert(center);
                        }
                    }
                }
            }

            // Build Chaitin interference graph across safepoints and register definitions.
            let mut scratch = Vec::new();
            for &bid in order {
                let Some(block) = function.blocks.get(bid.0) else {
                    continue;
                };
                let mut live = BTreeSet::new();
                let mut add_succ = |succ: BlockId| {
                    if let Some(succ_live) = live_in.get(&succ) {
                        live.extend(succ_live.iter().copied());
                    }
                    if let Some(succ_block) = function.blocks.get(succ.0) {
                        for p in &succ_block.params {
                            live.remove(p);
                        }
                    }
                };
                match &block.terminator {
                    Some(Terminator::Jump(target, args)) => {
                        add_succ(*target);
                        live.extend(args.iter().copied());
                    }
                    Some(Terminator::Branch { condition, yes, no }) => {
                        add_succ(*yes);
                        add_succ(*no);
                        live.insert(*condition);
                    }
                    Some(Terminator::Invoke {
                        target,
                        arguments,
                        normal,
                        unwind,
                        cleanup,
                        ..
                    }) => {
                        add_succ(*normal);
                        if *cleanup || target_can_unwind(target, fn_nounwind) {
                            add_succ(*unwind);
                        }
                        live.extend(arguments.iter().copied());
                        match target {
                            Target::FunctionWithEnv { environment, .. } => {
                                live.insert(*environment);
                            }
                            Target::Indirect {
                                address,
                                environment,
                            } => {
                                live.insert(*address);
                                live.insert(*environment);
                            }
                            Target::Function(_) | Target::Runtime(_) | Target::Draft(_) => {}
                        }
                        if target_is_safepoint(target) {
                            scratch.clear();
                            scratch.extend(live.iter().filter_map(|r| reg_to_idx.get(r).copied()));
                            add_clique(&mut adj, &scratch);
                        }
                    }
                    Some(Terminator::Return(reg)) => {
                        live.insert(*reg);
                    }
                    Some(Terminator::Unreachable) | None => {}
                }

                for (dst, inst) in block.instructions.iter().rev() {
                    if let Some(&d_idx) = reg_to_idx.get(dst) {
                        add_star(&mut adj, &reg_to_idx, d_idx, &live);
                    }
                    live.remove(dst);
                    inst.visit_reads(|r| {
                        live.insert(r);
                    });
                    if inst_is_safepoint(inst) {
                        scratch.clear();
                        scratch.extend(live.iter().filter_map(|r| reg_to_idx.get(r).copied()));
                        add_clique(&mut adj, &scratch);
                    }
                }

                // Block parameters are defined simultaneously at block entry.
                scratch.clear();
                for p in &block.params {
                    if let Some(&p_idx) = reg_to_idx.get(p) {
                        add_star(&mut adj, &reg_to_idx, p_idx, &live);
                        scratch.push(p_idx);
                    }
                }
                add_clique(&mut adj, &scratch);
            }

            // Greedy first-fit graph coloring ordered by descending degree.
            let mut nodes: Vec<usize> = (0..gc_regs.len()).collect();
            nodes.sort_by(|&a, &b| {
                let da = adj.get(a).map_or(0, BTreeSet::len);
                let db = adj.get(b).map_or(0, BTreeSet::len);
                db.cmp(&da).then_with(|| a.cmp(&b))
            });
            let mut colors: Vec<Option<usize>> = vec![None; gc_regs.len()];
            let mut used = Vec::new();
            for node in nodes {
                used.clear();
                if let Some(neighbors) = adj.get(node) {
                    for &nbr in neighbors {
                        if let Some(Some(c)) = colors.get(nbr) {
                            if *c >= used.len() {
                                used.resize(c + 1, false);
                            }
                            if let Some(slot) = used.get_mut(*c) {
                                *slot = true;
                            }
                        }
                    }
                }
                let color = used.iter().position(|&taken| !taken).unwrap_or(used.len());
                if let Some(slot) = colors.get_mut(node) {
                    *slot = Some(color);
                }
                if color + 1 > num_colors {
                    num_colors = color + 1;
                }
            }
            for (idx, &r) in gc_regs.iter().enumerate() {
                if let Some(Some(color)) = colors.get(idx)
                    && let Some(entry) = reg_slot.get_mut(r.0)
                    && let Ok(offset) = i32::try_from(16 + color * 8)
                {
                    *entry = Some(offset);
                }
            }
        }
        let stack_slot_base = num_colors;
        let total_slots = num_colors + function.stack_slots;
        Self {
            reg_slot,
            stack_slot_base,
            total_slots,
        }
    }

    pub(super) fn reg_offset(&self, reg: Register) -> Option<i32> {
        self.reg_slot.get(reg.0).copied().flatten()
    }

    pub(super) fn stack_offset(&self, slot: usize) -> Result<i32> {
        i32::try_from(16 + (self.stack_slot_base + slot) * 8).map_err(diagnostic)
    }
}

pub(super) fn target_can_unwind(target: &Target, fn_nounwind: &[bool]) -> bool {
    match target {
        Target::Function(id) | Target::FunctionWithEnv { function: id, .. } => {
            !fn_nounwind.get(id.0).copied().unwrap_or(false)
        }
        Target::Runtime(name) => !lang_mir::runtime_is_nounwind(name),
        Target::Indirect { .. } | Target::Draft(_) => true,
    }
}

fn target_is_safepoint(target: &Target) -> bool {
    match target {
        Target::Runtime(name) => !matches!(
            *name,
            "lrt_is_tag"
                | "lrt_is_tag_id"
                | "lrt_register_tag"
                | "lrt_register_shape"
                | "lrt_f64_unbox"
                | "lrt_to_f64_raw"
                | "lrt_f64_rem_raw"
                | "lrt_f64_array_get"
                | "lrt_record_get_f64"
                | "lrt_len"
                | "lrt_closure_address"
                | "lrt_closure_environment"
                | "lrt_handler_pop"
                | "lrt_handler_enter_fn"
                | "lrt_handler_leave_fn"
                | "lrt_cleanup_enter"
                | "lrt_cleanup_leave"
                | "lrt_write_barrier"
                | "lrt_array_swap"
                | "lrt_map_contains"
                | "lrt_str_starts_with"
                | "lrt_str_ends_with"
                | "lrt_print"
                | "lrt_eprint"
        ),
        Target::Function(_)
        | Target::FunctionWithEnv { .. }
        | Target::Indirect { .. }
        | Target::Draft(_) => true,
    }
}

fn inst_is_safepoint(inst: &Instruction) -> bool {
    matches!(
        inst,
        Instruction::Float(_)
            | Instruction::BoxF64(_)
            | Instruction::Integer(_)
            | Instruction::Text(_)
            | Instruction::Bytes(_)
            | Instruction::StaticText(_)
            | Instruction::StaticBytes(_)
            | Instruction::IntBinOp {
                op: lang_mir::IntBinOp::Add
                    | lang_mir::IntBinOp::Sub
                    | lang_mir::IntBinOp::Mul
                    | lang_mir::IntBinOp::Div
                    | lang_mir::IntBinOp::Rem
                    | lang_mir::IntBinOp::BitAnd
                    | lang_mir::IntBinOp::BitOr
                    | lang_mir::IntBinOp::BitXor
                    | lang_mir::IntBinOp::Shl
                    | lang_mir::IntBinOp::Shr,
                ..
            }
            | Instruction::IntUnaryOp { .. }
    )
}

/// Backward dataflow liveness analysis finding every register live at or across any safepoint.
fn compute_safepoint_liveness(
    function: &lang_mir::Function,
    order: &[BlockId],
    fn_nounwind: &[bool],
) -> (BTreeSet<Register>, HashMap<BlockId, BTreeSet<Register>>) {
    let mut live_in: HashMap<BlockId, BTreeSet<Register>> = HashMap::new();
    let mut at_safepoint = BTreeSet::new();

    for _ in 0..=order.len().saturating_add(4) {
        let mut changed = false;
        for &bid in order.iter().rev() {
            let Some(block) = function.blocks.get(bid.0) else {
                continue;
            };
            let mut live = BTreeSet::new();
            let mut add_succ = |succ: BlockId| {
                if let Some(succ_live) = live_in.get(&succ) {
                    live.extend(succ_live.iter().copied());
                }
                if let Some(succ_block) = function.blocks.get(succ.0) {
                    for p in &succ_block.params {
                        live.remove(p);
                    }
                }
            };
            match &block.terminator {
                Some(Terminator::Jump(target, args)) => {
                    add_succ(*target);
                    live.extend(args.iter().copied());
                }
                Some(Terminator::Branch { condition, yes, no }) => {
                    add_succ(*yes);
                    add_succ(*no);
                    live.insert(*condition);
                }
                Some(Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    unwind,
                    cleanup,
                    ..
                }) => {
                    add_succ(*normal);
                    if *cleanup || target_can_unwind(target, fn_nounwind) {
                        add_succ(*unwind);
                    }
                    live.extend(arguments.iter().copied());
                    match target {
                        Target::FunctionWithEnv { environment, .. } => {
                            live.insert(*environment);
                        }
                        Target::Indirect {
                            address,
                            environment,
                        } => {
                            live.insert(*address);
                            live.insert(*environment);
                        }
                        Target::Function(_) | Target::Runtime(_) | Target::Draft(_) => {}
                    }
                    if target_is_safepoint(target) {
                        at_safepoint.extend(live.iter().copied());
                    }
                }
                Some(Terminator::Return(reg)) => {
                    live.insert(*reg);
                }
                Some(Terminator::Unreachable) | None => {}
            }

            for (dst, inst) in block.instructions.iter().rev() {
                live.remove(dst);
                inst.visit_reads(|r| {
                    live.insert(r);
                });
                if inst_is_safepoint(inst) {
                    at_safepoint.extend(live.iter().copied());
                }
            }

            let prev = live_in.entry(bid).or_default();
            if *prev != live {
                *prev = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    (at_safepoint, live_in)
}

pub(super) fn store_root(
    builder: &mut FunctionBuilder<'_>,
    root_frame: Option<ir::StackSlot>,
    root_layout: &RootLayout,
    register: Register,
    value: Value,
) {
    if let (Some(frame), Some(offset)) = (root_frame, root_layout.reg_offset(register)) {
        builder.ins().stack_store(types::I64, value, frame, offset);
    }
}

pub(super) fn reachable(function: &lang_mir::Function) -> Result<Vec<BlockId>> {
    let mut order = Vec::new();
    let mut visited = BTreeSet::new();
    let mut todo = vec![(BlockId(0), false)];
    while let Some((id, finished)) = todo.pop() {
        if finished {
            order.push(id);
        } else if visited.insert(id) {
            let block = function
                .blocks
                .get(id.0)
                .ok_or_else(|| diagnostic("MIR jump target is invalid"))?;
            let terminator = block
                .terminator
                .as_ref()
                .ok_or_else(|| diagnostic("MIR block is unterminated"))?;
            todo.push((id, true));
            for succ in terminator.successors() {
                todo.push((succ, false));
            }
        }
    }
    order.reverse();
    Ok(order)
}
