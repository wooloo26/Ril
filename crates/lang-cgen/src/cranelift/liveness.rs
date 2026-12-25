use std::collections::{BTreeSet, HashMap};

use cranelift_codegen::ir::{self, InstBuilder as _, Value, types};
use cranelift_frontend::FunctionBuilder;
use lang_abi::ops::InlineKind;
use lang_mir::{BlockId, Instruction, MirTy, Register, Target, Terminator};

use super::{Result, diagnostic};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum ColdSite {
    Inst(BlockId, usize),
    Term(BlockId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SafepointKind {
    None,
    Cold,
    Hot,
}

/// Maps each GC-managed MIR register and stack slot to its compact offset inside the
/// function's intrusive stack-allocated `RootFrame` (`[prev: 8B | count: 8B | slots: N*8B]`).
///
/// Registers live across any hot safepoint are spilled eagerly at their definition site
/// (`reg_offset`); registers live *only* across inline cold-path safepoints skip def-site
/// spills and are instead spilled lazily inside those cold `slow_block`s (`cold_spills`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SlotLoc {
    Gc(i32),
    Raw(i32, ir::Type),
}

pub(super) struct RootLayout {
    hot_reg_slot: Vec<Option<i32>>,
    cold_spills: HashMap<ColdSite, Vec<(Register, i32)>>,
    stack_slot_locs: Vec<SlotLoc>,
    pub(super) total_slots: usize,
    pub(super) raw_slots: usize,
}

impl RootLayout {
    pub(super) fn build(
        function: &lang_mir::Function,
        order: &[BlockId],
        fn_nounwind: &[bool],
        fn_may_alloc: &[bool],
    ) -> Self {
        let liveness = compute_safepoint_liveness(function, order, fn_nounwind, fn_may_alloc);
        let is_gc = |r: Register| {
            function
                .reg_types
                .get(r.0)
                .is_some_and(|ty| ty.is_gc_managed())
        };
        let mut all_gc: BTreeSet<Register> = BTreeSet::new();
        for &r in liveness
            .hot_at_safepoint
            .iter()
            .chain(liveness.cold_at_safepoint.iter())
        {
            if is_gc(r) {
                all_gc.insert(r);
            }
        }
        let gc_regs: Vec<Register> = all_gc.into_iter().collect();

        let mut all_reg_slot = vec![None; function.registers];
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
                    if let Some(succ_live) = liveness.live_in.get(&succ) {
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
                            Target::Function(_)
                            | Target::Runtime(_)
                            | Target::Draft(_)
                            | Target::Foreign(_) => {}
                        }
                        if target_safepoint_kind(target, arguments.len(), *cleanup, fn_may_alloc)
                            != SafepointKind::None
                        {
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
                    if inst_safepoint_kind(function, *dst, inst) != SafepointKind::None {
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
                    && let Some(entry) = all_reg_slot.get_mut(r.0)
                    && let Ok(offset) = i32::try_from(16 + color * 8)
                {
                    *entry = Some(offset);
                }
            }
        }
        let mut hot_reg_slot = vec![None; function.registers];
        for &r in &liveness.hot_at_safepoint {
            if let (Some(slot), Some(offset)) = (
                hot_reg_slot.get_mut(r.0),
                all_reg_slot.get(r.0).copied().flatten(),
            ) {
                *slot = Some(offset);
            }
        }
        let mut cold_spills = HashMap::new();
        for (site, live_regs) in liveness.cold_site_live {
            let mut spills = Vec::new();
            for r in live_regs {
                if !liveness.hot_at_safepoint.contains(&r)
                    && let Some(offset) = all_reg_slot.get(r.0).copied().flatten()
                {
                    spills.push((r, offset));
                }
            }
            if !spills.is_empty() {
                cold_spills.insert(site, spills);
            }
        }
        let mut gc_slot_idx = num_colors;
        let mut raw_slot_idx = 0usize;
        let mut stack_slot_locs = Vec::with_capacity(function.stack_slots.len());
        for &ty in &function.stack_slots {
            if ty.is_gc_managed() {
                let offset = i32::try_from(16 + gc_slot_idx * 8).unwrap_or(0);
                gc_slot_idx += 1;
                stack_slot_locs.push(SlotLoc::Gc(offset));
            } else {
                let offset = i32::try_from(raw_slot_idx * 8).unwrap_or(0);
                let clif_ty = match ty {
                    MirTy::RawF64 => types::F64,
                    MirTy::RawF32 => types::F32,
                    _ => types::I64,
                };
                raw_slot_idx += 1;
                stack_slot_locs.push(SlotLoc::Raw(offset, clif_ty));
            }
        }
        Self {
            hot_reg_slot,
            cold_spills,
            stack_slot_locs,
            total_slots: gc_slot_idx,
            raw_slots: raw_slot_idx,
        }
    }

    pub(super) fn reg_offset(&self, reg: Register) -> Option<i32> {
        self.hot_reg_slot.get(reg.0).copied().flatten()
    }

    pub(super) fn cold_spills(&self, site: ColdSite) -> &[(Register, i32)] {
        self.cold_spills.get(&site).map_or(&[], Vec::as_slice)
    }

    pub(super) fn stack_loc(&self, slot: usize) -> Result<SlotLoc> {
        self.stack_slot_locs
            .get(slot)
            .copied()
            .ok_or_else(|| diagnostic(format!("invalid MIR stack slot {slot}")))
    }
}

/// Computes an interprocedural fixpoint marking every MIR function that may directly or
/// transitively allocate or trigger a GC safepoint.
pub(super) fn compute_fn_may_alloc(program: &lang_mir::Program) -> Vec<bool> {
    let mut may_alloc = vec![false; program.functions.len()];
    let mut direct_edges: Vec<Vec<usize>> = vec![Vec::new(); program.functions.len()];

    for (idx, func) in program.functions.iter().enumerate() {
        let mut allocs = false;
        for block in &func.blocks {
            for (dst, inst) in &block.instructions {
                if inst_safepoint_kind(func, *dst, inst) != SafepointKind::None {
                    allocs = true;
                }
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                match target {
                    Target::Function(callee)
                    | Target::FunctionWithEnv {
                        function: callee, ..
                    } => {
                        if let Some(edges) = direct_edges.get_mut(idx) {
                            edges.push(callee.0);
                        }
                    }
                    Target::Runtime(op) => {
                        if op.may_alloc() {
                            allocs = true;
                        }
                    }
                    Target::Indirect { .. } | Target::Draft(_) | Target::Foreign(_) => {
                        allocs = true;
                    }
                }
            }
        }
        if let Some(slot) = may_alloc.get_mut(idx) {
            *slot = allocs;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for idx in 0..may_alloc.len() {
            if may_alloc.get(idx).copied().unwrap_or(true) {
                continue;
            }
            let callee_allocs = direct_edges.get(idx).is_some_and(|edges| {
                edges
                    .iter()
                    .any(|&callee| may_alloc.get(callee).copied().unwrap_or(true))
            });
            if callee_allocs {
                if let Some(slot) = may_alloc.get_mut(idx) {
                    *slot = true;
                }
                changed = true;
            }
        }
    }

    may_alloc
}

pub(super) fn target_can_unwind(target: &Target, fn_nounwind: &[bool]) -> bool {
    match target {
        Target::Function(id) | Target::FunctionWithEnv { function: id, .. } => {
            !fn_nounwind.get(id.0).copied().unwrap_or(false)
        }
        Target::Runtime(op) => !op.is_nounwind(),
        Target::Indirect { .. } | Target::Draft(_) | Target::Foreign(_) => true,
    }
}

fn target_safepoint_kind(
    target: &Target,
    _arity: usize,
    cleanup: bool,
    fn_may_alloc: &[bool],
) -> SafepointKind {
    match target {
        Target::Runtime(op) => {
            if !op.may_alloc() {
                SafepointKind::None
            } else if !cleanup && op.inline_kind() == InlineKind::ColdSafepoint {
                SafepointKind::Cold
            } else {
                SafepointKind::Hot
            }
        }
        Target::Function(id) | Target::FunctionWithEnv { function: id, .. } => {
            if fn_may_alloc.get(id.0).copied().unwrap_or(true) {
                SafepointKind::Hot
            } else {
                SafepointKind::None
            }
        }
        Target::Indirect { .. } | Target::Draft(_) | Target::Foreign(_) => SafepointKind::Hot,
    }
}

fn inst_safepoint_kind(
    function: &lang_mir::Function,
    dst: Register,
    inst: &Instruction,
) -> SafepointKind {
    match inst {
        Instruction::Float(_)
        | Instruction::BoxF64(_)
        | Instruction::Integer(_)
        | Instruction::Text(_)
        | Instruction::Bytes(_)
        | Instruction::StaticText(_)
        | Instruction::StaticBytes(_) => SafepointKind::Hot,
        Instruction::BoxU64(_) | Instruction::BoxI64(_) => SafepointKind::Cold,
        Instruction::IntBinOp { op, left, right } => {
            let both_small = function.reg_types.get(left.0) == Some(&MirTy::SmallInt)
                && function.reg_types.get(right.0) == Some(&MirTy::SmallInt);
            let res_small = function.reg_types.get(dst.0) == Some(&MirTy::SmallInt);
            match op {
                lang_mir::IntBinOp::Eq
                | lang_mir::IntBinOp::Ne
                | lang_mir::IntBinOp::Lt
                | lang_mir::IntBinOp::Le
                | lang_mir::IntBinOp::Gt
                | lang_mir::IntBinOp::Ge
                    if both_small =>
                {
                    SafepointKind::None
                }
                lang_mir::IntBinOp::BitAnd
                | lang_mir::IntBinOp::BitOr
                | lang_mir::IntBinOp::BitXor
                    if both_small =>
                {
                    SafepointKind::None
                }
                lang_mir::IntBinOp::Add
                | lang_mir::IntBinOp::Sub
                | lang_mir::IntBinOp::Mul
                | lang_mir::IntBinOp::Shl
                | lang_mir::IntBinOp::Shr
                    if both_small && res_small =>
                {
                    SafepointKind::None
                }
                lang_mir::IntBinOp::Div | lang_mir::IntBinOp::Rem
                    if both_small && res_small && is_nonzero_smallint_const(function, *right) =>
                {
                    SafepointKind::None
                }
                lang_mir::IntBinOp::Eq
                | lang_mir::IntBinOp::Ne
                | lang_mir::IntBinOp::Lt
                | lang_mir::IntBinOp::Le
                | lang_mir::IntBinOp::Gt
                | lang_mir::IntBinOp::Ge
                | lang_mir::IntBinOp::Add
                | lang_mir::IntBinOp::Sub
                | lang_mir::IntBinOp::Mul
                | lang_mir::IntBinOp::Div
                | lang_mir::IntBinOp::Rem
                | lang_mir::IntBinOp::BitAnd
                | lang_mir::IntBinOp::BitOr
                | lang_mir::IntBinOp::BitXor
                | lang_mir::IntBinOp::Shl
                | lang_mir::IntBinOp::Shr => SafepointKind::Cold,
            }
        }
        Instruction::IntUnaryOp { op, value } => {
            let arg_small = function.reg_types.get(value.0) == Some(&MirTy::SmallInt);
            let res_small = function.reg_types.get(dst.0) == Some(&MirTy::SmallInt);
            match op {
                lang_mir::IntUnaryOp::BitNot if arg_small => SafepointKind::None,
                lang_mir::IntUnaryOp::Neg if arg_small && res_small => SafepointKind::None,
                _ => SafepointKind::Cold,
            }
        }
        Instruction::RuntimeCall { op, .. } => {
            if matches!(op, lang_abi::ops::RuntimeOp::ArenaScopeExit) {
                SafepointKind::Hot
            } else if matches!(
                op,
                lang_abi::ops::RuntimeOp::ArrayGetProved
                    | lang_abi::ops::RuntimeOp::ArraySetProved
                    | lang_abi::ops::RuntimeOp::F64ArrayGetProved
                    | lang_abi::ops::RuntimeOp::F64ArraySetProved
                    | lang_abi::ops::RuntimeOp::Raw64ArrayGetProved
                    | lang_abi::ops::RuntimeOp::Raw64ArraySetProved
            ) {
                SafepointKind::Cold
            } else if op.may_alloc() {
                SafepointKind::Hot
            } else {
                SafepointKind::None
            }
        }
        _ => SafepointKind::None,
    }
}

pub(super) fn int_op_is_nogc_inline(
    function: &lang_mir::Function,
    dst: Register,
    inst: &Instruction,
) -> bool {
    inst_safepoint_kind(function, dst, inst) == SafepointKind::None
}

fn is_nonzero_smallint_const(function: &lang_mir::Function, reg: Register) -> bool {
    for block in &function.blocks {
        for &(dst, ref inst) in &block.instructions {
            if dst == reg {
                return matches!(inst, Instruction::ConstSmallInt(k) if *k != 0);
            }
        }
    }
    false
}

struct SafepointLiveness {
    hot_at_safepoint: BTreeSet<Register>,
    cold_at_safepoint: BTreeSet<Register>,
    cold_site_live: HashMap<ColdSite, Vec<Register>>,
    live_in: HashMap<BlockId, BTreeSet<Register>>,
}

/// Backward dataflow liveness analysis finding every register live at or across any safepoint,
/// partitioned into hot safepoints (eager def-site spill) vs. cold-only safepoints (lazy spill).
fn compute_safepoint_liveness(
    function: &lang_mir::Function,
    order: &[BlockId],
    fn_nounwind: &[bool],
    fn_may_alloc: &[bool],
) -> SafepointLiveness {
    let mut live_in: HashMap<BlockId, BTreeSet<Register>> = HashMap::new();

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
                        Target::Function(_)
                        | Target::Runtime(_)
                        | Target::Draft(_)
                        | Target::Foreign(_) => {}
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

    // Single post-fixpoint pass to collect exact converged hot/cold safepoint liveness sets.
    let mut hot_at_safepoint = BTreeSet::new();
    let mut cold_at_safepoint = BTreeSet::new();
    let mut cold_site_live = HashMap::new();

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
                    Target::Function(_)
                    | Target::Runtime(_)
                    | Target::Draft(_)
                    | Target::Foreign(_) => {}
                }
                match target_safepoint_kind(target, arguments.len(), *cleanup, fn_may_alloc) {
                    SafepointKind::Hot => hot_at_safepoint.extend(live.iter().copied()),
                    SafepointKind::Cold => {
                        cold_at_safepoint.extend(live.iter().copied());
                        cold_site_live.insert(ColdSite::Term(bid), live.iter().copied().collect());
                    }
                    SafepointKind::None => {}
                }
            }
            Some(Terminator::Return(reg)) => {
                live.insert(*reg);
            }
            Some(Terminator::Unreachable) | None => {}
        }

        for (inst_idx, (dst, inst)) in block.instructions.iter().enumerate().rev() {
            live.remove(dst);
            inst.visit_reads(|r| {
                live.insert(r);
            });
            match inst_safepoint_kind(function, *dst, inst) {
                SafepointKind::Hot => hot_at_safepoint.extend(live.iter().copied()),
                SafepointKind::Cold => {
                    cold_at_safepoint.extend(live.iter().copied());
                    cold_site_live.insert(
                        ColdSite::Inst(bid, inst_idx),
                        live.iter().copied().collect(),
                    );
                }
                SafepointKind::None => {}
            }
        }
    }

    SafepointLiveness {
        hot_at_safepoint,
        cold_at_safepoint,
        cold_site_live,
        live_in,
    }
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

pub(super) fn emit_cold_spills(
    builder: &mut FunctionBuilder<'_>,
    root_frame: Option<ir::StackSlot>,
    spills: &[(Register, i32)],
    registers: &std::collections::BTreeMap<Register, Value>,
) -> Result<()> {
    if spills.is_empty() {
        return Ok(());
    }
    let frame = root_frame.ok_or_else(|| diagnostic("missing root frame for cold root spills"))?;
    for &(reg, offset) in spills {
        let val = registers
            .get(&reg)
            .copied()
            .ok_or_else(|| diagnostic(format!("missing SSA value for cold root {reg:?}")))?;
        builder.ins().stack_store(types::I64, val, frame, offset);
    }
    Ok(())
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
