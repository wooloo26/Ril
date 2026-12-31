use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use crate::{
    Block, BlockId, Function, FunctionId, Instruction, MirTy, Program, Register, RuntimeOp, Target,
    Terminator, inline::clone_function,
};

use super::{
    EffectSummary, MAX_DIRECT_ENV_PARAMS, MAX_OPS_WITH_LARGE_ENV, MAX_SPECS_PER_FN,
    MIN_ADDED_BLOCKS_BUDGET,
    analysis::{
        EnvDedupKey, HandlerEnv, KnownValues, LocalHandler, active_handlers_at,
        analyze_stack_states,
    },
};

type SpecOpEntry = (u64, FunctionId, usize, Option<usize>, Vec<usize>, bool);

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct SpecKey {
    callee: FunctionId,
    /// Sorted `(op_id, handler_fn_id, handler_arity, env_slot, extra_arg_slots)`.
    ops: Vec<SpecOpEntry>,
    num_env_slots: usize,
}

impl SpecKey {
    /// Deterministic FNV-1a 64-bit hash (stable across processes and CGUs).
    fn stable_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            for byte in v.to_le_bytes() {
                h ^= u64::from(byte);
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        mix(self.callee.0 as u64);
        mix(self.num_env_slots as u64);
        mix(self.ops.len() as u64);
        for (op_id, fid, arity, slot, extra_slots, is_tail_ctl) in &self.ops {
            mix(*op_id);
            mix(fid.0 as u64);
            mix(*arity as u64);
            mix(slot.map_or(u64::MAX, |s| s as u64));
            mix(extra_slots.len() as u64);
            for &es in extra_slots {
                mix(es as u64);
            }
            mix(u64::from(*is_tail_ctl));
        }
        h
    }
}

fn build_spec_key(
    callee: FunctionId,
    relevant: Vec<(u64, LocalHandler)>,
    known: &KnownValues,
) -> Option<(SpecKey, Vec<Register>)> {
    if relevant.is_empty() {
        return None;
    }
    let mut dedup_slots: HashMap<EnvDedupKey, usize> = HashMap::new();
    let mut slot_regs: Vec<Register> = Vec::new();
    let mut alloc_slot = |r: Register| -> usize {
        let dk = known.env_dedup_key(r);
        if let Some(&existing) = dedup_slots.get(&dk) {
            existing
        } else {
            let idx = slot_regs.len();
            slot_regs.push(r);
            dedup_slots.insert(dk, idx);
            idx
        }
    };
    let mut key_ops = Vec::with_capacity(relevant.len());
    for (op_id, h) in relevant {
        let slot = match h.env {
            HandlerEnv::Unit => None,
            HandlerEnv::Reg(r) => Some(alloc_slot(r)),
        };
        let extra_slots: Vec<usize> = h.extra_args.into_iter().map(&mut alloc_slot).collect();
        key_ops.push((op_id, h.fn_id, h.arity, slot, extra_slots, h.is_tail_ctl));
    }
    // Count actual evidence parameters after deduplicating captures.
    // The self-hosted parser, for example, needs one for all its operations.
    if key_ops.len() > MAX_OPS_WITH_LARGE_ENV && slot_regs.len() > MAX_DIRECT_ENV_PARAMS {
        return None;
    }
    let spec_key = SpecKey {
        callee,
        ops: key_ops,
        num_env_slots: slot_regs.len(),
    };
    Some((spec_key, slot_regs))
}

pub(super) struct SpecContext<'a> {
    summary: &'a EffectSummary,
    is_nogc: bool,
    orig_count: usize,
    memo: HashMap<SpecKey, FunctionId>,
    specs_per_fn: HashMap<FunctionId, usize>,
    used_symbols: HashSet<String>,
    used_budget: usize,
    budget: usize,
    pub(super) worklist: VecDeque<(FunctionId, BTreeMap<u64, LocalHandler>)>,
    /// Cached `record_shapes` index for evidence records of a given slot count.
    ev_shapes: HashMap<usize, u32>,
    pub(super) dirty: BTreeSet<FunctionId>,
}

impl<'a> SpecContext<'a> {
    pub(super) fn new(program: &Program, summary: &'a EffectSummary) -> Self {
        let is_nogc =
            program.no.is_nogc() || program.functions.iter().any(|f| f.mem_policy.is_strict());
        let orig_blocks: usize = program.functions.iter().map(|f| f.blocks.len()).sum();
        let used_symbols = program.functions.iter().map(|f| f.symbol.clone()).collect();
        let budget = if is_nogc {
            (orig_blocks * 8).max(32_768)
        } else {
            (orig_blocks * 2).max(MIN_ADDED_BLOCKS_BUDGET)
        };
        Self {
            summary,
            is_nogc,
            orig_count: program.functions.len(),
            memo: HashMap::new(),
            specs_per_fn: HashMap::new(),
            used_symbols,
            used_budget: 0,
            budget,
            worklist: VecDeque::new(),
            ev_shapes: HashMap::new(),
            dirty: BTreeSet::new(),
        }
    }

    fn ev_record_shape(&mut self, program: &mut Program, count: usize) -> u32 {
        if let Some(&id) = self.ev_shapes.get(&count) {
            return id;
        }
        let shape: Vec<(String, bool)> = (0..count).map(|i| (format!("ev{i}"), false)).collect();
        let id = u32::try_from(program.record_shapes.len()).unwrap_or(u32::MAX);
        program.record_shapes.push(shape);
        self.ev_shapes.insert(count, id);
        id
    }

    pub(super) fn rewrite_function(
        &mut self,
        program: &mut Program,
        fid: FunctionId,
        entry_frame: &BTreeMap<u64, LocalHandler>,
    ) {
        let Some(func) = program.functions.get(fid.0) else {
            return;
        };
        let known = KnownValues::analyze(func);
        let order = func.rpo();
        let pred_counts = compute_pred_counts(func, &order);
        let mut nested_overrides: HashMap<(BlockId, u64), LocalHandler> = HashMap::new();
        let mut handler_push_rewrites: Vec<(BlockId, FunctionId, usize, Register)> = Vec::new();

        // Pre-pass: specialize nested `with` handlers whose bodies invoke ops
        // already provided by an enclosing pure `active` frame.
        {
            let initial_states =
                analyze_stack_states(func, &known, self.summary, &nested_overrides);
            struct NestedCandidate {
                bid: BlockId,
                op_id: u64,
                is_single_push: bool,
                h_arity: usize,
                h_env_r: Register,
                is_tail_ctl: bool,
                fully_local_pure: bool,
                spec_key: SpecKey,
                slot_regs: Vec<Register>,
            }
            let mut candidates: Vec<NestedCandidate> = Vec::new();
            for &bid in &order {
                let Some(state) = initial_states.get(bid.0) else {
                    continue;
                };
                let active = active_handlers_at(state, entry_frame);
                if active.is_empty() {
                    continue;
                }
                let Some(Terminator::Invoke {
                    target:
                        Target::Runtime(op @ (RuntimeOp::HandlerPushFn | RuntimeOp::HandlerPushFnFrame)),
                    arguments,
                    ..
                }) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref())
                else {
                    continue;
                };
                let mut pushed_ops: Vec<(u64, Register, bool, bool)> = Vec::new();
                match (*op, arguments.as_slice()) {
                    (RuntimeOp::HandlerPushFn, [key_r, clos_r]) => {
                        if let Some(&op_id) = known.const_u64.get(key_r) {
                            pushed_ops.push((op_id, *clos_r, true, false));
                        }
                    }
                    (RuntimeOp::HandlerPushFnFrame, [entries_r]) => {
                        if let Some(items) = known.array_items.get(entries_r)
                            && items.len() % 3 == 0
                        {
                            for chunk in items.chunks_exact(3) {
                                if let &[key_r, kind_r, clos_r] = chunk
                                    && let Some(&op_id) = known.const_u64.get(&key_r)
                                {
                                    let is_tail_ctl = match known.const_u64.get(&kind_r).copied() {
                                        Some(0) | None => false,
                                        Some(4..=6) => true,
                                        Some(_) => continue,
                                    };
                                    pushed_ops.push((op_id, clos_r, false, is_tail_ctl));
                                }
                            }
                        }
                    }
                    _ => {}
                }
                for (op_id, clos_r, is_single_push, is_tail_ctl) in pushed_ops {
                    let Some(&(h_fn, h_arity, h_env_r)) = known.known_closures.get(&clos_r) else {
                        continue;
                    };
                    if self.summary.is_pure_handler(h_fn)
                        || h_fn.0 >= self.orig_count
                        || h_fn == program.entry
                    {
                        continue;
                    }
                    let Some(callee_ops) = self.summary.direct_fn_ops.get(h_fn.0) else {
                        continue;
                    };
                    if callee_ops.is_empty() {
                        continue;
                    }
                    let relevant: Vec<(u64, LocalHandler)> = active
                        .iter()
                        .filter(|(outer_op, _)| callee_ops.contains(outer_op))
                        .map(|(&outer_op, h)| (outer_op, h.clone()))
                        .collect();
                    let Some((spec_key, slot_regs)) = build_spec_key(h_fn, relevant, &known) else {
                        continue;
                    };
                    let covers_all = spec_key.ops.len() == callee_ops.len();
                    let fully_local_pure = covers_all
                        && self
                            .summary
                            .local_only_direct_ops
                            .get(h_fn.0)
                            .copied()
                            .unwrap_or(false);
                    if !slot_regs.is_empty()
                        && (!fully_local_pure
                            || (!self.is_nogc && slot_regs.len() > MAX_DIRECT_ENV_PARAMS))
                    {
                        continue;
                    }
                    if slot_regs.is_empty() && !is_single_push && !fully_local_pure {
                        continue;
                    }
                    candidates.push(NestedCandidate {
                        bid,
                        op_id,
                        is_single_push,
                        h_arity,
                        h_env_r,
                        is_tail_ctl,
                        fully_local_pure,
                        spec_key,
                        slot_regs,
                    });
                }
            }
            for cand in candidates {
                let Some(spec_id) = self.get_or_create_spec(program, &cand.spec_key) else {
                    continue;
                };
                if cand.slot_regs.is_empty() && cand.is_single_push {
                    handler_push_rewrites.push((cand.bid, spec_id, cand.h_arity, cand.h_env_r));
                }
                if cand.fully_local_pure {
                    nested_overrides.insert(
                        (cand.bid, cand.op_id),
                        LocalHandler {
                            fn_id: spec_id,
                            arity: cand.h_arity,
                            env: known.classify_env(cand.h_env_r),
                            extra_args: cand.slot_regs,
                            is_tail_ctl: cand.is_tail_ctl,
                        },
                    );
                }
            }
        }

        let Some(func) = program.functions.get(fid.0) else {
            return;
        };
        let in_states = analyze_stack_states(func, &known, self.summary, &nested_overrides);

        // Collect all planned rewrites before mutating `program.functions[fid]`.
        let mut arity02_rewrites: Vec<(BlockId, LocalHandler, Vec<Register>)> = Vec::new();
        let mut arity3p_rewrites: Vec<Arity3PlusRewrite> = Vec::new();
        let mut callee_rewrites: Vec<CalleeSpecRewrite> = Vec::new();

        for &bid in &order {
            let Some(state) = in_states.get(bid.0) else {
                continue;
            };
            let active = active_handlers_at(state, entry_frame);
            if active.is_empty() {
                continue;
            }
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            let Some(Terminator::Invoke {
                target,
                arguments,
                normal,
                unwind,
                cleanup,
                keep_result,
            }) = &block.terminator
            else {
                continue;
            };

            match target {
                Target::Runtime(
                    RuntimeOp::CallFnHandler0
                    | RuntimeOp::CallFnHandler1
                    | RuntimeOp::CallFnHandler2,
                ) => {
                    if let Some((key_r, call_args)) = arguments.split_first()
                        && let Some(&op_id) = known.const_u64.get(key_r)
                        && let Some(h) = active.get(&op_id)
                        && !h.is_tail_ctl
                        && h.arity == call_args.len()
                    {
                        arity02_rewrites.push((bid, h.clone(), call_args.to_vec()));
                    }
                }
                Target::Runtime(
                    RuntimeOp::PerformCtl0 | RuntimeOp::PerformCtl1 | RuntimeOp::PerformCtl2,
                ) => {
                    if let Some((key_r, call_args)) = arguments.split_first()
                        && let Some(&op_id) = known.const_u64.get(key_r)
                        && let Some(h) = active.get(&op_id)
                        && h.is_tail_ctl
                        && h.arity == call_args.len() + 1
                    {
                        arity02_rewrites.push((bid, h.clone(), call_args.to_vec()));
                    }
                }
                Target::Runtime(RuntimeOp::HandlerEnterFn) => {
                    if let Some(rw) = match_arity3_plus_chain(
                        func,
                        bid,
                        arguments,
                        *normal,
                        &known,
                        &active,
                        &pred_counts,
                    ) {
                        arity3p_rewrites.push(rw);
                    }
                }
                Target::Function(callee_id)
                | Target::FunctionWithEnv {
                    function: callee_id,
                    ..
                } => {
                    // Only specialize original functions (never specialize entry or already-cloned fns).
                    if callee_id.0 >= self.orig_count || *callee_id == program.entry {
                        continue;
                    }
                    let Some(callee_ops) = self.summary.direct_fn_ops.get(callee_id.0) else {
                        continue;
                    };
                    if callee_ops.is_empty() {
                        continue;
                    }
                    let relevant: Vec<(u64, LocalHandler)> = active
                        .iter()
                        .filter(|(op_id, _)| callee_ops.contains(op_id))
                        .map(|(&op_id, h)| (op_id, h.clone()))
                        .collect();
                    let Some((spec_key, slot_regs)) = build_spec_key(*callee_id, relevant, &known)
                    else {
                        continue;
                    };
                    callee_rewrites.push(CalleeSpecRewrite {
                        call_block: bid,
                        spec_key,
                        slot_regs,
                        orig_target: target.clone(),
                        orig_args: arguments.clone(),
                        normal: *normal,
                        unwind: *unwind,
                        cleanup: *cleanup,
                        keep_result: *keep_result,
                    });
                }
                _ => {}
            }
        }

        // Apply intra-procedural rewrites directly on `program.functions[fid]`.
        if let Some(func) = program.functions.get_mut(fid.0) {
            for (bid, spec_id, h_arity, h_env_r) in handler_push_rewrites {
                let addr_r = alloc_reg(func, MirTy::RawU64);
                let arity_r = alloc_reg(func, MirTy::RawU64);
                let new_clos_r = alloc_reg(func, MirTy::Closure);
                if let Some(block) = func.blocks.get_mut(bid.0) {
                    block
                        .instructions
                        .push((addr_r, Instruction::FunctionAddress(spec_id)));
                    block
                        .instructions
                        .push((arity_r, Instruction::RawU64(h_arity as u64)));
                    block.instructions.push((
                        new_clos_r,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::Closure,
                            arguments: vec![addr_r, arity_r, h_env_r],
                        },
                    ));
                    if let Some(Terminator::Invoke { arguments, .. }) = block.terminator.as_mut()
                        && let Some(clos_slot) = arguments.get_mut(1)
                    {
                        *clos_slot = new_clos_r;
                    }
                    self.dirty.insert(fid);
                }
            }
            for (bid, h, mut call_args) in arity02_rewrites {
                if h.is_tail_ctl {
                    let unit_r = alloc_reg(func, MirTy::Unit);
                    if let Some(block) = func.blocks.get_mut(bid.0) {
                        block.instructions.push((unit_r, Instruction::Handle(0)));
                    }
                    call_args.push(unit_r);
                }
                call_args.extend_from_slice(&h.extra_args);
                if let Some(Terminator::Invoke {
                    target, arguments, ..
                }) = func
                    .blocks
                    .get_mut(bid.0)
                    .and_then(|b| b.terminator.as_mut())
                {
                    *target = match h.env {
                        HandlerEnv::Unit => Target::Function(h.fn_id),
                        HandlerEnv::Reg(env_r) => Target::FunctionWithEnv {
                            function: h.fn_id,
                            environment: env_r,
                        },
                    };
                    *arguments = call_args;
                    self.dirty.insert(fid);
                }
            }
            for mut rw in arity3p_rewrites {
                rw.call_args.extend_from_slice(&rw.handler.extra_args);
                if let Some(b0) = func.blocks.get_mut(rw.enter_block.0)
                    && let Some(Terminator::Invoke {
                        target,
                        arguments,
                        normal,
                        keep_result,
                        ..
                    }) = b0.terminator.as_mut()
                {
                    *target = match rw.handler.env {
                        HandlerEnv::Unit => Target::Function(rw.handler.fn_id),
                        HandlerEnv::Reg(env_r) => Target::FunctionWithEnv {
                            function: rw.handler.fn_id,
                            environment: env_r,
                        },
                    };
                    *arguments = rw.call_args;
                    *normal = rw.leave_block;
                    *keep_result = rw.keep_result;
                }
                rewrite_to_unit_jump(func, rw.leave_block, rw.after_leave, rw.leave_keep_result);
                self.dirty.insert(fid);
            }
        }

        // Resolve/create specialized callees and rewrite inter-procedural callsites.
        for rw in callee_rewrites {
            let Some(spec_id) = self.get_or_create_spec(program, &rw.spec_key) else {
                continue;
            };
            let new_target = match rw.orig_target {
                Target::Function(_) => Target::Function(spec_id),
                Target::FunctionWithEnv { environment, .. } => Target::FunctionWithEnv {
                    function: spec_id,
                    environment,
                },
                _ => continue,
            };
            if self.is_nogc || rw.slot_regs.len() <= MAX_DIRECT_ENV_PARAMS {
                if let Some(Terminator::Invoke {
                    target, arguments, ..
                }) = program
                    .functions
                    .get_mut(fid.0)
                    .and_then(|f| f.blocks.get_mut(rw.call_block.0))
                    .and_then(|b| b.terminator.as_mut())
                {
                    *target = new_target;
                    arguments.extend_from_slice(&rw.slot_regs);
                    self.dirty.insert(fid);
                }
            } else {
                let shape_id = self.ev_record_shape(program, rw.slot_regs.len());
                if let Some(func) = program.functions.get_mut(fid.0) {
                    emit_packed_ev_call(
                        func,
                        rw.call_block,
                        shape_id,
                        &rw.slot_regs,
                        new_target,
                        rw.orig_args,
                        rw.normal,
                        rw.unwind,
                        rw.cleanup,
                        rw.keep_result,
                    );
                    self.dirty.insert(fid);
                }
            }
        }
    }

    fn get_or_create_spec(&mut self, program: &mut Program, key: &SpecKey) -> Option<FunctionId> {
        if let Some(&existing) = self.memo.get(key) {
            return Some(existing);
        }
        let existing_count = self.specs_per_fn.get(&key.callee).copied().unwrap_or(0);
        let max_specs = if self.is_nogc { 32 } else { MAX_SPECS_PER_FN };
        if existing_count >= max_specs {
            return None;
        }
        let orig = program.functions.get(key.callee.0)?;
        let extra_blocks = if !self.is_nogc && key.num_env_slots > MAX_DIRECT_ENV_PARAMS {
            key.num_env_slots + 3
        } else {
            0
        };
        // Charge at least one unit per operation in a cached key. A tiny
        // forwarding body can carry a much larger transitive handler set.
        let cost = orig.blocks.len().max(key.ops.len()) + extra_blocks;
        if self.used_budget + cost > self.budget {
            return None;
        }

        let mut spec = clone_function(orig);
        let base_hash = key.stable_hash();
        let mut sym = format!("{}__effspec_{base_hash:016x}", orig.symbol);
        let mut salt = 1u64;
        while !self.used_symbols.insert(sym.clone()) {
            sym = format!("{}__effspec_{base_hash:016x}_{salt}", orig.symbol);
            salt += 1;
        }
        spec.symbol = sym;
        spec.name = format!("{}[effspec]", orig.name);

        let entry_frame = wire_spec_entry_evidence(&mut spec, key, self.is_nogc);

        let spec_id = FunctionId(program.functions.len());
        self.used_budget += cost;
        *self.specs_per_fn.entry(key.callee).or_insert(0) += 1;
        self.memo.insert(key.clone(), spec_id);
        program.functions.push(spec);
        self.worklist.push_back((spec_id, entry_frame));
        Some(spec_id)
    }
}

struct Arity3PlusRewrite {
    enter_block: BlockId,
    leave_block: BlockId,
    after_leave: BlockId,
    leave_keep_result: bool,
    handler: LocalHandler,
    call_args: Vec<Register>,
    keep_result: bool,
}

struct CalleeSpecRewrite {
    call_block: BlockId,
    spec_key: SpecKey,
    slot_regs: Vec<Register>,
    orig_target: Target,
    orig_args: Vec<Register>,
    normal: BlockId,
    unwind: BlockId,
    cleanup: bool,
    keep_result: bool,
}

pub(super) fn compute_pred_counts(func: &Function, order: &[BlockId]) -> HashMap<BlockId, usize> {
    let mut counts = HashMap::new();
    for &bid in order {
        if let Some(term) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref()) {
            for succ in term.successors() {
                *counts.entry(succ).or_insert(0) += 1;
            }
        }
    }
    counts
}

fn block_only_pure_consts(block: &Block) -> bool {
    block.instructions.iter().all(|(_, inst)| {
        matches!(
            inst,
            Instruction::RawU64(_)
                | Instruction::ConstSmallInt(_)
                | Instruction::Handle(_)
                | Instruction::FunctionAddress(_)
        )
    })
}

fn match_arity3_plus_chain(
    func: &Function,
    b0_id: BlockId,
    b0_args: &[Register],
    b1_id: BlockId,
    known: &KnownValues,
    active: &BTreeMap<u64, LocalHandler>,
    pred_counts: &HashMap<BlockId, usize>,
) -> Option<Arity3PlusRewrite> {
    let [key_r] = b0_args else {
        return None;
    };
    let &op_id = known.const_u64.get(key_r)?;
    let handler = active.get(&op_id)?.clone();

    // B1: lrt_closure_address(handler_r, arity_r) -> B2
    if pred_counts.get(&b1_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b1 = func.blocks.get(b1_id.0)?;
    if !block_only_pure_consts(b1) {
        return None;
    }
    let &[handler_r] = b1.params.as_slice() else {
        return None;
    };
    let Some(Terminator::Invoke {
        target: Target::Runtime(RuntimeOp::ClosureAddress),
        arguments: b1_args,
        normal: b2_id,
        keep_result: true,
        ..
    }) = &b1.terminator
    else {
        return None;
    };
    if b1_args.first() != Some(&handler_r) {
        return None;
    }

    // B2: lrt_closure_environment(handler_r) -> B3
    if pred_counts.get(b2_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b2 = func.blocks.get(b2_id.0)?;
    if !block_only_pure_consts(b2) {
        return None;
    }
    let &[addr_r] = b2.params.as_slice() else {
        return None;
    };
    let Some(Terminator::Invoke {
        target: Target::Runtime(RuntimeOp::ClosureEnvironment),
        arguments: b2_args,
        normal: b3_id,
        keep_result: true,
        ..
    }) = &b2.terminator
    else {
        return None;
    };
    if b2_args.as_slice() != [handler_r] {
        return None;
    }

    // B3: Target::Indirect { address: addr_r, environment: env_r }(call_args...) -> B4
    if pred_counts.get(b3_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b3 = func.blocks.get(b3_id.0)?;
    if !block_only_pure_consts(b3) {
        return None;
    }
    let &[env_r] = b3.params.as_slice() else {
        return None;
    };
    let Some(Terminator::Invoke {
        target: Target::Indirect {
            address,
            environment,
        },
        arguments: call_args,
        normal: b4_id,
        keep_result,
        ..
    }) = &b3.terminator
    else {
        return None;
    };
    if *address != addr_r || *environment != env_r || call_args.len() != handler.arity {
        return None;
    }

    // Ensure none of `call_args` are defined inside B1..B3.
    let mut mid_defs = HashSet::new();
    for b in [b1, b2, b3] {
        mid_defs.extend(b.params.iter().copied());
        mid_defs.extend(b.instructions.iter().map(|(r, _)| *r));
    }
    if call_args.iter().any(|r| mid_defs.contains(r)) {
        return None;
    }

    // B4: lrt_handler_leave_fn() -> B5 (no other instructions, single predecessor)
    if pred_counts.get(b4_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b4 = func.blocks.get(b4_id.0)?;
    if !b4.instructions.is_empty() {
        return None;
    }
    let Some(Terminator::Invoke {
        target: Target::Runtime(RuntimeOp::HandlerLeaveFn),
        arguments: b4_args,
        normal: b5_id,
        keep_result: leave_keep_result,
        ..
    }) = &b4.terminator
    else {
        return None;
    };
    if !b4_args.is_empty() {
        return None;
    }
    let b5 = func.blocks.get(b5_id.0)?;
    if b5.params.len() != usize::from(*leave_keep_result) {
        return None;
    }

    Some(Arity3PlusRewrite {
        enter_block: b0_id,
        leave_block: *b4_id,
        after_leave: *b5_id,
        leave_keep_result: *leave_keep_result,
        handler,
        call_args: call_args.clone(),
        keep_result: *keep_result,
    })
}

fn alloc_reg(func: &mut Function, ty: MirTy) -> Register {
    let r = Register(func.registers);
    func.registers += 1;
    func.reg_types.push(ty);
    r
}

pub(super) fn rewrite_to_unit_jump(
    func: &mut Function,
    block_id: BlockId,
    normal: BlockId,
    keep_result: bool,
) {
    let args = if keep_result {
        let unit = alloc_reg(func, MirTy::Unit);
        if let Some(block) = func.blocks.get_mut(block_id.0) {
            block.instructions.push((unit, Instruction::Handle(0)));
        }
        vec![unit]
    } else {
        Vec::new()
    };
    if let Some(block) = func.blocks.get_mut(block_id.0) {
        block.terminator = Some(Terminator::Jump(normal, args));
    }
}

fn push_block(func: &mut Function, block: Block) -> BlockId {
    let id = BlockId(func.blocks.len());
    func.blocks.push(block);
    id
}

fn wire_spec_entry_evidence(
    spec: &mut Function,
    key: &SpecKey,
    is_nogc: bool,
) -> BTreeMap<u64, LocalHandler> {
    let mut entry_frame = BTreeMap::new();
    if is_nogc || key.num_env_slots <= MAX_DIRECT_ENV_PARAMS {
        let mut slot_regs = Vec::with_capacity(key.num_env_slots);
        for _ in 0..key.num_env_slots {
            let ev_param = alloc_reg(spec, MirTy::Any);
            spec.arity += 1;
            spec.param_abi.push(crate::ScalarAbi::Value);
            if let Some(entry) = spec.blocks.first_mut() {
                entry.params.push(ev_param);
            }
            slot_regs.push(ev_param);
        }
        for (op_id, fn_id, arity, slot, extra_slots, is_tail_ctl) in &key.ops {
            let env = match slot.and_then(|idx| slot_regs.get(idx).copied()) {
                Some(reg) => HandlerEnv::Reg(reg),
                None => HandlerEnv::Unit,
            };
            let extra_args = extra_slots
                .iter()
                .filter_map(|&idx| slot_regs.get(idx).copied())
                .collect();
            entry_frame.insert(
                *op_id,
                LocalHandler {
                    fn_id: *fn_id,
                    arity: *arity,
                    env,
                    extra_args,
                    is_tail_ctl: *is_tail_ctl,
                },
            );
        }
        return entry_frame;
    }
    let count = key.num_env_slots;
    {
        // Move original BlockId(0) to a fresh `body_block`, redirecting any internal
        // back-edges targeting BlockId(0) to `body_block`, and install a prelude in
        // BlockId(0) that unpacks `ev_param` via `lrt_record_get`.
        let orig_entry_params = spec
            .blocks
            .first()
            .map(|b| b.params.clone())
            .unwrap_or_default();
        let orig_entry_insts = spec
            .blocks
            .first_mut()
            .map(|b| std::mem::take(&mut b.instructions))
            .unwrap_or_default();
        let orig_entry_term = spec.blocks.first_mut().and_then(|b| b.terminator.take());

        let body_block = push_block(
            spec,
            Block {
                params: orig_entry_params.clone(),
                instructions: orig_entry_insts,
                terminator: orig_entry_term,
                source_loc: None,
            },
        );
        // Redirect any existing branch/jump/invoke targeting BlockId(0) to `body_block`.
        for b in spec.blocks.iter_mut().skip(1) {
            if let Some(term) = b.terminator.as_mut() {
                remap_block_target(term, BlockId(0), body_block);
            }
        }

        let fresh_params: Vec<Register> = orig_entry_params
            .iter()
            .map(|r| {
                let ty = spec.reg_types.get(r.0).copied().unwrap_or(MirTy::Any);
                alloc_reg(spec, ty)
            })
            .collect();
        let ev_param = alloc_reg(spec, MirTy::Obj);
        spec.arity += 1;
        spec.param_abi.push(crate::ScalarAbi::Value);

        let unw_block = push_block(
            spec,
            Block {
                params: Vec::new(),
                instructions: Vec::new(),
                terminator: Some(Terminator::Unreachable),
                source_loc: None,
            },
        );

        if let Some(entry) = spec.blocks.first_mut() {
            let mut params = fresh_params.clone();
            params.push(ev_param);
            entry.params = params;
        }

        let mut cur_block = BlockId(0);
        let mut slot_regs = Vec::with_capacity(count);
        for slot_idx in 0..count {
            let idx_reg = alloc_reg(spec, MirTy::RawU64);
            let val_reg = alloc_reg(spec, MirTy::Any);
            let next_block = push_block(
                spec,
                Block {
                    params: vec![val_reg],
                    instructions: Vec::new(),
                    terminator: None,
                    source_loc: None,
                },
            );
            if let Some(b) = spec.blocks.get_mut(cur_block.0) {
                b.instructions
                    .push((idx_reg, Instruction::RawU64(slot_idx as u64)));
                b.terminator = Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::RecordGet),
                    arguments: vec![ev_param, idx_reg],
                    normal: next_block,
                    unwind: unw_block,
                    cleanup: false,
                    keep_result: true,
                });
            }
            slot_regs.push(val_reg);
            cur_block = next_block;
        }
        if let Some(b) = spec.blocks.get_mut(cur_block.0) {
            b.terminator = Some(Terminator::Jump(body_block, fresh_params));
        }

        for (op_id, fn_id, arity, slot, extra_slots, is_tail_ctl) in &key.ops {
            let env = match slot.and_then(|idx| slot_regs.get(idx).copied()) {
                Some(reg) => HandlerEnv::Reg(reg),
                None => HandlerEnv::Unit,
            };
            let extra_args = extra_slots
                .iter()
                .filter_map(|&idx| slot_regs.get(idx).copied())
                .collect();
            entry_frame.insert(
                *op_id,
                LocalHandler {
                    fn_id: *fn_id,
                    arity: *arity,
                    env,
                    extra_args,
                    is_tail_ctl: *is_tail_ctl,
                },
            );
        }
    }
    entry_frame
}

fn remap_block_target(term: &mut Terminator, from: BlockId, to: BlockId) {
    match term {
        Terminator::Unreachable | Terminator::Return(_) => {}
        Terminator::Jump(t, _) => {
            if *t == from {
                *t = to;
            }
        }
        Terminator::Branch { yes, no, .. } => {
            if *yes == from {
                *yes = to;
            }
            if *no == from {
                *no = to;
            }
        }
        Terminator::Invoke { normal, unwind, .. } => {
            if *normal == from {
                *normal = to;
            }
            if *unwind == from {
                *unwind = to;
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_packed_ev_call(
    func: &mut Function,
    call_block: BlockId,
    shape_id: u32,
    slot_regs: &[Register],
    new_target: Target,
    mut orig_args: Vec<Register>,
    normal: BlockId,
    unwind: BlockId,
    cleanup: bool,
    keep_result: bool,
) {
    let shape_reg = alloc_reg(func, MirTy::RawU64);
    let rec_reg = alloc_reg(func, MirTy::Obj);

    let (ev_rec, invoke_block) = if slot_regs.len() <= 4 {
        let op = match slot_regs.len() {
            2 => RuntimeOp::Record2,
            3 => RuntimeOp::Record3,
            _ => RuntimeOp::Record4,
        };
        let next_block = push_block(
            func,
            Block {
                params: vec![rec_reg],
                instructions: Vec::new(),
                terminator: None,
                source_loc: None,
            },
        );
        let mut rec_args = Vec::with_capacity(slot_regs.len() + 1);
        rec_args.push(shape_reg);
        rec_args.extend_from_slice(slot_regs);
        if let Some(b) = func.blocks.get_mut(call_block.0) {
            b.instructions
                .push((shape_reg, Instruction::RawU64(u64::from(shape_id))));
            b.terminator = Some(Terminator::Invoke {
                target: Target::Runtime(op),
                arguments: rec_args,
                normal: next_block,
                unwind,
                cleanup,
                keep_result: true,
            });
        }
        (rec_reg, next_block)
    } else {
        let len_reg = alloc_reg(func, MirTy::RawU64);
        let after_new = push_block(
            func,
            Block {
                params: vec![rec_reg],
                instructions: Vec::new(),
                terminator: None,
                source_loc: None,
            },
        );
        if let Some(b) = func.blocks.get_mut(call_block.0) {
            b.instructions
                .push((shape_reg, Instruction::RawU64(u64::from(shape_id))));
            b.instructions
                .push((len_reg, Instruction::RawU64(slot_regs.len() as u64)));
            b.terminator = Some(Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::RecordNew),
                arguments: vec![shape_reg, len_reg],
                normal: after_new,
                unwind,
                cleanup,
                keep_result: true,
            });
        }
        let mut cur = after_new;
        for (i, &val_r) in slot_regs.iter().enumerate() {
            let idx_reg = alloc_reg(func, MirTy::RawU64);
            let next = push_block(
                func,
                Block {
                    params: Vec::new(),
                    instructions: Vec::new(),
                    terminator: None,
                    source_loc: None,
                },
            );
            if let Some(b) = func.blocks.get_mut(cur.0) {
                b.instructions
                    .push((idx_reg, Instruction::RawU64(i as u64)));
                b.terminator = Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::RecordSet),
                    arguments: vec![rec_reg, idx_reg, val_r],
                    normal: next,
                    unwind,
                    cleanup,
                    keep_result: false,
                });
            }
            cur = next;
        }
        (rec_reg, cur)
    };

    orig_args.push(ev_rec);
    if let Some(b) = func.blocks.get_mut(invoke_block.0) {
        b.terminator = Some(Terminator::Invoke {
            target: new_target,
            arguments: orig_args,
            normal,
            unwind,
            cleanup,
            keep_result,
        });
    }
}
