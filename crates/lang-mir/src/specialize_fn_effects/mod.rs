mod analysis;
mod elide;
mod rewrite;

use elide::elide_dead_frames;
use rewrite::SpecContext;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::{Function, FunctionId, Instruction, Program, Register, RuntimeOp, Target, Terminator};

pub(super) const MAX_SPECS_PER_FN: usize = 32;
// Wide operation sets are cheap to pass when the handlers share an
// environment. Keep a separate bound on sets that also need many slots.
pub(super) const MAX_OPS_WITH_LARGE_ENV: usize = 32;
pub(super) const MAX_DIRECT_ENV_PARAMS: usize = 8;
pub(super) const MIN_ADDED_BLOCKS_BUDGET: usize = 8192;

/// Two-level pure `fn` effect static devirtualization & specialization pass:
///
/// - **Level 1**: Devirtualizes pure direct `fn` effect handler calls (`lrt_call_fn_handler0/1/2`
///   and 5-block arity >= 3 `lrt_handler_enter_fn -> Indirect -> lrt_handler_leave_fn`) into
///   direct `Target::Function` / `Target::FunctionWithEnv` calls, both intra-procedurally and
///   inter-procedurally via evidence-passing specialization with knot-tying memoization.
///   Handlers must satisfy Condition H1 (`!touches_handler_stack[h_fn]`), guaranteeing bypassing
///   `enter_fn_handler` / `detach_from` / `leave_fn_handler` is unobservable.
/// - **Level 2**: Elides `lrt_handler_push_fn*` / `lrt_handler_pop` pairs for frames whose active
///   region has zero remaining dynamic lookups of the frame's ops, zero escaping indirect/ctl
///   calls, and no shared unwind pad ambiguity.
pub(crate) fn specialize_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut all_dirty = BTreeSet::new();
    let has_strict_unmanaged =
        program.no.is_nogc() || program.functions.iter().any(|f| f.mem_policy.is_strict());
    let max_rounds = if has_strict_unmanaged { 6 } else { 2 };
    for _round in 0..max_rounds {
        let summary = EffectSummary::compute(program);
        let mut ctx = SpecContext::new(program, &summary);

        let orig_count = program.functions.len();
        for idx in 0..orig_count {
            let fid = FunctionId(idx);
            ctx.rewrite_function(program, fid, &BTreeMap::new());
        }

        while let Some((spec_id, entry_frame)) = ctx.worklist.pop_front() {
            ctx.dirty.insert(spec_id);
            ctx.rewrite_function(program, spec_id, &entry_frame);
        }

        let mut round_dirty = ctx.dirty;
        if !round_dirty.is_empty() {
            super::opt::optimize_functions(program, &round_dirty);
        }

        let post_summary = EffectSummary::compute(program);
        let mut elided_dirty = BTreeSet::new();
        elide_dead_frames(program, &post_summary, &mut elided_dirty);
        if !elided_dirty.is_empty() {
            super::opt::optimize_functions(program, &elided_dirty);
            round_dirty.extend(elided_dirty);
        }

        if round_dirty.is_empty() {
            break;
        }
        all_dirty.extend(round_dirty);
    }
    if !all_dirty.is_empty() {
        super::opt::propagate_interprocedural_return_small_int(program);
    }
    all_dirty
}

// ============================================================================
// Whole-program effect summary
// ============================================================================

pub(super) struct EffectSummary {
    /// Transitive set of constant `op_id`s invoked via direct `fn` handler dispatch.
    direct_fn_ops: Vec<BTreeSet<u64>>,
    /// True if function (transitively) reads or mutates `handler_stack`, invokes `ctl`,
    /// uses `lrt_recover`, or performs an indirect call.
    /// Condition H1 holds iff `!touches_handler_stack[h_fn]`.
    pub(super) touches_handler_stack: Vec<bool>,
    /// True if function (transitively) performs unknown/dynamic calls that could observe
    /// an active `fn` handler frame (`Target::Indirect`, `ctl`, `lrt_recover`, or non-const
    /// direct op key).
    has_unknown_fn_ops: Vec<bool>,
    /// True if function touches `handler_stack` ONLY via direct `CallFnHandler0/1/2` with
    /// constant `op_id`s inside its own body (no nested pushes, no `HandlerEnterFn`, no
    /// unknown ops, and no callees touching `handler_stack`).
    pub(super) local_only_direct_ops: Vec<bool>,
}

impl EffectSummary {
    fn compute(program: &Program) -> Self {
        let n = program.functions.len();
        let mut direct_fn_ops = vec![BTreeSet::new(); n];
        let mut touches_handler_stack = vec![false; n];
        let mut has_unknown_fn_ops = vec![false; n];
        let mut has_non_direct_local_op = vec![false; n];
        let mut call_edges: Vec<BTreeSet<FunctionId>> = vec![BTreeSet::new(); n];

        for (idx, func) in program.functions.iter().enumerate() {
            let const_u64 = collect_const_u64(func);
            for bid in func.rpo() {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                let Some(Terminator::Invoke {
                    target, arguments, ..
                }) = &block.terminator
                else {
                    continue;
                };
                match target {
                    Target::Runtime(
                        op @ (RuntimeOp::CallFnHandler0
                        | RuntimeOp::CallFnHandler1
                        | RuntimeOp::CallFnHandler2
                        | RuntimeOp::PerformCtl0
                        | RuntimeOp::PerformCtl1
                        | RuntimeOp::PerformCtl2
                        | RuntimeOp::HandlerEnterFn),
                    ) => {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                        if *op == RuntimeOp::HandlerEnterFn
                            && let Some(slot) = has_non_direct_local_op.get_mut(idx)
                        {
                            *slot = true;
                        }
                        if let Some(key_r) = arguments.first()
                            && let Some(&op_id) = const_u64.get(key_r)
                        {
                            if let Some(ops) = direct_fn_ops.get_mut(idx) {
                                ops.insert(op_id);
                            }
                        } else {
                            if let Some(slot) = has_unknown_fn_ops.get_mut(idx) {
                                *slot = true;
                            }
                            if let Some(slot) = has_non_direct_local_op.get_mut(idx) {
                                *slot = true;
                            }
                        }
                    }
                    Target::Runtime(
                        RuntimeOp::HandlerPushFn
                        | RuntimeOp::HandlerPushFnFrame
                        | RuntimeOp::HandlerPop
                        | RuntimeOp::HandlerLeaveFn,
                    ) => {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                        if let Some(slot) = has_non_direct_local_op.get_mut(idx) {
                            *slot = true;
                        }
                    }
                    Target::Runtime(
                        RuntimeOp::WithCtl
                        | RuntimeOp::WithCtlFast
                        | RuntimeOp::PerformCtl
                        | RuntimeOp::ParJoin
                        | RuntimeOp::ConcSpawn
                        | RuntimeOp::ConcRace
                        | RuntimeOp::ConcRaceAny
                        | RuntimeOp::ConcBlocking,
                    )
                    | Target::Indirect { .. } => {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                        if let Some(slot) = has_unknown_fn_ops.get_mut(idx) {
                            *slot = true;
                        }
                        if let Some(slot) = has_non_direct_local_op.get_mut(idx) {
                            *slot = true;
                        }
                    }
                    Target::Function(callee)
                    | Target::FunctionWithEnv {
                        function: callee, ..
                    } => {
                        if callee.0 < n
                            && let Some(adj) = call_edges.get_mut(idx)
                        {
                            adj.insert(*callee);
                        }
                    }
                    Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {}
                }
            }
        }

        // Fixed-point propagation across direct call edges.
        loop {
            let mut changed = false;
            for idx in 0..n {
                let Some(callees) = call_edges.get(idx) else {
                    continue;
                };
                for &callee in callees {
                    let c = callee.0;
                    if touches_handler_stack.get(c).copied().unwrap_or(false)
                        && !touches_handler_stack.get(idx).copied().unwrap_or(false)
                    {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                        changed = true;
                    }
                    if has_unknown_fn_ops.get(c).copied().unwrap_or(false)
                        && !has_unknown_fn_ops.get(idx).copied().unwrap_or(false)
                    {
                        if let Some(slot) = has_unknown_fn_ops.get_mut(idx) {
                            *slot = true;
                        }
                        changed = true;
                    }
                    let callee_ops = direct_fn_ops.get(c).cloned().unwrap_or_default();
                    if !callee_ops.is_empty()
                        && let Some(cur) = direct_fn_ops.get_mut(idx)
                    {
                        let before = cur.len();
                        cur.extend(callee_ops);
                        if cur.len() != before {
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let local_only_direct_ops = (0..n)
            .map(|idx| {
                !has_non_direct_local_op.get(idx).copied().unwrap_or(true)
                    && call_edges.get(idx).is_some_and(|callees| {
                        callees
                            .iter()
                            .all(|c| !touches_handler_stack.get(c.0).copied().unwrap_or(true))
                    })
            })
            .collect();

        Self {
            direct_fn_ops,
            touches_handler_stack,
            has_unknown_fn_ops,
            local_only_direct_ops,
        }
    }

    pub(super) fn is_pure_handler(&self, fid: FunctionId) -> bool {
        self.touches_handler_stack
            .get(fid.0)
            .is_some_and(|&touches| !touches)
    }
}

pub(super) fn collect_const_u64(func: &Function) -> HashMap<Register, u64> {
    let mut map = HashMap::new();
    for block in &func.blocks {
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::RawU64(v) => {
                    map.insert(dst, *v);
                }
                Instruction::ConstSmallInt(v) if *v >= 0 => {
                    map.insert(dst, *v as u64);
                }
                Instruction::Integer(bytes) => {
                    if let Ok(s) = std::str::from_utf8(bytes)
                        && let Ok(v) = s.parse::<u64>()
                    {
                        map.insert(dst, v);
                    }
                }
                _ => {}
            }
        }
    }
    map
}
