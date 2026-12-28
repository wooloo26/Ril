use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use crate::{
    BlockId, Function, FunctionId, Instruction, Program, Register, RuntimeOp, Target, Terminator,
};

use super::{
    EffectSummary,
    analysis::{FrameKind, KnownValues, StackState, analyze_stack_states, decode_pushed_frame},
    rewrite::rewrite_to_unit_jump,
};

pub(super) fn elide_dead_frames(
    program: &mut Program,
    summary: &EffectSummary,
    dirty: &mut BTreeSet<FunctionId>,
) {
    for (idx, func) in program.functions.iter_mut().enumerate() {
        for _ in 0..4 {
            if elide_dead_frames_in_function(func, summary) {
                dirty.insert(FunctionId(idx));
            } else {
                break;
            }
        }
    }
}

fn elide_dead_frames_in_function(func: &mut Function, summary: &EffectSummary) -> bool {
    let known = KnownValues::analyze(func);
    let empty_overrides = HashMap::new();
    let in_states = analyze_stack_states(func, &known, summary, &empty_overrides);
    let order = func.rpo();

    // Collect candidate push blocks (known non-empty frame pushes).
    let mut push_candidates: Vec<(BlockId, BTreeSet<u64>, BlockId, bool)> = Vec::new();
    for &bid in &order {
        let Some(StackState::Known(_)) = in_states.get(bid.0) else {
            continue;
        };
        let Some(Terminator::Invoke {
            target: Target::Runtime(op @ (RuntimeOp::HandlerPushFn | RuntimeOp::HandlerPushFnFrame)),
            arguments,
            normal,
            keep_result,
            ..
        }) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref())
        else {
            continue;
        };
        if func
            .blocks
            .get(normal.0)
            .is_none_or(|b| b.params.len() != usize::from(*keep_result))
        {
            continue;
        }
        if let FrameKind::Known { ops, .. } =
            decode_pushed_frame(bid, *op, arguments, &known, summary, &empty_overrides)
            && !ops.is_empty()
        {
            push_candidates.push((bid, ops.keys().copied().collect(), *normal, *keep_result));
        }
    }

    if push_candidates.is_empty() {
        return false;
    }

    // Precompute outgoing edge states per reachable block for shared-pad verification.
    let mut incoming_states: HashMap<BlockId, Vec<StackState>> = HashMap::new();
    for &bid in &order {
        let Some(state) = in_states.get(bid.0) else {
            continue;
        };
        if *state == StackState::Bottom {
            continue;
        }
        let Some(term) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref()) else {
            continue;
        };
        match term {
            Terminator::Unreachable | Terminator::Return(_) => {}
            Terminator::Jump(t, _) => {
                incoming_states.entry(*t).or_default().push(state.clone());
            }
            Terminator::Branch { yes, no, .. } => {
                incoming_states.entry(*yes).or_default().push(state.clone());
                incoming_states.entry(*no).or_default().push(state.clone());
            }
            Terminator::Invoke {
                target,
                arguments,
                normal,
                unwind,
                ..
            } => {
                let may_unwind = !matches!(target, Target::Runtime(op) if op.is_nounwind());
                if may_unwind {
                    incoming_states
                        .entry(*unwind)
                        .or_default()
                        .push(state.clone());
                }
                let normal_state = match target {
                    Target::Runtime(
                        op @ (RuntimeOp::HandlerPushFn | RuntimeOp::HandlerPushFnFrame),
                    ) => match state {
                        StackState::Known(stack) => {
                            let mut next = stack.clone();
                            next.push(decode_pushed_frame(
                                bid,
                                *op,
                                arguments,
                                &known,
                                summary,
                                &empty_overrides,
                            ));
                            StackState::Known(next)
                        }
                        other => other.clone(),
                    },
                    Target::Runtime(RuntimeOp::HandlerPop) => match state {
                        StackState::Known(stack) => {
                            let mut next = stack.clone();
                            if next.pop().is_some() {
                                StackState::Known(next)
                            } else {
                                StackState::Unknown
                            }
                        }
                        other => other.clone(),
                    },
                    _ => state.clone(),
                };
                incoming_states
                    .entry(*normal)
                    .or_default()
                    .push(normal_state);
            }
        }
    }

    let mut rewrites: Vec<(BlockId, BlockId, bool)> = Vec::new();
    let mut claimed_pops: HashSet<BlockId> = HashSet::new();

    for (push_block, _frame_ops, push_normal, push_keep_result) in push_candidates {
        // Walk all blocks reachable from `push_normal` while `push_block` is on the stack.
        let mut safe = true;
        let mut matching_pops: Vec<(BlockId, BlockId, bool)> = Vec::new();
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        queue.push_back(push_normal);

        while let Some(bid) = queue.pop_front() {
            if !visited.insert(bid) {
                continue;
            }
            let state = in_states.get(bid.0).unwrap_or(&StackState::Bottom);
            let StackState::Known(stack) = state else {
                // Reached an `Unknown` stack merge from inside `push_block`'s region
                // (e.g. a shared `Builder::pads` unwind pad across sibling branches).
                safe = false;
                break;
            };
            if !stack.iter().any(|f| f.push_block() == push_block) {
                continue;
            }
            let Some(term) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref()) else {
                safe = false;
                break;
            };
            match term {
                Terminator::Unreachable => {}
                Terminator::Return(_) => {
                    // Frame still active on return: cannot elide.
                    safe = false;
                    break;
                }
                Terminator::Jump(t, _) => queue.push_back(*t),
                Terminator::Branch { yes, no, .. } => {
                    queue.push_back(*yes);
                    queue.push_back(*no);
                }
                Terminator::Invoke {
                    target,
                    normal,
                    unwind,
                    keep_result,
                    ..
                } => {
                    match target {
                        Target::Runtime(RuntimeOp::HandlerPop) => {
                            if stack.last().is_some_and(|f| f.push_block() == push_block) {
                                if func
                                    .blocks
                                    .get(normal.0)
                                    .is_none_or(|b| b.params.len() != usize::from(*keep_result))
                                    || claimed_pops.contains(&bid)
                                {
                                    safe = false;
                                    break;
                                }
                                // Shared Unwind Pad Guard: verify EVERY reachable predecessor
                                // enters `bid` with `push_block` at top of stack.
                                let all_preds_match = incoming_states
                                    .get(&bid)
                                    .is_some_and(|preds| {
                                        !preds.is_empty()
                                            && preds.iter().all(|ps| {
                                                matches!(
                                                    ps,
                                                    StackState::Known(s)
                                                        if s.last().is_some_and(|f| f.push_block() == push_block)
                                                )
                                            })
                                    });
                                if !all_preds_match {
                                    safe = false;
                                    break;
                                }
                                matching_pops.push((bid, *normal, *keep_result));
                                // Do not follow `normal` (frame is popped there); `unwind` is
                                // unreachable for nounwind `lrt_handler_pop` but still check.
                                continue;
                            }
                            queue.push_back(*normal);
                            continue;
                        }
                        Target::Runtime(
                            RuntimeOp::CallFnHandler0
                            | RuntimeOp::CallFnHandler1
                            | RuntimeOp::CallFnHandler2
                            | RuntimeOp::HandlerEnterFn
                            | RuntimeOp::WithCtl
                            | RuntimeOp::WithCtlFast
                            | RuntimeOp::PerformCtl
                            | RuntimeOp::PerformCtl0
                            | RuntimeOp::PerformCtl1
                            | RuntimeOp::PerformCtl2
                            | RuntimeOp::ParJoin
                            | RuntimeOp::ConcSpawn
                            | RuntimeOp::ConcRace
                            | RuntimeOp::ConcRaceAny
                            | RuntimeOp::ConcBlocking,
                        )
                        | Target::Indirect { .. } => {
                            safe = false;
                            break;
                        }
                        Target::Function(callee)
                        | Target::FunctionWithEnv {
                            function: callee, ..
                        } => {
                            let callee_unknown = summary
                                .has_unknown_fn_ops
                                .get(callee.0)
                                .copied()
                                .unwrap_or(true);
                            let callee_uses_any_fn_ops = summary
                                .direct_fn_ops
                                .get(callee.0)
                                .is_none_or(|ops| !ops.is_empty());
                            if callee_unknown || callee_uses_any_fn_ops {
                                safe = false;
                                break;
                            }
                            queue.push_back(*normal);
                            queue.push_back(*unwind);
                        }
                        Target::Runtime(op) => {
                            queue.push_back(*normal);
                            if !op.is_nounwind() {
                                queue.push_back(*unwind);
                            }
                        }
                        Target::Draft(_) | Target::Foreign(_) => {
                            queue.push_back(*normal);
                            queue.push_back(*unwind);
                        }
                    }
                }
            }
        }

        if safe && !matching_pops.is_empty() {
            rewrites.push((push_block, push_normal, push_keep_result));
            for (pop_block, pop_normal, pop_keep_result) in matching_pops {
                claimed_pops.insert(pop_block);
                rewrites.push((pop_block, pop_normal, pop_keep_result));
            }
        }
    }

    if rewrites.is_empty() {
        return false;
    }

    for (bid, target, keep_result) in rewrites {
        rewrite_to_unit_jump(func, bid, target, keep_result);
    }
    eliminate_dead_write_only_arrays(func);
    true
}

/// Removes `lrt_array()` + `lrt_append(arr, _)` chains whose array register is never read
/// (e.g., dead `entries` arrays left behind after Level 2 elides `lrt_handler_push_fn_frame`).
fn eliminate_dead_write_only_arrays(func: &mut Function) {
    let order = func.rpo();
    let mut array_defs: HashMap<Register, (BlockId, BlockId, bool)> = HashMap::new();
    let mut array_inst_defs: HashMap<Register, (BlockId, usize)> = HashMap::new();
    let mut array_appends: HashMap<Register, Vec<(BlockId, BlockId, bool)>> = HashMap::new();
    let mut bad_uses: HashSet<Register> = HashSet::new();

    for &bid in &order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (inst_idx, &(dst, ref inst)) in block.instructions.iter().enumerate() {
            if let Instruction::RuntimeCall {
                op: RuntimeOp::ArrayNew,
                arguments,
            } = inst
                && arguments.is_empty()
            {
                array_inst_defs.insert(dst, (bid, inst_idx));
                continue;
            }
            inst.visit_reads(|r| {
                bad_uses.insert(r);
            });
        }
        let Some(term) = &block.terminator else {
            continue;
        };
        match term {
            Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::ArrayNew),
                arguments,
                normal,
                keep_result,
                ..
            } if arguments.is_empty() => {
                if *keep_result
                    && let Some(&arr_r) = func.blocks.get(normal.0).and_then(|b| b.params.first())
                {
                    array_defs.insert(arr_r, (bid, *normal, true));
                }
            }
            Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::Append),
                arguments,
                normal,
                keep_result,
                ..
            } if arguments.len() == 2 => {
                if let [arr_r, item_r] = arguments.as_slice() {
                    bad_uses.insert(*item_r);
                    array_appends
                        .entry(*arr_r)
                        .or_default()
                        .push((bid, *normal, *keep_result));
                }
            }
            _ => {
                term.visit_reads(|r| {
                    bad_uses.insert(r);
                });
            }
        }
    }

    for (arr_r, (def_bid, def_normal, def_keep)) in array_defs {
        if bad_uses.contains(&arr_r) {
            continue;
        }
        if let Some(appends) = array_appends.get(&arr_r) {
            for &(app_bid, app_normal, app_keep) in appends {
                rewrite_to_unit_jump(func, app_bid, app_normal, app_keep);
            }
        }
        rewrite_to_unit_jump(func, def_bid, def_normal, def_keep);
    }
    for (arr_r, (def_bid, inst_idx)) in array_inst_defs {
        if bad_uses.contains(&arr_r) {
            continue;
        }
        if let Some(appends) = array_appends.get(&arr_r) {
            for &(app_bid, app_normal, app_keep) in appends {
                rewrite_to_unit_jump(func, app_bid, app_normal, app_keep);
            }
        }
        if let Some(block) = func.blocks.get_mut(def_bid.0)
            && let Some((_, inst)) = block.instructions.get_mut(inst_idx)
        {
            *inst = Instruction::Handle(0);
        }
    }
}
