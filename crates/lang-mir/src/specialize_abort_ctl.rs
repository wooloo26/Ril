use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{
    Block, BlockId, Function, FunctionId, Instruction, MirTy, Program, Register, RuntimeOp, Target,
    Terminator,
    inline::{
        clone_function, clone_instruction, clone_terminator, inline_callsite, is_root_fail_block,
    },
};

/// Post-inlining specialization of non-escaping abort-only `with ctl` blocks:
/// when all handlers in a `lrt_with_ctl_fast(entries, body_thunk)` are abort-only (`kind_tag == 3`)
/// and every reachable `lrt_perform_ctl(op_id, packed)` for those `op_id`s sits directly inside
/// `body_fn` (no escaping indirect/external calls), inlines `body_fn` into the caller and lowers
/// each matching `lrt_perform_ctl` to a direct MIR `Jump` (running any active LIFO `defer` /
/// `DraftAbort` unwind chain first via a cloned cleanup pad).
pub(crate) fn specialize_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    // Iterate bottom-up so inner `with ctl` thunks specialize first, unblocking outer ones.
    for _ in 0..4 {
        let performs = compute_transitive_ctl_performs(program);
        let mut round_changed = false;
        let count = program.functions.len();
        for caller_idx in (0..count).rev() {
            let fid = FunctionId(caller_idx);
            if specialize_function(program, fid, &performs) {
                round_changed = true;
                dirty.insert(fid);
            }
        }
        if !round_changed {
            break;
        }
    }
    dirty
}

/// Computes for each function `Some(op_ids)` if we know the exact set of `ctl` op IDs it may
/// perform transitively, or `None` if it may perform unknown `ctl` ops (via `Target::Indirect`,
/// `lrt_with_ctl*`, `lrt_recover`, or non-constant op key).
fn compute_transitive_ctl_performs(program: &Program) -> Vec<Option<BTreeSet<u64>>> {
    let n = program.functions.len();
    let mut direct: Vec<Option<BTreeSet<u64>>> = vec![Some(BTreeSet::new()); n];
    let mut call_edges: Vec<BTreeSet<FunctionId>> = vec![BTreeSet::new(); n];

    for (idx, func) in program.functions.iter().enumerate() {
        let int_consts = collect_int_consts(func);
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
                    RuntimeOp::PerformCtl
                    | RuntimeOp::PerformCtl0
                    | RuntimeOp::PerformCtl1
                    | RuntimeOp::PerformCtl2,
                ) => {
                    if let Some(op_reg) = arguments.first()
                        && let Some(&op_id) = int_consts.get(op_reg)
                    {
                        if let Some(Some(set)) = direct.get_mut(idx) {
                            set.insert(op_id);
                        }
                    } else if let Some(slot) = direct.get_mut(idx) {
                        *slot = None;
                    }
                }
                Target::Runtime(RuntimeOp::WithCtl | RuntimeOp::WithCtlFast)
                | Target::Indirect { .. } => {
                    if let Some(slot) = direct.get_mut(idx) {
                        *slot = None;
                    }
                }
                Target::Function(f) | Target::FunctionWithEnv { function: f, .. } => {
                    if f.0 < n
                        && let Some(adj) = call_edges.get_mut(idx)
                    {
                        adj.insert(*f);
                    }
                }
                Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {}
            }
        }
    }

    let mut result = direct;
    for _ in 0..n.max(1) {
        let mut changed = false;
        for idx in 0..n {
            if result.get(idx).is_none_or(Option::is_none) {
                continue;
            }
            let Some(callees) = call_edges.get(idx) else {
                continue;
            };
            for &callee in callees {
                match result.get(callee.0) {
                    Some(None) | None => {
                        if let Some(slot) = result.get_mut(idx) {
                            *slot = None;
                        }
                        changed = true;
                        break;
                    }
                    Some(Some(callee_ops)) => {
                        let callee_ops = callee_ops.clone();
                        if let Some(Some(cur)) = result.get_mut(idx) {
                            let before = cur.len();
                            cur.extend(callee_ops);
                            if cur.len() != before {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    result
}

fn collect_int_consts(func: &Function) -> HashMap<Register, u64> {
    let mut map = HashMap::new();
    for block in &func.blocks {
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::ConstSmallInt(v) if *v >= 0 => {
                    map.insert(dst, *v as u64);
                }
                Instruction::RawU64(v) => {
                    map.insert(dst, *v);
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

struct AbortCtlSite {
    call_block: BlockId,
    normal: BlockId,
    unwind: BlockId,
    cleanup: bool,
    body_fn: FunctionId,
    body_env: Register,
    /// `op_id -> (adapter_fn, adapter_env)` for each abort-only handler (`kind_tag == 3`).
    handlers: BTreeMap<u64, (FunctionId, Register)>,
    /// Dead `Append(entries, _)` blocks `(block_id, normal_id)` to elide once `WithCtlFast` is specialized.
    dead_append_blocks: Vec<(BlockId, BlockId)>,
}

fn find_abort_ctl_site(
    caller: &Function,
    caller_id: FunctionId,
    program: &Program,
    performs: &[Option<BTreeSet<u64>>],
) -> Option<AbortCtlSite> {
    let order = caller.rpo();
    let int_consts = collect_int_consts(caller);
    let mut fn_addrs: HashMap<Register, FunctionId> = HashMap::new();
    let mut raw_u64s: HashMap<Register, u64> = HashMap::new();
    let mut known_closures: HashMap<Register, (FunctionId, usize, Register)> = HashMap::new();
    let mut array_appends: HashMap<Register, Vec<Register>> = HashMap::new();
    let mut array_append_blocks: HashMap<Register, Vec<(BlockId, BlockId)>> = HashMap::new();
    let mut reg_use_count: HashMap<Register, usize> = HashMap::new();
    let mut valid_arrays: BTreeSet<Register> = BTreeSet::new();

    for &bid in &order {
        let Some(block) = caller.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            inst.visit_reads(|r| {
                *reg_use_count.entry(r).or_insert(0) += 1;
            });
            match inst {
                Instruction::FunctionAddress(fid) => {
                    fn_addrs.insert(dst, *fid);
                }
                Instruction::RawU64(val) => {
                    raw_u64s.insert(dst, *val);
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::ArrayNew,
                    arguments,
                } if arguments.is_empty() => {
                    valid_arrays.insert(dst);
                    array_appends.insert(dst, Vec::new());
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::Closure,
                    arguments,
                } => {
                    if let [addr_r, arity_r, env_r] = arguments.as_slice()
                        && let (Some(&fid), Some(&arity)) =
                            (fn_addrs.get(addr_r), raw_u64s.get(arity_r))
                        && let Ok(arity_usize) = usize::try_from(arity)
                    {
                        known_closures.insert(dst, (fid, arity_usize, *env_r));
                    }
                }
                _ => {}
            }
        }
        if let Some(term) = &block.terminator {
            term.visit_reads(|r| {
                *reg_use_count.entry(r).or_insert(0) += 1;
            });
        }
        if let Some(Terminator::Invoke {
            target: Target::Runtime(op),
            arguments,
            normal,
            ..
        }) = &block.terminator
        {
            let res = caller
                .blocks
                .get(normal.0)
                .and_then(|b| b.params.first().copied());
            match (*op, arguments.as_slice(), res) {
                (RuntimeOp::ArrayNew, [], Some(arr_r)) => {
                    valid_arrays.insert(arr_r);
                    array_appends.insert(arr_r, Vec::new());
                }
                (RuntimeOp::Append, [arr_r, item_r], _) => {
                    if let Some(items) = array_appends.get_mut(arr_r) {
                        items.push(*item_r);
                        array_append_blocks
                            .entry(*arr_r)
                            .or_default()
                            .push((bid, *normal));
                    }
                }
                (RuntimeOp::Closure, [addr_r, arity_r, env_r], Some(clos_r)) => {
                    if let (Some(&fid), Some(&arity)) =
                        (fn_addrs.get(addr_r), raw_u64s.get(arity_r))
                        && let Ok(arity_usize) = usize::try_from(arity)
                    {
                        known_closures.insert(clos_r, (fid, arity_usize, *env_r));
                    }
                }
                _ => {}
            }
        }
    }

    for &bid in &order {
        let Some(block) = caller.blocks.get(bid.0) else {
            continue;
        };
        let Some(Terminator::Invoke {
            target: Target::Runtime(RuntimeOp::WithCtlFast),
            arguments,
            normal,
            unwind,
            cleanup,
            ..
        }) = &block.terminator
        else {
            continue;
        };
        let [entries_r, thunk_r] = arguments.as_slice() else {
            continue;
        };
        let Some(items) = array_appends.get(entries_r) else {
            continue;
        };
        if items.is_empty() || items.len() % 3 != 0 {
            continue;
        }
        let Some(&(body_fn, 0, body_env)) = known_closures.get(thunk_r) else {
            continue;
        };
        if body_fn == caller_id {
            continue;
        }
        let Some(body_func) = program.functions.get(body_fn.0) else {
            continue;
        };
        if body_func.blocks.len() < 2 || !is_root_fail_block(body_func) {
            continue;
        }
        let max_blocks = if program.runtime.is_nogc() || caller.is_nogc {
            1600
        } else {
            800
        };
        if caller.blocks.len() + body_func.blocks.len() > max_blocks {
            continue;
        }

        let mut handlers = BTreeMap::new();
        let mut all_abort_only = true;
        for chunk in items.chunks_exact(3) {
            let [op_r, tag_r, adapter_r] = chunk else {
                all_abort_only = false;
                break;
            };
            let (Some(&op_id), Some(&3), Some(&(adapter_fn, 2, adapter_env))) = (
                int_consts.get(op_r),
                int_consts.get(tag_r),
                known_closures.get(adapter_r),
            ) else {
                all_abort_only = false;
                break;
            };
            handlers.insert(op_id, (adapter_fn, adapter_env));
        }
        if !all_abort_only || handlers.is_empty() {
            continue;
        }

        // Verify `body_func` does not escape any handled `op_id` through an uninlined call,
        // indirect call, `lrt_recover`, or nested `lrt_with_ctl*`.
        let handled_ops: BTreeSet<u64> = handlers.keys().copied().collect();
        if !body_is_specializable(body_func, &handled_ops, performs) {
            continue;
        }

        let append_blocks = array_append_blocks
            .get(entries_r)
            .cloned()
            .unwrap_or_default();
        let dead_append_blocks =
            if reg_use_count.get(entries_r).copied().unwrap_or(0) == append_blocks.len() + 1 {
                append_blocks
            } else {
                Vec::new()
            };

        return Some(AbortCtlSite {
            call_block: bid,
            normal: *normal,
            unwind: *unwind,
            cleanup: *cleanup,
            body_fn,
            body_env,
            handlers,
            dead_append_blocks,
        });
    }
    None
}

fn body_is_specializable(
    body: &Function,
    handled_ops: &BTreeSet<u64>,
    performs: &[Option<BTreeSet<u64>>],
) -> bool {
    let body_consts = collect_int_consts(body);
    for bid in body.rpo() {
        let Some(block) = body.blocks.get(bid.0) else {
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
                RuntimeOp::PerformCtl0 | RuntimeOp::PerformCtl1 | RuntimeOp::PerformCtl2,
            ) => {
                let Some(op_r) = arguments.first() else {
                    return false;
                };
                let Some(op_id) = body_consts.get(op_r) else {
                    return false;
                };
                if handled_ops.contains(op_id) {
                    return false;
                }
            }
            Target::Runtime(RuntimeOp::PerformCtl) => {
                let Some(op_r) = arguments.first() else {
                    return false;
                };
                if !body_consts.contains_key(op_r) {
                    return false;
                }
            }
            Target::Runtime(RuntimeOp::WithCtl | RuntimeOp::WithCtlFast)
            | Target::Indirect { .. } => {
                return false;
            }
            Target::Function(f) | Target::FunctionWithEnv { function: f, .. } => {
                let Some(Some(callee_ops)) = performs.get(f.0) else {
                    return false;
                };
                if !callee_ops.is_disjoint(handled_ops) {
                    return false;
                }
            }
            Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {}
        }
    }
    true
}

fn specialize_function(
    program: &mut Program,
    caller_id: FunctionId,
    performs: &[Option<BTreeSet<u64>>],
) -> bool {
    let mut changed = false;
    for _ in 0..8 {
        let site = {
            let Some(caller) = program.functions.get(caller_idx(caller_id)) else {
                break;
            };
            find_abort_ctl_site(caller, caller_id, program, performs)
        };
        let Some(site) = site else {
            break;
        };
        let Some(body_snapshot) = program.functions.get(site.body_fn.0).map(clone_function) else {
            break;
        };
        let Some(caller_mut) = program.functions.get_mut(caller_id.0) else {
            break;
        };
        apply_abort_ctl_specialization(caller_mut, &site, &body_snapshot);
        changed = true;
    }
    changed
}

const fn caller_idx(id: FunctionId) -> usize {
    id.0
}

fn apply_abort_ctl_specialization(
    caller: &mut Function,
    site: &AbortCtlSite,
    body_snapshot: &Function,
) {
    // 1. Create one abort-handler block per handled `op_id`.
    let normal_takes_result = caller
        .blocks
        .get(site.normal.0)
        .is_some_and(|b| !b.params.is_empty());

    let mut abort_blocks: BTreeMap<u64, BlockId> = BTreeMap::new();
    for (&op_id, &(adapter_fn, adapter_env)) in &site.handlers {
        let abort_bid = BlockId(caller.blocks.len());
        let packed_param = alloc_reg(caller, MirTy::Any);
        let dummy_k = alloc_reg(caller, MirTy::Unit);
        let call_norm = BlockId(caller.blocks.len() + 1);
        let call_res = alloc_reg(caller, MirTy::Any);
        caller.blocks.push(Block {
            params: vec![packed_param],
            instructions: vec![(dummy_k, Instruction::Handle(0))],
            terminator: Some(Terminator::Invoke {
                target: Target::FunctionWithEnv {
                    function: adapter_fn,
                    environment: adapter_env,
                },
                arguments: vec![packed_param, dummy_k],
                normal: call_norm,
                unwind: site.unwind,
                cleanup: site.cleanup,
                keep_result: true,
            }),
            source_loc: None,
        });
        caller.blocks.push(Block {
            params: vec![call_res],
            instructions: Vec::new(),
            terminator: Some(if normal_takes_result {
                Terminator::Jump(site.normal, vec![call_res])
            } else {
                Terminator::Jump(site.normal, Vec::new())
            }),
            source_loc: None,
        });
        abort_blocks.insert(op_id, abort_bid);
    }

    // 2. Inline `body_snapshot` directly into `caller` at `site.call_block`.
    let block_map = inline_callsite(
        caller,
        site.call_block,
        body_snapshot,
        Some(site.body_env),
        Vec::new(),
        site.normal,
        site.unwind,
        site.cleanup,
    );

    // 3. Rewrite every cloned `lrt_perform_ctl(op_id, packed)` for handled `op_id`s
    //    into either a direct `Jump(abort_block, [packed])` or a cloned LIFO cleanup chain
    //    that runs all local `defer`/`DraftAbort` pads and then jumps to `abort_block`!
    let cloned_bids: Vec<BlockId> = block_map
        .iter()
        .filter(|(old, _)| **old != BlockId(1))
        .map(|(_, &new_bid)| new_bid)
        .collect();
    let int_consts = collect_int_consts(caller);

    for bid in cloned_bids {
        let perform_match = {
            let Some(block) = caller.blocks.get(bid.0) else {
                continue;
            };
            match &block.terminator {
                Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::PerformCtl),
                    arguments,
                    unwind,
                    ..
                }) => {
                    if let [op_r, packed_r] = arguments.as_slice()
                        && let Some(&op_id) = int_consts.get(op_r)
                        && let Some(&abort_bid) = abort_blocks.get(&op_id)
                    {
                        Some((*packed_r, *unwind, abort_bid))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        let Some((packed_r, local_unwind, abort_bid)) = perform_match else {
            continue;
        };

        if local_unwind == site.unwind {
            // Fast path: zero local `defer`s or `Draft`s active at this abort site!
            if let Some(block) = caller.blocks.get_mut(bid.0) {
                block.terminator = Some(Terminator::Jump(abort_bid, vec![packed_r]));
            }
        } else {
            // Cleanup path: stash `packed_r` in a dedicated stack slot, run a cloned copy of
            // the local LIFO unwind chain (`defer` + `DraftAbort`), then load and jump to `abort_bid`.
            let pack_slot = caller.stack_slots.len();
            caller.stack_slots.push(MirTy::Any);
            let cloned_entry = clone_cleanup_chain_to_abort(
                caller,
                local_unwind,
                site.unwind,
                pack_slot,
                abort_bid,
            );
            let store_dst = alloc_reg(caller, MirTy::Unit);
            if let Some(block) = caller.blocks.get_mut(bid.0) {
                block.instructions.push((
                    store_dst,
                    Instruction::StackStore {
                        slot: pack_slot,
                        value: packed_r,
                    },
                ));
                block.terminator = Some(Terminator::Jump(cloned_entry, Vec::new()));
            }
        }
    }

    // 4. Elide now-dead `Append(entries, _)` invokes so `ArrayNew` and handler closures
    //    are completely eliminated by dead-instruction cleanup (essential for `@no(gc)` & C11).
    for &(append_bid, append_normal) in &site.dead_append_blocks {
        let param_count = caller
            .blocks
            .get(append_normal.0)
            .map_or(0, |b| b.params.len());
        let mut jump_args = Vec::with_capacity(param_count);
        for _ in 0..param_count {
            let u = alloc_reg(caller, MirTy::Unit);
            if let Some(blk) = caller.blocks.get_mut(append_bid.0) {
                blk.instructions.push((u, Instruction::Handle(0)));
            }
            jump_args.push(u);
        }
        if let Some(blk) = caller.blocks.get_mut(append_bid.0) {
            blk.terminator = Some(Terminator::Jump(append_normal, jump_args));
        }
    }
}

/// Clones the reachable cleanup-pad subgraph starting at `start_pad` up to `stop_unwind`,
/// redirecting edges that reach `stop_unwind` to load `pack_slot` and jump to `abort_bid`
/// (while keeping panic-during-cleanup `unwind` edges pointed to `stop_unwind`!).
fn clone_cleanup_chain_to_abort(
    caller: &mut Function,
    start_pad: BlockId,
    stop_unwind: BlockId,
    pack_slot: usize,
    abort_bid: BlockId,
) -> BlockId {
    // Collect reachable cleanup blocks from `start_pad` without crossing `stop_unwind`.
    let mut sub_blocks = BTreeSet::new();
    let mut stack = vec![start_pad];
    while let Some(cur) = stack.pop() {
        if cur == stop_unwind || !sub_blocks.insert(cur) {
            continue;
        }
        if let Some(block) = caller.blocks.get(cur.0)
            && let Some(term) = &block.terminator
        {
            match term {
                Terminator::Jump(t, _) => stack.push(*t),
                Terminator::Branch { yes, no, .. } => {
                    stack.push(*yes);
                    stack.push(*no);
                }
                Terminator::Invoke { normal, .. } => {
                    // Only follow normal completion of cleanup actions; panic during cleanup still
                    // unwinds directly to `stop_unwind`.
                    stack.push(*normal);
                }
                Terminator::Return(_) | Terminator::Unreachable => {}
            }
        }
    }

    // Create the final jump block that loads `packed` from `pack_slot` and jumps to `abort_bid`.
    let finish_bid = BlockId(caller.blocks.len());
    let loaded = alloc_reg(caller, MirTy::Any);
    caller.blocks.push(Block {
        params: Vec::new(),
        instructions: vec![(loaded, Instruction::StackLoad(pack_slot))],
        terminator: Some(Terminator::Jump(abort_bid, vec![loaded])),
        source_loc: None,
    });

    // Collect all registers defined inside `sub_blocks` and allocate fresh SSA registers for them.
    let mut reg_map: HashMap<Register, Register> = HashMap::new();
    for &old_bid in &sub_blocks {
        let Some(block) = caller.blocks.get(old_bid.0) else {
            continue;
        };
        let params = block.params.clone();
        let inst_dsts: Vec<Register> = block.instructions.iter().map(|(r, _)| *r).collect();
        for old_r in params.into_iter().chain(inst_dsts) {
            let ty = caller.reg_types.get(old_r.0).copied().unwrap_or_default();
            let new_r = alloc_reg(caller, ty);
            reg_map.insert(old_r, new_r);
        }
    }

    // Allocate new block IDs for each block in `sub_blocks`.
    let mut bmap: HashMap<BlockId, BlockId> = HashMap::new();
    bmap.insert(stop_unwind, finish_bid);
    for &old_bid in &sub_blocks {
        let new_bid = BlockId(caller.blocks.len());
        caller.blocks.push(Block::default());
        bmap.insert(old_bid, new_bid);
    }

    let map_r = |r: Register| -> Register { reg_map.get(&r).copied().unwrap_or(r) };

    for &old_bid in &sub_blocks {
        let Some(&new_bid) = bmap.get(&old_bid) else {
            continue;
        };
        let (old_params, old_insts, old_term) = {
            let Some(b) = caller.blocks.get(old_bid.0) else {
                continue;
            };
            (
                b.params.clone(),
                b.instructions
                    .iter()
                    .map(|(r, i)| (*r, clone_instruction(i)))
                    .collect::<Vec<_>>(),
                b.terminator.as_ref().map(clone_terminator),
            )
        };
        let params = old_params.into_iter().map(map_r).collect();
        let instructions = old_insts
            .into_iter()
            .map(|(dst, mut inst)| {
                inst.remap_reads(|r| *r = map_r(*r));
                (map_r(dst), inst)
            })
            .collect();
        let terminator = old_term.map(|mut term| {
            term.remap_reads(|r| *r = map_r(*r));
            match term {
                Terminator::Jump(t, args) => {
                    let mapped = bmap.get(&t).copied().unwrap_or(finish_bid);
                    Terminator::Jump(mapped, args)
                }
                Terminator::Branch { condition, yes, no } => Terminator::Branch {
                    condition,
                    yes: bmap.get(&yes).copied().unwrap_or(finish_bid),
                    no: bmap.get(&no).copied().unwrap_or(finish_bid),
                },
                Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    unwind,
                    cleanup: _,
                    keep_result,
                } => Terminator::Invoke {
                    target,
                    arguments,
                    normal: bmap.get(&normal).copied().unwrap_or(finish_bid),
                    unwind,
                    cleanup: false,
                    keep_result,
                },
                other => other,
            }
        });
        if let Some(dst_b) = caller.blocks.get_mut(new_bid.0) {
            dst_b.params = params;
            dst_b.instructions = instructions;
            dst_b.terminator = terminator;
        }
    }

    bmap.get(&start_pad).copied().unwrap_or(finish_bid)
}

fn alloc_reg(func: &mut Function, ty: MirTy) -> Register {
    let r = Register(func.registers);
    func.registers += 1;
    func.reg_types.push(ty);
    r
}
