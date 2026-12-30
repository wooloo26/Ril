use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{
    Block, BlockId, Function, FunctionId, Instruction, MirTy, Program, Register, RuntimeOp, Target,
    Terminator,
    inline::{
        clone_function, clone_instruction, clone_terminator, inline_callsite, is_root_fail_block,
    },
};

/// Post-inlining specialization of non-escaping `lrt_with_ctl_fast(entries, body_thunk)` blocks:
/// supports abort-only `ctl` arms (`kind_tag == 3`), strictly tail-resumptive `ctl` arms
/// (`kind_tag == 2/4/5/6`), and sibling `fn` arms (`kind_tag == 0`). When every handled op inside
/// `body_fn` is statically known and no handler re-entrantly invokes a handled op, inlines
/// `body_fn` into the caller and lowers each matching op directly (direct `FunctionWithEnv` call
/// for `fn` / tail-resumptive `ctl` arms, or direct MIR `Jump` + cloned LIFO cleanup chain for
/// abort-only `ctl` arms), eliminating `WithCtlFast`, `ArrayNew`, and handler allocation completely.
pub(crate) fn specialize_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    // Iterate bottom-up so inner `with ctl` thunks specialize first, unblocking outer ones.
    for _ in 0..4 {
        let performs = compute_transitive_effect_ops(program);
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

/// Computes for each function `Some(op_ids)` if we know the exact set of effect op IDs
/// (`PerformCtl*` and `CallFnHandler*` / `HandlerEnterFn`) it may invoke transitively, or `None`
/// if it may invoke unknown ops (via `Target::Indirect`, concurrent handler inheritance, or
/// unresolved dynamic handlers).
fn compute_transitive_effect_ops(program: &Program) -> Vec<Option<BTreeSet<u64>>> {
    struct NestedWithEdge {
        handled: BTreeSet<u64>,
        body: FunctionId,
        handlers: Vec<FunctionId>,
    }

    let n = program.functions.len();
    let mut direct: Vec<Option<BTreeSet<u64>>> = vec![Some(BTreeSet::new()); n];
    let mut call_edges: Vec<BTreeSet<FunctionId>> = vec![BTreeSet::new(); n];
    let mut nested_withs: Vec<Vec<NestedWithEdge>> = (0..n).map(|_| Vec::new()).collect();

    for (idx, func) in program.functions.iter().enumerate() {
        let setup = collect_ctl_setup(func);
        for &bid in &setup.order {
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
                    | RuntimeOp::PerformCtl2
                    | RuntimeOp::CallFnHandler0
                    | RuntimeOp::CallFnHandler1
                    | RuntimeOp::CallFnHandler2
                    | RuntimeOp::HandlerEnterFn,
                ) => {
                    if let Some(op_reg) = arguments.first()
                        && let Some(&op_id) = setup.int_consts.get(op_reg)
                    {
                        if let Some(Some(set)) = direct.get_mut(idx) {
                            set.insert(op_id);
                        }
                    } else if let Some(slot) = direct.get_mut(idx) {
                        *slot = None;
                    }
                }
                Target::Runtime(RuntimeOp::WithCtl | RuntimeOp::WithCtlFast) => {
                    if let Some((body_fn, _body_env, arms)) =
                        resolve_with_ctl_call(arguments, &setup, program)
                    {
                        let mut handled = BTreeSet::new();
                        let mut handlers = Vec::with_capacity(arms.len());
                        for arm in arms {
                            handled.insert(arm.op_id);
                            handlers.push(arm.handler_fn);
                        }
                        if let Some(edges) = nested_withs.get_mut(idx) {
                            edges.push(NestedWithEdge {
                                handled,
                                body: body_fn,
                                handlers,
                            });
                        }
                    } else if let Some(slot) = direct.get_mut(idx) {
                        *slot = None;
                    }
                }
                Target::Runtime(RuntimeOp::HandlerPushFn) => {
                    if let [op_r, clos_r] = arguments.as_slice()
                        && setup.int_consts.contains_key(op_r)
                        && let Some(&(h_fn, _, _)) = setup.known_closures.get(clos_r)
                    {
                        if h_fn.0 < n
                            && let Some(adj) = call_edges.get_mut(idx)
                        {
                            adj.insert(h_fn);
                        }
                    } else if let Some(slot) = direct.get_mut(idx) {
                        *slot = None;
                    }
                }
                Target::Runtime(RuntimeOp::HandlerPushFnFrame) => {
                    if let [entries_r] = arguments.as_slice()
                        && let Some(arms) = resolve_handler_entries(*entries_r, &setup)
                    {
                        for arm in arms {
                            if arm.handler_fn.0 < n
                                && let Some(adj) = call_edges.get_mut(idx)
                            {
                                adj.insert(arm.handler_fn);
                            }
                        }
                    } else if let Some(slot) = direct.get_mut(idx) {
                        *slot = None;
                    }
                }
                Target::Runtime(RuntimeOp::HandlerPop | RuntimeOp::HandlerLeaveFn) => {}
                // Concurrent spawns inherit `rt.ctl.handler_stack` dynamically via
                // `run_with_inherited_handlers`, so spawned tasks may invoke arbitrary outer ops.
                Target::Runtime(
                    RuntimeOp::ParJoin
                    | RuntimeOp::ConcSpawn
                    | RuntimeOp::ConcRace
                    | RuntimeOp::ConcRaceAny
                    | RuntimeOp::ConcBlocking,
                )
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
            let mut became_none = false;
            for &callee in callees {
                match result.get(callee.0) {
                    Some(None) | None => {
                        if let Some(slot) = result.get_mut(idx) {
                            *slot = None;
                        }
                        changed = true;
                        became_none = true;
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
            if became_none {
                continue;
            }
            let Some(edges) = nested_withs.get(idx) else {
                continue;
            };
            for edge in edges {
                let mut escaped = BTreeSet::new();
                let mut edge_unknown = false;
                match result.get(edge.body.0) {
                    Some(Some(body_ops)) => {
                        for &op in body_ops {
                            if !edge.handled.contains(&op) {
                                escaped.insert(op);
                            }
                        }
                    }
                    Some(None) | None => {
                        if let Some(slot) = result.get_mut(idx) {
                            *slot = None;
                        }
                        changed = true;
                        break;
                    }
                }
                for &h_fn in &edge.handlers {
                    match result.get(h_fn.0) {
                        Some(Some(h_ops)) => {
                            escaped.extend(h_ops.iter().copied());
                        }
                        Some(None) | None => {
                            if let Some(slot) = result.get_mut(idx) {
                                *slot = None;
                            }
                            changed = true;
                            edge_unknown = true;
                            break;
                        }
                    }
                }
                if edge_unknown {
                    break;
                }
                if let Some(Some(cur)) = result.get_mut(idx) {
                    let before = cur.len();
                    cur.extend(escaped);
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
    result
}

#[derive(Clone, Copy)]
struct ResolvedArm {
    op_id: u64,
    tag: u64,
    handler_fn: FunctionId,
    handler_arity: usize,
    handler_env: Register,
}

struct CtlSetup {
    order: Vec<BlockId>,
    int_consts: HashMap<Register, u64>,
    known_closures: HashMap<Register, (FunctionId, usize, Register)>,
    zero_handles: BTreeSet<Register>,
    tuple_slot0: HashMap<Register, Register>,
    array_appends: HashMap<Register, Vec<Register>>,
    array_append_blocks: HashMap<Register, Vec<(BlockId, BlockId)>>,
    reg_use_count: HashMap<Register, usize>,
}

fn collect_ctl_setup(func: &Function) -> CtlSetup {
    let order = func.rpo();
    let int_consts = collect_int_consts(func);
    let mut fn_addrs: HashMap<Register, FunctionId> = HashMap::new();
    let mut raw_u64s: HashMap<Register, u64> = HashMap::new();
    let mut known_closures: HashMap<Register, (FunctionId, usize, Register)> = HashMap::new();
    let mut zero_handles: BTreeSet<Register> = BTreeSet::new();
    let mut tuple_slot0: HashMap<Register, Register> = HashMap::new();
    let mut array_appends: HashMap<Register, Vec<Register>> = HashMap::new();
    let mut array_append_blocks: HashMap<Register, Vec<(BlockId, BlockId)>> = HashMap::new();
    let mut reg_use_count: HashMap<Register, usize> = HashMap::new();

    for &bid in &order {
        let Some(block) = func.blocks.get(bid.0) else {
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
                Instruction::Handle(0) => {
                    zero_handles.insert(dst);
                }
                Instruction::RawU64(val) => {
                    raw_u64s.insert(dst, *val);
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::Tuple1,
                    arguments,
                } => {
                    if let [v0] = arguments.as_slice() {
                        tuple_slot0.insert(dst, *v0);
                    }
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::ArrayNew,
                    arguments,
                } if arguments.is_empty() => {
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
            let res = func
                .blocks
                .get(normal.0)
                .and_then(|b| b.params.first().copied());
            match (*op, arguments.as_slice(), res) {
                (RuntimeOp::Tuple1, [v0], Some(tup_r)) => {
                    tuple_slot0.insert(tup_r, *v0);
                }
                (RuntimeOp::ArrayNew, [], Some(arr_r)) => {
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

    CtlSetup {
        order,
        int_consts,
        known_closures,
        zero_handles,
        tuple_slot0,
        array_appends,
        array_append_blocks,
        reg_use_count,
    }
}

fn resolve_handler_entries(entries_r: Register, setup: &CtlSetup) -> Option<Vec<ResolvedArm>> {
    let items = setup.array_appends.get(&entries_r)?;
    if items.is_empty() || items.len() % 3 != 0 {
        return None;
    }
    let mut arms = Vec::with_capacity(items.len() / 3);
    for chunk in items.chunks_exact(3) {
        let [op_r, tag_r, clos_r] = chunk else {
            return None;
        };
        let (&op_id, &tag, &(handler_fn, handler_arity, handler_env)) = (
            setup.int_consts.get(op_r)?,
            setup.int_consts.get(tag_r)?,
            setup.known_closures.get(clos_r)?,
        );
        arms.push(ResolvedArm {
            op_id,
            tag,
            handler_fn,
            handler_arity,
            handler_env,
        });
    }
    Some(arms)
}

fn resolve_with_ctl_call(
    arguments: &[Register],
    setup: &CtlSetup,
    program: &Program,
) -> Option<(FunctionId, Register, Vec<ResolvedArm>)> {
    let [entries_r, thunk_r] = arguments else {
        return None;
    };
    let arms = resolve_handler_entries(*entries_r, setup)?;
    let &(mut body_fn, 0, mut body_env) = setup.known_closures.get(thunk_r)? else {
        return None;
    };
    if let Some(raw_thunk) = program.functions.get(body_fn.0)
        && let Some((unwrapped_fn, unwrapped_env)) = unwrap_forwarding_thunk(
            raw_thunk,
            body_env,
            &setup.tuple_slot0,
            &setup.known_closures,
        )
    {
        body_fn = unwrapped_fn;
        body_env = unwrapped_env;
    }
    Some((body_fn, body_env, arms))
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

#[derive(Clone, Copy)]
enum FastHandler {
    Fn {
        func: FunctionId,
        env: Register,
        arity: usize,
    },
    AbortCtl {
        func: FunctionId,
        env: Register,
    },
    TailDirectCtl {
        func: FunctionId,
        env: Register,
        op_arity: usize,
    },
    TailPackedCtl {
        func: FunctionId,
        env: Register,
    },
}

impl FastHandler {
    const fn func(self) -> FunctionId {
        match self {
            Self::Fn { func, .. }
            | Self::AbortCtl { func, .. }
            | Self::TailDirectCtl { func, .. }
            | Self::TailPackedCtl { func, .. } => func,
        }
    }
}

struct AbortCtlSite {
    call_block: BlockId,
    normal: BlockId,
    unwind: BlockId,
    cleanup: bool,
    body_fn: FunctionId,
    body_env: Register,
    entries_r: Register,
    /// `op_id -> FastHandler` for each `WithCtlFast` handler arm.
    handlers: BTreeMap<u64, FastHandler>,
    /// Dead `Append(entries, _)` blocks `(block_id, normal_id)` to elide once `WithCtlFast` is specialized.
    dead_append_blocks: Vec<(BlockId, BlockId)>,
    /// If `Some(callees)`, all arms are stateless (`Handle(0)` env) `Fn` / tail-resumptive `ctl`
    /// handlers and we specialize by cloning the minimal transitive callee subgraph `callees`
    /// instead of requiring every handled op to sit directly inside `body_fn`.
    stateless_subgraph: Option<Vec<FunctionId>>,
}

/// Detects a trivial `StmtThunk` forwarding body `{ action() }` where `body_env` is
/// `Tuple1(action_clo)` and `body_func` simply loads slot 0 of its env parameter, invokes that
/// 0-arity closure directly, and returns its result. Returns `(user_fn, user_env)` so HOF bridges
/// like `Aio::host(\-> { ... })` specialize directly on the user's closure body.
fn unwrap_forwarding_thunk(
    body_func: &Function,
    body_env: Register,
    tuple_slot0: &HashMap<Register, Register>,
    known_closures: &HashMap<Register, (FunctionId, usize, Register)>,
) -> Option<(FunctionId, Register)> {
    let &action_clo = tuple_slot0.get(&body_env)?;
    let &(user_fn, 0, user_env) = known_closures.get(&action_clo)? else {
        return None;
    };
    let entry = body_func.blocks.first()?;
    let env_param = *entry.params.first()?;
    let mut slot0_regs: BTreeSet<Register> = BTreeSet::new();
    let mut zero_regs: BTreeSet<Register> = BTreeSet::new();
    let mut clo_addr_of: HashMap<Register, Register> = HashMap::new();
    let mut clo_env_of: HashMap<Register, Register> = HashMap::new();
    let mut cur_bid = BlockId(0);
    for _ in 0..10 {
        let block = body_func.blocks.get(cur_bid.0)?;
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::ConstSmallInt(0) => {
                    zero_regs.insert(dst);
                }
                Instruction::Integer(b) if b.as_ref() == b"0" => {
                    zero_regs.insert(dst);
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::Load,
                    arguments,
                } => {
                    if let [obj, idx] = arguments.as_slice()
                        && *obj == env_param
                        && zero_regs.contains(idx)
                    {
                        slot0_regs.insert(dst);
                    } else {
                        return None;
                    }
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::ClosureAddress,
                    arguments,
                } => {
                    if let [clos, _] = arguments.as_slice()
                        && slot0_regs.contains(clos)
                    {
                        clo_addr_of.insert(dst, *clos);
                    } else {
                        return None;
                    }
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::ClosureEnvironment,
                    arguments,
                } => {
                    if let [clos] = arguments.as_slice()
                        && slot0_regs.contains(clos)
                    {
                        clo_env_of.insert(dst, *clos);
                    } else {
                        return None;
                    }
                }
                Instruction::ConstSmallInt(_)
                | Instruction::RawU64(_)
                | Instruction::Integer(_)
                | Instruction::Handle(_) => {}
                _ => return None,
            }
        }
        match block.terminator.as_ref()? {
            Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::Load),
                arguments,
                normal,
                ..
            } => {
                let [obj, idx] = arguments.as_slice() else {
                    return None;
                };
                if *obj != env_param || !zero_regs.contains(idx) {
                    return None;
                }
                if let Some(&res) = body_func.blocks.get(normal.0)?.params.first() {
                    slot0_regs.insert(res);
                }
                cur_bid = *normal;
            }
            Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::ClosureAddress),
                arguments,
                normal,
                ..
            } => {
                let [clos, _] = arguments.as_slice() else {
                    return None;
                };
                if !slot0_regs.contains(clos) {
                    return None;
                }
                if let Some(&res) = body_func.blocks.get(normal.0)?.params.first() {
                    clo_addr_of.insert(res, *clos);
                }
                cur_bid = *normal;
            }
            Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::ClosureEnvironment),
                arguments,
                normal,
                ..
            } => {
                let [clos] = arguments.as_slice() else {
                    return None;
                };
                if !slot0_regs.contains(clos) {
                    return None;
                }
                if let Some(&res) = body_func.blocks.get(normal.0)?.params.first() {
                    clo_env_of.insert(res, *clos);
                }
                cur_bid = *normal;
            }
            Terminator::Invoke {
                target:
                    Target::Indirect {
                        address,
                        environment,
                    },
                arguments,
                normal,
                unwind,
                ..
            } if arguments.is_empty()
                && *unwind == BlockId(1)
                && clo_addr_of.contains_key(address)
                && clo_addr_of.get(address) == clo_env_of.get(environment) =>
            {
                let norm_blk = body_func.blocks.get(normal.0)?;
                if norm_blk.instructions.is_empty()
                    && matches!(
                        norm_blk.terminator,
                        Some(Terminator::Return(ret)) if norm_blk.params.first() == Some(&ret)
                    )
                {
                    return Some((user_fn, user_env));
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

fn find_abort_ctl_site(
    caller: &Function,
    caller_id: FunctionId,
    program: &Program,
    performs: &[Option<BTreeSet<u64>>],
) -> Option<AbortCtlSite> {
    let setup = collect_ctl_setup(caller);

    for &bid in &setup.order {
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
        let [entries_r, _thunk_r] = arguments.as_slice() else {
            continue;
        };
        let Some((body_fn, body_env, arms)) = resolve_with_ctl_call(arguments, &setup, program)
        else {
            continue;
        };
        if body_fn == caller_id {
            continue;
        }
        let Some(body_func) = program.functions.get(body_fn.0) else {
            continue;
        };
        if body_func.blocks.len() < 2
            || !is_root_fail_block(body_func)
            || !super::inline::can_inline_across_policy(caller, body_func)
        {
            continue;
        }
        let max_blocks = if program.no.is_nogc() || caller.mem_policy.is_strict() {
            1600
        } else {
            800
        };
        if caller.blocks.len() + body_func.blocks.len() > max_blocks {
            continue;
        }

        let mut handlers = BTreeMap::new();
        let mut all_specializable = true;
        for arm in arms {
            let fast = match (arm.tag, arm.handler_arity) {
                (0, a) if a <= 2 => FastHandler::Fn {
                    func: arm.handler_fn,
                    env: arm.handler_env,
                    arity: a,
                },
                (2, 2) => FastHandler::TailPackedCtl {
                    func: arm.handler_fn,
                    env: arm.handler_env,
                },
                (3, 2) => FastHandler::AbortCtl {
                    func: arm.handler_fn,
                    env: arm.handler_env,
                },
                (4, 1) => FastHandler::TailDirectCtl {
                    func: arm.handler_fn,
                    env: arm.handler_env,
                    op_arity: 0,
                },
                (5, 2) => FastHandler::TailDirectCtl {
                    func: arm.handler_fn,
                    env: arm.handler_env,
                    op_arity: 1,
                },
                (6, 3) => FastHandler::TailDirectCtl {
                    func: arm.handler_fn,
                    env: arm.handler_env,
                    op_arity: 2,
                },
                _ => {
                    all_specializable = false;
                    break;
                }
            };
            handlers.insert(arm.op_id, fast);
        }
        if !all_specializable || handlers.is_empty() {
            continue;
        }

        // Verify no in-frame (`Fn` / tail-resumptive `ctl`) handler re-entrantly invokes any op
        // handled by this `WithCtlFast` frame (preserving dynamic handler-frame detachment).
        // `AbortCtl` adapters run strictly after unwinding out of the frame so they are exempt.
        let handled_ops: BTreeSet<u64> = handlers.keys().copied().collect();
        let handlers_non_reentrant = handlers.values().all(|h| {
            matches!(h, FastHandler::AbortCtl { .. })
                || performs.get(h.func().0).is_some_and(|opt| {
                    opt.as_ref()
                        .is_some_and(|ops| ops.is_disjoint(&handled_ops))
                })
        });
        if !handlers_non_reentrant {
            continue;
        }

        let outer_handlers_effect_free = handlers.values().all(|h| {
            performs
                .get(h.func().0)
                .is_some_and(|opt| opt.as_ref().is_some_and(BTreeSet::is_empty))
        });

        // Check whether we can specialize via stateless transitive callee-subgraph cloning
        // (supports HOF bridges like `Aio::host` with nested user closures & `defer` helpers),
        // or via direct single-body inlining (required when abort-only `ctl` jumps are present).
        let all_stateless_direct = handlers.values().all(|h| match *h {
            FastHandler::Fn { env, .. }
            | FastHandler::TailDirectCtl { env, .. }
            | FastHandler::TailPackedCtl { env, .. } => setup.zero_handles.contains(&env),
            FastHandler::AbortCtl { .. } => false,
        });
        let stateless_subgraph = if all_stateless_direct {
            collect_specializable_subgraph(
                body_fn,
                program,
                &handlers,
                &handled_ops,
                outer_handlers_effect_free,
                performs,
            )
        } else {
            None
        };
        if stateless_subgraph.is_none()
            && !body_is_specializable(
                body_func,
                program,
                &handlers,
                &handled_ops,
                outer_handlers_effect_free,
                performs,
            )
        {
            continue;
        }

        let append_blocks = setup
            .array_append_blocks
            .get(entries_r)
            .cloned()
            .unwrap_or_default();
        let dead_append_blocks = if setup.reg_use_count.get(entries_r).copied().unwrap_or(0)
            == append_blocks.len() + 1
        {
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
            entries_r: *entries_r,
            handlers,
            dead_append_blocks,
            stateless_subgraph,
        });
    }
    None
}

/// Checks whether an inner `WithCtl*` or `HandlerPushFn*` inside a body being specialized by an
/// outer `WithCtlFast` is completely orthogonal: outer handlers are effect-free (so inner handler
/// detachment is unobservable), inner handled ops do not shadow outer `handled_ops`, and neither
/// the inner body nor inner handlers perform any op in `handled_ops`.
#[allow(clippy::too_many_arguments)]
fn inner_handler_is_orthogonal(
    target: &Target,
    arguments: &[Register],
    setup: &CtlSetup,
    program: &Program,
    handled_ops: &BTreeSet<u64>,
    outer_handlers_effect_free: bool,
    outer_has_abort_ctl: bool,
    performs: &[Option<BTreeSet<u64>>],
) -> bool {
    if !outer_handlers_effect_free {
        return false;
    }
    let fn_disjoint = |fid: FunctionId| {
        performs
            .get(fid.0)
            .is_some_and(|opt| opt.as_ref().is_some_and(|ops| ops.is_disjoint(handled_ops)))
    };
    match target {
        Target::Runtime(op @ (RuntimeOp::WithCtl | RuntimeOp::WithCtlFast)) => {
            if *op == RuntimeOp::WithCtl && outer_has_abort_ctl {
                return false;
            }
            let Some((inner_body, _, inner_arms)) =
                resolve_with_ctl_call(arguments, setup, program)
            else {
                return false;
            };
            inner_arms
                .iter()
                .all(|a| !handled_ops.contains(&a.op_id) && fn_disjoint(a.handler_fn))
                && fn_disjoint(inner_body)
        }
        Target::Runtime(RuntimeOp::HandlerPushFn) => {
            let [op_r, clos_r] = arguments else {
                return false;
            };
            let (Some(&op_id), Some(&(h_fn, _, _))) =
                (setup.int_consts.get(op_r), setup.known_closures.get(clos_r))
            else {
                return false;
            };
            !handled_ops.contains(&op_id) && fn_disjoint(h_fn)
        }
        Target::Runtime(RuntimeOp::HandlerPushFnFrame) => {
            let [entries_r] = arguments else {
                return false;
            };
            let Some(inner_arms) = resolve_handler_entries(*entries_r, setup) else {
                return false;
            };
            inner_arms
                .iter()
                .all(|a| !handled_ops.contains(&a.op_id) && fn_disjoint(a.handler_fn))
        }
        _ => false,
    }
}

/// Collects the minimal set of functions reachable via direct calls from `root_fn` that
/// transitively invoke at least one op in `handled_ops`, verifying that every function in the
/// subgraph has statically known effect ops compatible with `handlers` (no `Indirect`, no
/// overlapping inner handlers, no unknown ops). Always includes `root_fn`.
fn collect_specializable_subgraph(
    root_fn: FunctionId,
    program: &Program,
    handlers: &BTreeMap<u64, FastHandler>,
    handled_ops: &BTreeSet<u64>,
    outer_handlers_effect_free: bool,
    performs: &[Option<BTreeSet<u64>>],
) -> Option<Vec<FunctionId>> {
    let mut visited = BTreeSet::new();
    let mut queue = std::collections::VecDeque::new();
    visited.insert(root_fn);
    queue.push_back(root_fn);
    let mut out = Vec::new();
    while let Some(fid) = queue.pop_front() {
        let func = program.functions.get(fid.0)?;
        let Some(Some(_)) = performs.get(fid.0) else {
            return None;
        };
        let setup = collect_ctl_setup(func);
        for &bid in &setup.order {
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
                    | RuntimeOp::CallFnHandler2),
                ) => {
                    let op_r = arguments.first()?;
                    let op_id = setup.int_consts.get(op_r)?;
                    let call_arity = match op {
                        RuntimeOp::CallFnHandler0 => 0,
                        RuntimeOp::CallFnHandler1 => 1,
                        _ => 2,
                    };
                    if let Some(h) = handlers.get(op_id)
                        && !matches!(h, FastHandler::Fn { arity, .. } if *arity == call_arity)
                    {
                        return None;
                    }
                }
                Target::Runtime(RuntimeOp::HandlerEnterFn) => {
                    let op_r = arguments.first()?;
                    let op_id = setup.int_consts.get(op_r)?;
                    if handled_ops.contains(op_id) {
                        return None;
                    }
                }
                Target::Runtime(
                    op @ (RuntimeOp::PerformCtl0 | RuntimeOp::PerformCtl1 | RuntimeOp::PerformCtl2),
                ) => {
                    let op_r = arguments.first()?;
                    let op_id = setup.int_consts.get(op_r)?;
                    let call_arity = match op {
                        RuntimeOp::PerformCtl0 => 0,
                        RuntimeOp::PerformCtl1 => 1,
                        _ => 2,
                    };
                    if let Some(h) = handlers.get(op_id)
                        && !matches!(
                            h,
                            FastHandler::TailDirectCtl { op_arity, .. } if *op_arity == call_arity
                        )
                    {
                        return None;
                    }
                }
                Target::Runtime(RuntimeOp::PerformCtl) => {
                    let op_r = arguments.first()?;
                    let op_id = setup.int_consts.get(op_r)?;
                    if let Some(h) = handlers.get(op_id)
                        && !matches!(h, FastHandler::TailPackedCtl { .. })
                    {
                        return None;
                    }
                }
                Target::Runtime(
                    RuntimeOp::WithCtl
                    | RuntimeOp::WithCtlFast
                    | RuntimeOp::HandlerPushFn
                    | RuntimeOp::HandlerPushFnFrame,
                ) => {
                    if !inner_handler_is_orthogonal(
                        target,
                        arguments,
                        &setup,
                        program,
                        handled_ops,
                        outer_handlers_effect_free,
                        false,
                        performs,
                    ) {
                        return None;
                    }
                }
                Target::Runtime(
                    RuntimeOp::ParJoin
                    | RuntimeOp::ConcSpawn
                    | RuntimeOp::ConcRace
                    | RuntimeOp::ConcRaceAny
                    | RuntimeOp::ConcBlocking,
                )
                | Target::Indirect { .. } => {
                    return None;
                }
                Target::Function(callee)
                | Target::FunctionWithEnv {
                    function: callee, ..
                } => {
                    let Some(Some(callee_ops)) = performs.get(callee.0) else {
                        return None;
                    };
                    if !callee_ops.is_disjoint(handled_ops) && visited.insert(*callee) {
                        if visited.len() > 32 {
                            return None;
                        }
                        queue.push_back(*callee);
                    }
                }
                Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {}
            }
        }
        out.push(fid);
    }
    Some(out)
}

fn body_is_specializable(
    body: &Function,
    program: &Program,
    handlers: &BTreeMap<u64, FastHandler>,
    handled_ops: &BTreeSet<u64>,
    outer_handlers_effect_free: bool,
    performs: &[Option<BTreeSet<u64>>],
) -> bool {
    let setup = collect_ctl_setup(body);
    let has_abort_ctl = handlers
        .values()
        .any(|h| matches!(h, FastHandler::AbortCtl { .. }));
    for &bid in &setup.order {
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
                op @ (RuntimeOp::CallFnHandler0
                | RuntimeOp::CallFnHandler1
                | RuntimeOp::CallFnHandler2),
            ) => {
                let Some(op_r) = arguments.first() else {
                    return false;
                };
                let Some(op_id) = setup.int_consts.get(op_r) else {
                    return false;
                };
                let call_arity = match op {
                    RuntimeOp::CallFnHandler0 => 0,
                    RuntimeOp::CallFnHandler1 => 1,
                    _ => 2,
                };
                if let Some(h) = handlers.get(op_id)
                    && !matches!(h, FastHandler::Fn { arity, .. } if *arity == call_arity)
                {
                    return false;
                }
            }
            Target::Runtime(RuntimeOp::HandlerEnterFn) => {
                let Some(op_r) = arguments.first() else {
                    return false;
                };
                let Some(op_id) = setup.int_consts.get(op_r) else {
                    return false;
                };
                if handled_ops.contains(op_id) {
                    return false;
                }
            }
            Target::Runtime(
                op @ (RuntimeOp::PerformCtl0 | RuntimeOp::PerformCtl1 | RuntimeOp::PerformCtl2),
            ) => {
                let Some(op_r) = arguments.first() else {
                    return false;
                };
                let Some(op_id) = setup.int_consts.get(op_r) else {
                    return false;
                };
                let call_arity = match op {
                    RuntimeOp::PerformCtl0 => 0,
                    RuntimeOp::PerformCtl1 => 1,
                    _ => 2,
                };
                if let Some(h) = handlers.get(op_id)
                    && !matches!(
                        h,
                        FastHandler::TailDirectCtl { op_arity, .. } if *op_arity == call_arity
                    )
                {
                    return false;
                }
            }
            Target::Runtime(RuntimeOp::PerformCtl) => {
                let Some(op_r) = arguments.first() else {
                    return false;
                };
                let Some(op_id) = setup.int_consts.get(op_r) else {
                    return false;
                };
                if let Some(h) = handlers.get(op_id)
                    && !matches!(
                        h,
                        FastHandler::AbortCtl { .. } | FastHandler::TailPackedCtl { .. }
                    )
                {
                    return false;
                }
            }
            Target::Runtime(
                RuntimeOp::WithCtl
                | RuntimeOp::WithCtlFast
                | RuntimeOp::HandlerPushFn
                | RuntimeOp::HandlerPushFnFrame,
            ) => {
                if !inner_handler_is_orthogonal(
                    target,
                    arguments,
                    &setup,
                    program,
                    handled_ops,
                    outer_handlers_effect_free,
                    has_abort_ctl,
                    performs,
                ) {
                    return false;
                }
            }
            Target::Runtime(
                RuntimeOp::ParJoin
                | RuntimeOp::ConcSpawn
                | RuntimeOp::ConcRace
                | RuntimeOp::ConcRaceAny
                | RuntimeOp::ConcBlocking,
            )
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

/// Phase 0: for any `WithCtl` or `WithCtlFast` callsite whose body has a known transitive effect
/// set `Some(body_ops)`, prunes handler arms whose `op_id` is never performed by `body_fn`.
/// - If zero arms remain active, replaces `WithCtl*` with a direct call to `body_fn(body_env)`
///   and elides the dead `entries` setup.
/// - If dead arms are pruned from a `WithCtl` and no remaining active arm requires a coroutine
///   stack (`tag == 1`), demotes `RuntimeOp::WithCtl` to `RuntimeOp::WithCtlFast` so Tier 1
///   specialization can run on the next iteration.
fn prune_and_demote_with_ctl(
    program: &mut Program,
    caller_id: FunctionId,
    performs: &[Option<BTreeSet<u64>>],
) -> bool {
    enum PrunePlan {
        ElideAll {
            call_block: BlockId,
            body_fn: FunctionId,
            body_env: Register,
            entries_r: Register,
            dead_appends: Vec<(BlockId, BlockId)>,
        },
        PruneArms {
            call_block: BlockId,
            demote_to_fast: bool,
            dead_appends: Vec<(BlockId, BlockId)>,
        },
    }

    let plan = {
        let Some(caller) = program.functions.get(caller_id.0) else {
            return false;
        };
        let setup = collect_ctl_setup(caller);
        let mut found = None;
        for &bid in &setup.order {
            let Some(block) = caller.blocks.get(bid.0) else {
                continue;
            };
            let Some(Terminator::Invoke {
                target: Target::Runtime(op @ (RuntimeOp::WithCtl | RuntimeOp::WithCtlFast)),
                arguments,
                ..
            }) = &block.terminator
            else {
                continue;
            };
            let [entries_r, _thunk_r] = arguments.as_slice() else {
                continue;
            };
            let Some((body_fn, body_env, arms)) = resolve_with_ctl_call(arguments, &setup, program)
            else {
                continue;
            };
            if body_fn == caller_id {
                continue;
            }
            let Some(Some(body_ops)) = performs.get(body_fn.0) else {
                continue;
            };
            let Some(append_blocks) = setup.array_append_blocks.get(entries_r) else {
                continue;
            };
            if append_blocks.len() != arms.len() * 3 {
                continue;
            }
            let entries_exclusive =
                setup.reg_use_count.get(entries_r).copied().unwrap_or(0) == append_blocks.len() + 1;

            let mut active_has_stackful = false;
            let mut active_count = 0usize;
            let mut dead_appends = Vec::new();
            for (arm_idx, arm) in arms.iter().enumerate() {
                if body_ops.contains(&arm.op_id) {
                    active_count += 1;
                    if arm.tag == 1 {
                        active_has_stackful = true;
                    }
                } else if let Some(triple) = append_blocks.get(arm_idx * 3..arm_idx * 3 + 3) {
                    dead_appends.extend_from_slice(triple);
                }
            }

            if active_count == 0 {
                found = Some(PrunePlan::ElideAll {
                    call_block: bid,
                    body_fn,
                    body_env,
                    entries_r: *entries_r,
                    dead_appends: if entries_exclusive {
                        append_blocks.clone()
                    } else {
                        Vec::new()
                    },
                });
                break;
            }

            let demote_to_fast = *op == RuntimeOp::WithCtl && !active_has_stackful;
            if entries_exclusive && (!dead_appends.is_empty() || demote_to_fast) {
                found = Some(PrunePlan::PruneArms {
                    call_block: bid,
                    demote_to_fast,
                    dead_appends,
                });
                break;
            }
        }
        found
    };

    let Some(plan) = plan else {
        return false;
    };
    let Some(caller) = program.functions.get_mut(caller_id.0) else {
        return false;
    };
    match plan {
        PrunePlan::ElideAll {
            call_block,
            body_fn,
            body_env,
            entries_r,
            dead_appends,
        } => {
            if let Some(block) = caller.blocks.get_mut(call_block.0)
                && let Some(Terminator::Invoke {
                    target, arguments, ..
                }) = &mut block.terminator
            {
                *target = Target::FunctionWithEnv {
                    function: body_fn,
                    environment: body_env,
                };
                arguments.clear();
            }
            elide_append_blocks_and_dead_setup(caller, &dead_appends, Some(entries_r));
            true
        }
        PrunePlan::PruneArms {
            call_block,
            demote_to_fast,
            dead_appends,
        } => {
            if demote_to_fast
                && let Some(block) = caller.blocks.get_mut(call_block.0)
                && let Some(Terminator::Invoke { target, .. }) = &mut block.terminator
            {
                *target = Target::Runtime(RuntimeOp::WithCtlFast);
            }
            elide_append_blocks_and_dead_setup(caller, &dead_appends, None);
            true
        }
    }
}

fn specialize_function(
    program: &mut Program,
    caller_id: FunctionId,
    performs: &[Option<BTreeSet<u64>>],
) -> bool {
    let mut changed = false;
    for _ in 0..8 {
        if prune_and_demote_with_ctl(program, caller_id, performs) {
            changed = true;
            continue;
        }
        let site = {
            let Some(caller) = program.functions.get(caller_idx(caller_id)) else {
                break;
            };
            find_abort_ctl_site(caller, caller_id, program, performs)
        };
        let Some(site) = site else {
            break;
        };
        if let Some(subgraph) = &site.stateless_subgraph {
            apply_stateless_subgraph_specialization(program, caller_id, &site, subgraph);
            changed = true;
            continue;
        }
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

fn elide_dead_entries_setup(caller: &mut Function, site: &AbortCtlSite) {
    elide_append_blocks_and_dead_setup(caller, &site.dead_append_blocks, Some(site.entries_r));
}

fn elide_append_blocks_and_dead_setup(
    caller: &mut Function,
    dead_append_blocks: &[(BlockId, BlockId)],
    dead_entries_reg: Option<Register>,
) {
    for &(append_bid, append_normal) in dead_append_blocks {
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
    // Remove the now-dead `ArrayNew` instruction that produced `dead_entries_reg`, if any.
    if let Some(entries_r) = dead_entries_reg {
        for blk in &mut caller.blocks {
            blk.instructions.retain(|(dst, inst)| {
                !(*dst == entries_r
                    && matches!(
                        inst,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::ArrayNew,
                            ..
                        }
                    ))
            });
        }
    }
    // Also clean up any now-dead `Closure` / `ArrayNew` instructions whose results are no longer read.
    for _ in 0..3 {
        let mut read_regs: BTreeSet<Register> = BTreeSet::new();
        for bid in caller.rpo() {
            let Some(blk) = caller.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &blk.instructions {
                inst.visit_reads(|r| {
                    read_regs.insert(r);
                });
            }
            if let Some(term) = &blk.terminator {
                term.visit_reads(|r| {
                    read_regs.insert(r);
                });
            }
        }
        let mut removed = false;
        for blk in &mut caller.blocks {
            let before = blk.instructions.len();
            blk.instructions.retain(|(dst, inst)| {
                !(matches!(
                    inst,
                    Instruction::RuntimeCall {
                        op: RuntimeOp::Closure | RuntimeOp::ArrayNew,
                        ..
                    }
                ) && !read_regs.contains(dst))
            });
            if blk.instructions.len() != before {
                removed = true;
            }
        }
        if !removed {
            break;
        }
    }
}

fn apply_stateless_subgraph_specialization(
    program: &mut Program,
    caller_id: FunctionId,
    site: &AbortCtlSite,
    subgraph: &[FunctionId],
) {
    let mut clone_map: HashMap<FunctionId, FunctionId> = HashMap::new();
    for &orig_fid in subgraph {
        let Some(orig_fn) = program.functions.get(orig_fid.0) else {
            return;
        };
        let new_fid = FunctionId(program.functions.len());
        let mut cloned = clone_function(orig_fn);
        cloned.name = format!("{}_ctl_spec_{}", cloned.name, new_fid.0);
        cloned.symbol = format!("{}_ctl_spec_{}", cloned.symbol, new_fid.0);
        program.functions.push(cloned);
        clone_map.insert(orig_fid, new_fid);
    }

    for &orig_fid in subgraph {
        let Some(&new_fid) = clone_map.get(&orig_fid) else {
            continue;
        };
        let Some(func) = program.functions.get_mut(new_fid.0) else {
            continue;
        };
        let int_consts = collect_int_consts(func);
        for bid_idx in 0..func.blocks.len() {
            enum Action {
                RemapCallee(FunctionId),
                DirectFn(FunctionId, Vec<Register>),
                DirectTailCtl(FunctionId, Vec<Register>),
            }
            let action = {
                let Some(block) = func.blocks.get(bid_idx) else {
                    continue;
                };
                match &block.terminator {
                    Some(Terminator::Invoke {
                        target: Target::Function(callee),
                        ..
                    }) => clone_map.get(callee).copied().map(Action::RemapCallee),
                    Some(Terminator::Invoke {
                        target:
                            Target::FunctionWithEnv {
                                function: callee, ..
                            },
                        ..
                    }) => clone_map.get(callee).copied().map(Action::RemapCallee),
                    Some(Terminator::Invoke {
                        target:
                            Target::Runtime(
                                RuntimeOp::CallFnHandler0
                                | RuntimeOp::CallFnHandler1
                                | RuntimeOp::CallFnHandler2,
                            ),
                        arguments,
                        ..
                    }) => {
                        if let Some((op_r, rest)) = arguments.split_first()
                            && let Some(&op_id) = int_consts.get(op_r)
                            && let Some(&FastHandler::Fn { func: h_fn, .. }) =
                                site.handlers.get(&op_id)
                        {
                            Some(Action::DirectFn(h_fn, rest.to_vec()))
                        } else {
                            None
                        }
                    }
                    Some(Terminator::Invoke {
                        target:
                            Target::Runtime(
                                RuntimeOp::PerformCtl0
                                | RuntimeOp::PerformCtl1
                                | RuntimeOp::PerformCtl2,
                            ),
                        arguments,
                        ..
                    }) => {
                        if let Some((op_r, rest)) = arguments.split_first()
                            && let Some(&op_id) = int_consts.get(op_r)
                            && let Some(&FastHandler::TailDirectCtl { func: h_fn, .. }) =
                                site.handlers.get(&op_id)
                        {
                            Some(Action::DirectTailCtl(h_fn, rest.to_vec()))
                        } else {
                            None
                        }
                    }
                    Some(Terminator::Invoke {
                        target: Target::Runtime(RuntimeOp::PerformCtl),
                        arguments,
                        ..
                    }) => {
                        if let [op_r, packed_r] = arguments.as_slice()
                            && let Some(&op_id) = int_consts.get(op_r)
                            && let Some(&FastHandler::TailPackedCtl { func: h_fn, .. }) =
                                site.handlers.get(&op_id)
                        {
                            Some(Action::DirectTailCtl(h_fn, vec![*packed_r]))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            match action {
                Some(Action::RemapCallee(mapped)) => {
                    if let Some(blk) = func.blocks.get_mut(bid_idx)
                        && let Some(Terminator::Invoke { target, .. }) = &mut blk.terminator
                    {
                        match target {
                            Target::Function(f) => *f = mapped,
                            Target::FunctionWithEnv { function, .. } => *function = mapped,
                            _ => {}
                        }
                    }
                }
                Some(Action::DirectFn(h_fn, call_args)) => {
                    let env_zero = alloc_reg(func, MirTy::Unit);
                    if let Some(blk) = func.blocks.get_mut(bid_idx) {
                        blk.instructions.push((env_zero, Instruction::Handle(0)));
                        if let Some(Terminator::Invoke {
                            target, arguments, ..
                        }) = &mut blk.terminator
                        {
                            *target = Target::FunctionWithEnv {
                                function: h_fn,
                                environment: env_zero,
                            };
                            *arguments = call_args;
                        }
                    }
                }
                Some(Action::DirectTailCtl(h_fn, mut call_args)) => {
                    let env_zero = alloc_reg(func, MirTy::Unit);
                    let dummy_k = alloc_reg(func, MirTy::Unit);
                    call_args.push(dummy_k);
                    if let Some(blk) = func.blocks.get_mut(bid_idx) {
                        blk.instructions.push((env_zero, Instruction::Handle(0)));
                        blk.instructions.push((dummy_k, Instruction::Handle(0)));
                        if let Some(Terminator::Invoke {
                            target, arguments, ..
                        }) = &mut blk.terminator
                        {
                            *target = Target::FunctionWithEnv {
                                function: h_fn,
                                environment: env_zero,
                            };
                            *arguments = call_args;
                        }
                    }
                }
                None => {}
            }
        }
    }

    let Some(&spec_body) = clone_map.get(&site.body_fn) else {
        return;
    };
    if let Some(caller) = program.functions.get_mut(caller_id.0) {
        if let Some(block) = caller.blocks.get_mut(site.call_block.0)
            && let Some(Terminator::Invoke {
                target, arguments, ..
            }) = &mut block.terminator
        {
            *target = Target::FunctionWithEnv {
                function: spec_body,
                environment: site.body_env,
            };
            arguments.clear();
        }
        elide_dead_entries_setup(caller, site);
    }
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
    for (&op_id, &handler) in &site.handlers {
        let FastHandler::AbortCtl {
            func: adapter_fn,
            env: adapter_env,
        } = handler
        else {
            continue;
        };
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

    // 3. Rewrite every cloned handled op (`CallFnHandler*`, `PerformCtl*`, `PerformCtl`) into
    //    either a direct `FunctionWithEnv` call (for `Fn` and tail-resumptive `ctl` arms) or a
    //    direct `Jump` + cloned LIFO cleanup chain (for abort-only `ctl` arms).
    let cloned_bids: Vec<BlockId> = block_map
        .iter()
        .filter(|(old, _)| **old != BlockId(1))
        .map(|(_, &new_bid)| new_bid)
        .collect();
    let int_consts = collect_int_consts(caller);

    enum RewriteKind {
        DirectFn {
            func: FunctionId,
            env: Register,
            call_args: Vec<Register>,
        },
        DirectTailCtl {
            func: FunctionId,
            env: Register,
            call_args: Vec<Register>,
        },
        Abort {
            packed_r: Register,
            local_unwind: BlockId,
            abort_bid: BlockId,
        },
    }

    for bid in cloned_bids {
        let rewrite = {
            let Some(block) = caller.blocks.get(bid.0) else {
                continue;
            };
            match &block.terminator {
                Some(Terminator::Invoke {
                    target:
                        Target::Runtime(
                            RuntimeOp::CallFnHandler0
                            | RuntimeOp::CallFnHandler1
                            | RuntimeOp::CallFnHandler2,
                        ),
                    arguments,
                    ..
                }) => {
                    if let Some((op_r, rest)) = arguments.split_first()
                        && let Some(&op_id) = int_consts.get(op_r)
                        && let Some(&FastHandler::Fn { func, env, .. }) = site.handlers.get(&op_id)
                    {
                        Some(RewriteKind::DirectFn {
                            func,
                            env,
                            call_args: rest.to_vec(),
                        })
                    } else {
                        None
                    }
                }
                Some(Terminator::Invoke {
                    target:
                        Target::Runtime(
                            RuntimeOp::PerformCtl0
                            | RuntimeOp::PerformCtl1
                            | RuntimeOp::PerformCtl2,
                        ),
                    arguments,
                    ..
                }) => {
                    if let Some((op_r, rest)) = arguments.split_first()
                        && let Some(&op_id) = int_consts.get(op_r)
                        && let Some(&FastHandler::TailDirectCtl { func, env, .. }) =
                            site.handlers.get(&op_id)
                    {
                        Some(RewriteKind::DirectTailCtl {
                            func,
                            env,
                            call_args: rest.to_vec(),
                        })
                    } else {
                        None
                    }
                }
                Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::PerformCtl),
                    arguments,
                    unwind,
                    ..
                }) => {
                    if let [op_r, packed_r] = arguments.as_slice()
                        && let Some(&op_id) = int_consts.get(op_r)
                    {
                        match site.handlers.get(&op_id) {
                            Some(&FastHandler::TailPackedCtl { func, env }) => {
                                Some(RewriteKind::DirectTailCtl {
                                    func,
                                    env,
                                    call_args: vec![*packed_r],
                                })
                            }
                            Some(&FastHandler::AbortCtl { .. }) => {
                                abort_blocks
                                    .get(&op_id)
                                    .map(|&abort_bid| RewriteKind::Abort {
                                        packed_r: *packed_r,
                                        local_unwind: *unwind,
                                        abort_bid,
                                    })
                            }
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        let Some(rewrite) = rewrite else {
            continue;
        };

        match rewrite {
            RewriteKind::DirectFn {
                func,
                env,
                call_args,
            } => {
                if let Some(block) = caller.blocks.get_mut(bid.0)
                    && let Some(Terminator::Invoke {
                        target, arguments, ..
                    }) = &mut block.terminator
                {
                    *target = Target::FunctionWithEnv {
                        function: func,
                        environment: env,
                    };
                    *arguments = call_args;
                }
            }
            RewriteKind::DirectTailCtl {
                func,
                env,
                mut call_args,
            } => {
                let dummy_k = alloc_reg(caller, MirTy::Unit);
                call_args.push(dummy_k);
                if let Some(block) = caller.blocks.get_mut(bid.0) {
                    block.instructions.push((dummy_k, Instruction::Handle(0)));
                    if let Some(Terminator::Invoke {
                        target, arguments, ..
                    }) = &mut block.terminator
                    {
                        *target = Target::FunctionWithEnv {
                            function: func,
                            environment: env,
                        };
                        *arguments = call_args;
                    }
                }
            }
            RewriteKind::Abort {
                packed_r,
                local_unwind,
                abort_bid,
            } => {
                if local_unwind == site.unwind {
                    if let Some(block) = caller.blocks.get_mut(bid.0) {
                        block.terminator = Some(Terminator::Jump(abort_bid, vec![packed_r]));
                    }
                } else {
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
        }
    }

    // 4. Elide now-dead `Append(entries, _)` invokes and dead `ArrayNew` / `Closure` setup.
    elide_dead_entries_setup(caller, site);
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
