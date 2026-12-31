use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{
    Block, BlockId, Function, FunctionId, Instruction, Program, Register, RuntimeOp, Target,
    Terminator,
};

const MAX_INLINE_ROUNDS: usize = 4;
const SMALL_CALLEE_BLOCKS: usize = 20;
const MAX_CALLER_BLOCKS: usize = 600;
const ALWAYS_INLINE_MAX_BLOCKS: usize = 120;
const CLOSURE_INLINE_MAX_BLOCKS: usize = 60;
const CLOSURE_FACTORY_MAX_BLOCKS: usize = 256;

/// Runs closure devirtualization, dead closure op elimination, and unwind-safe MIR inlining,
/// optimizing only the functions modified in each round.
pub(crate) fn inline_program(program: &mut Program) {
    for _ in 0..MAX_INLINE_ROUNDS {
        let mut dirty = BTreeSet::new();
        for (idx, function) in program.functions.iter_mut().enumerate() {
            if devirtualize_closures(function) | eliminate_dead_closure_ops(function) {
                dirty.insert(FunctionId(idx));
            }
        }
        let recursive = find_recursive_functions(program);
        inline_pass(program, &recursive, &mut dirty);
        if dirty.is_empty() {
            break;
        }
        super::opt::optimize_functions(program, &dirty);
    }
    for function in &mut program.functions {
        if devirtualize_closures(function) | eliminate_dead_closure_ops(function) {
            super::opt::optimize_function(function);
        }
    }
}

/// Rewrites `Target::Indirect` calls whose closure comes from a statically known
/// `lrt_closure(FunctionAddress(fn_id), RawU64(arity), env)` into direct
/// `Target::FunctionWithEnv { function: fn_id, environment: env }` calls.
pub(crate) fn devirtualize_closures(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut fn_addrs: HashMap<Register, FunctionId> = HashMap::new();
    let mut raw_u64s: HashMap<Register, u64> = HashMap::new();
    let mut known_closures: HashMap<Register, (FunctionId, usize, Register)> = HashMap::new();
    let mut addr_of: HashMap<Register, (Register, Option<usize>)> = HashMap::new();
    let mut env_of: HashMap<Register, Register> = HashMap::new();
    let mut const_zero: BTreeSet<Register> = BTreeSet::new();
    let mut tuple_slot0: HashMap<Register, Option<Register>> = HashMap::new();

    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::FunctionAddress(fid) => {
                    fn_addrs.insert(dst, *fid);
                }
                Instruction::RawU64(val) => {
                    raw_u64s.insert(dst, *val);
                }
                Instruction::ConstSmallInt(0) => {
                    const_zero.insert(dst);
                }
                Instruction::Integer(b) if b.as_ref() == b"0" => {
                    const_zero.insert(dst);
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::Tuple1,
                    arguments,
                } if arguments.len() == 1 => {
                    if let Some(&v0) = arguments.first() {
                        tuple_slot0.insert(dst, Some(v0));
                    }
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
        if let Some(Terminator::Invoke {
            target: Target::Runtime(op),
            arguments,
            normal,
            ..
        }) = &block.terminator
        {
            let res = function
                .blocks
                .get(normal.0)
                .and_then(|b| b.params.first().copied());
            match (*op, arguments.as_slice(), res) {
                (RuntimeOp::Closure, [addr_r, arity_r, env_r], Some(clos_r)) => {
                    if let (Some(&fid), Some(&arity)) =
                        (fn_addrs.get(addr_r), raw_u64s.get(arity_r))
                        && let Ok(arity_usize) = usize::try_from(arity)
                    {
                        known_closures.insert(clos_r, (fid, arity_usize, *env_r));
                    }
                }
                (RuntimeOp::Store, [obj_r, idx_r, val_r], _) => {
                    if const_zero.contains(idx_r) {
                        tuple_slot0
                            .entry(*obj_r)
                            .and_modify(|slot| *slot = None)
                            .or_insert(Some(*val_r));
                    }
                }
                (RuntimeOp::Load, [obj_r, idx_r], Some(out_r)) => {
                    if const_zero.contains(idx_r)
                        && let Some(Some(stored)) = tuple_slot0.get(obj_r)
                        && let Some(&info) = known_closures.get(stored)
                    {
                        known_closures.insert(out_r, info);
                    }
                }
                (RuntimeOp::ClosureAddress, [clos_r, arity_r], Some(out_r)) => {
                    let arity = raw_u64s.get(arity_r).and_then(|&v| usize::try_from(v).ok());
                    addr_of.insert(out_r, (*clos_r, arity));
                }
                (RuntimeOp::ClosureEnvironment, [clos_r], Some(out_r)) => {
                    env_of.insert(out_r, *clos_r);
                }
                _ => {}
            }
        }
    }

    // Propagate known closures across single-value Jump block parameters.
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();
    for &bid in &order {
        if let Some(Terminator::Jump(target, args)) = function
            .blocks
            .get(bid.0)
            .and_then(|b| b.terminator.as_ref())
        {
            incoming.entry(*target).or_default().push(args.clone());
        }
    }
    for _ in 0..4 {
        let mut grew = false;
        for (&bid, edges) in &incoming {
            let Some(params) = function.blocks.get(bid.0).map(|b| b.params.clone()) else {
                continue;
            };
            for (idx, param) in params.into_iter().enumerate() {
                if known_closures.contains_key(&param) {
                    continue;
                }
                let mut agreed: Option<(FunctionId, usize, Register)> = None;
                let mut ok = !edges.is_empty();
                for edge in edges {
                    let Some(&arg) = edge.get(idx) else {
                        ok = false;
                        break;
                    };
                    if arg == param {
                        continue;
                    }
                    let Some(&info) = known_closures.get(&arg) else {
                        ok = false;
                        break;
                    };
                    match agreed {
                        None => agreed = Some(info),
                        Some(prev) if prev == info => {}
                        Some(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && let Some(info) = agreed {
                    known_closures.insert(param, info);
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }

    let mut changed = false;
    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        if let Some(Terminator::Invoke {
            target, arguments, ..
        }) = &mut block.terminator
            && let Target::Indirect {
                address,
                environment,
            } = target
            && let Some(&(clos_a, checked_arity)) = addr_of.get(address)
            && let Some(&clos_e) = env_of.get(environment)
            && clos_a == clos_e
            && let Some(&(fid, arity, env_reg)) = known_closures.get(&clos_a)
            && checked_arity.is_none_or(|a| a == arity)
            && arguments.len() == arity
        {
            *target = Target::FunctionWithEnv {
                function: fid,
                environment: env_reg,
            };
            changed = true;
        }
    }
    // Fold standalone `ClosureAddress(known_closure, arity)` (for example, `&no(up)` C FFI
    // function pointers) directly to `FunctionAddress(fid)` so dead `RuntimeOp::Closure`
    // allocations can be eliminated cleanly in `@no(gc)`.
    for &bid in &order {
        let fold_info = function
            .blocks
            .get(bid.0)
            .and_then(|block| match &block.terminator {
                Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::ClosureAddress),
                    arguments,
                    normal,
                    keep_result: true,
                    ..
                }) => {
                    let [clos_r, arity_r] = arguments.as_slice() else {
                        return None;
                    };
                    let &(fid, arity, _) = known_closures.get(clos_r)?;
                    let expected_arity =
                        raw_u64s.get(arity_r).and_then(|&v| usize::try_from(v).ok());
                    expected_arity
                        .is_none_or(|a| a == arity)
                        .then_some((fid, *normal))
                }
                _ => None,
            });
        if let Some((fid, normal)) = fold_info {
            let addr_reg = Register(function.registers);
            function.registers += 1;
            function.reg_types.push(crate::MirTy::RawFnPtr);
            if let Some(block) = function.blocks.get_mut(bid.0) {
                block
                    .instructions
                    .push((addr_reg, Instruction::FunctionAddress(fid)));
                block.terminator = Some(Terminator::Jump(normal, vec![addr_reg]));
                changed = true;
            }
        }
    }
    changed
}

/// Removes dead `lrt_closure`, `lrt_closure_address`, and `lrt_closure_environment` calls
/// whose result register is never read anywhere in `function` and whose `normal` block has
/// only a single predecessor.
pub(crate) fn eliminate_dead_closure_ops(function: &mut Function) -> bool {
    let mut changed = false;
    for _ in 0..4 {
        let order = function.rpo();
        let mut used = BTreeSet::new();
        let mut pred_count: HashMap<BlockId, usize> = HashMap::new();
        for &bid in &order {
            let Some(block) = function.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                inst.visit_reads(|r| {
                    used.insert(r);
                });
            }
            if let Some(term) = &block.terminator {
                term.visit_reads(|r| {
                    used.insert(r);
                });
                for succ in term.successors() {
                    *pred_count.entry(succ).or_insert(0) += 1;
                }
            }
        }
        let mut round_changed = false;
        for &bid in &order {
            let dead_target = {
                let Some(block) = function.blocks.get(bid.0) else {
                    continue;
                };
                match &block.terminator {
                    Some(Terminator::Invoke {
                        target:
                            Target::Runtime(
                                RuntimeOp::Closure
                                | RuntimeOp::ClosureAddress
                                | RuntimeOp::ClosureEnvironment,
                            ),
                        normal,
                        ..
                    }) if pred_count.get(normal).copied().unwrap_or(0) == 1 => {
                        let normal_unused = function
                            .blocks
                            .get(normal.0)
                            .is_some_and(|nb| nb.params.iter().all(|p| !used.contains(p)));
                        normal_unused.then_some(*normal)
                    }
                    _ => None,
                }
            };
            if let Some(normal) = dead_target {
                if let Some(nb) = function.blocks.get_mut(normal.0) {
                    nb.params.clear();
                }
                if let Some(block) = function.blocks.get_mut(bid.0) {
                    block.terminator = Some(Terminator::Jump(normal, Vec::new()));
                }
                round_changed = true;
                changed = true;
            }
            if let Some(block) = function.blocks.get_mut(bid.0) {
                let before = block.instructions.len();
                block.instructions.retain(|(dst, inst)| {
                    !matches!(
                        inst,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::Closure,
                            ..
                        }
                    ) || used.contains(dst)
                });
                if block.instructions.len() != before {
                    round_changed = true;
                    changed = true;
                }
            }
        }
        if !round_changed {
            break;
        }
    }
    changed
}

pub(crate) fn find_recursive_functions(program: &Program) -> BTreeSet<FunctionId> {
    let n = program.functions.len();
    let mut edges: Vec<BTreeSet<FunctionId>> = vec![BTreeSet::new(); n];
    for (idx, func) in program.functions.iter().enumerate() {
        for block in &func.blocks {
            if let Some(Terminator::Invoke {
                target:
                    Target::Function(callee)
                    | Target::FunctionWithEnv {
                        function: callee, ..
                    },
                ..
            }) = &block.terminator
                && callee.0 < n
                && let Some(adj) = edges.get_mut(idx)
            {
                adj.insert(*callee);
            }
        }
    }
    let mut recursive = BTreeSet::new();
    for start in 0..n {
        let mut visited = BTreeSet::new();
        let mut stack: Vec<FunctionId> = edges
            .get(start)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if cur.0 == start {
                recursive.insert(FunctionId(start));
                break;
            }
            if visited.insert(cur)
                && let Some(adj) = edges.get(cur.0)
            {
                for &next in adj {
                    stack.push(next);
                }
            }
        }
    }
    recursive
}

pub(crate) fn is_root_fail_block(callee: &Function) -> bool {
    let Some(b1) = callee.blocks.get(1) else {
        return false;
    };
    if !b1.params.is_empty() {
        return false;
    }
    match (b1.instructions.as_slice(), &b1.terminator) {
        ([(r, Instruction::Handle(0))], Some(Terminator::Return(ret))) => r == ret,
        _ => false,
    }
}

pub(crate) fn function_uses_environment(func: &Function) -> bool {
    func.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|(_, inst)| matches!(inst, Instruction::Environment))
    })
}

fn callee_has_indirect_call(func: &Function) -> bool {
    func.blocks.iter().any(|b| {
        matches!(
            b.terminator,
            Some(Terminator::Invoke {
                target: Target::Indirect { .. },
                ..
            })
        )
    })
}

fn caller_closure_regs(caller: &Function) -> BTreeSet<Register> {
    let mut closures = BTreeSet::new();
    for block in &caller.blocks {
        for &(dst, ref inst) in &block.instructions {
            if matches!(
                inst,
                Instruction::RuntimeCall {
                    op: RuntimeOp::Closure,
                    ..
                }
            ) {
                closures.insert(dst);
            }
        }
        if let Some(Terminator::Invoke {
            target: Target::Runtime(RuntimeOp::Closure),
            normal,
            ..
        }) = &block.terminator
            && let Some(res) = caller
                .blocks
                .get(normal.0)
                .and_then(|b| b.params.first().copied())
        {
            closures.insert(res);
        }
    }
    closures
}

fn is_closure_record_factory(func: &Function) -> bool {
    let mut has_closure = false;
    let mut has_record = false;
    for block in &func.blocks {
        for (_, inst) in &block.instructions {
            if let Instruction::RuntimeCall { op, .. } = inst {
                match op {
                    RuntimeOp::Closure => has_closure = true,
                    RuntimeOp::Record1
                    | RuntimeOp::Record2
                    | RuntimeOp::Record3
                    | RuntimeOp::Record4
                    | RuntimeOp::RecordNew => has_record = true,
                    _ => {}
                }
            }
        }
        match &block.terminator {
            Some(Terminator::Branch { .. }) => return false,
            Some(Terminator::Invoke { target, .. }) => match target {
                Target::Runtime(RuntimeOp::Closure) => has_closure = true,
                Target::Runtime(
                    RuntimeOp::Record1
                    | RuntimeOp::Record2
                    | RuntimeOp::Record3
                    | RuntimeOp::Record4
                    | RuntimeOp::RecordNew,
                ) => has_record = true,
                Target::Indirect { .. }
                | Target::Runtime(RuntimeOp::WithCtl | RuntimeOp::WithCtlFast) => {
                    return false;
                }
                _ => {}
            },
            _ => {}
        }
    }
    has_closure && has_record
}

fn callee_has_nogc_local_allocs(callee: &Function) -> bool {
    for block in &callee.blocks {
        for (_, inst) in &block.instructions {
            match inst {
                Instruction::StackCompositeInit { .. }
                | Instruction::StackArrayInit { .. }
                | Instruction::StackSretBuf(_)
                | Instruction::BoxF64(_) => return true,
                Instruction::RuntimeCall { op, .. } if crate::domains::is_arena_alloc_op(*op) => {
                    return true;
                }
                _ => {}
            }
        }
        if let Some(Terminator::Invoke {
            target: Target::Runtime(op),
            ..
        }) = &block.terminator
            && crate::domains::is_arena_alloc_op(*op)
        {
            return true;
        }
    }
    false
}

/// Enforces GC / NoGC / Arena memory-policy safety across inlining boundaries.
pub(crate) fn can_inline_across_policy(caller: &Function, callee: &Function) -> bool {
    if caller.mem_policy.is_strict() && !callee.mem_policy.is_unmanaged() {
        return false;
    }
    if callee.mem_policy == crate::MemPolicy::StrictArena
        && caller.mem_policy != crate::MemPolicy::StrictArena
    {
        return false;
    }
    if !caller.mem_policy.is_strict()
        && callee.mem_policy.is_strict()
        && (callee.sret_bytes > 0 || callee_has_nogc_local_allocs(callee))
    {
        return false;
    }
    true
}

fn should_inline_callee(
    caller: &Function,
    callee: &Function,
    callee_id: FunctionId,
    caller_id: FunctionId,
    recursive: &BTreeSet<FunctionId>,
    passes_closure: bool,
    is_nogc: bool,
) -> bool {
    if caller_id == callee_id || recursive.contains(&callee_id) {
        return false;
    }
    if !can_inline_across_policy(caller, callee) {
        return false;
    }
    if callee.blocks.len() < 2 || !is_root_fail_block(callee) {
        return false;
    }
    let caller_nogc = is_nogc || caller.mem_policy.is_strict();
    let max_caller_blocks = if caller_nogc { 1600 } else { MAX_CALLER_BLOCKS };
    if caller.blocks.len() + callee.blocks.len() > max_caller_blocks {
        return false;
    }
    if callee.inline_always {
        return callee.blocks.len() <= ALWAYS_INLINE_MAX_BLOCKS;
    }
    if passes_closure && callee_has_indirect_call(callee) {
        let limit = if caller_nogc {
            256
        } else {
            CLOSURE_INLINE_MAX_BLOCKS
        };
        return callee.blocks.len() <= limit;
    }
    if callee.blocks.len() <= CLOSURE_FACTORY_MAX_BLOCKS && is_closure_record_factory(callee) {
        return true;
    }
    if caller_nogc
        && callee.blocks.len() <= ALWAYS_INLINE_MAX_BLOCKS
        && callee.blocks.iter().any(|b| {
            matches!(
                b.terminator,
                Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::PerformCtl),
                    ..
                })
            )
        })
    {
        return true;
    }
    callee.blocks.len() <= SMALL_CALLEE_BLOCKS
}

fn inline_pass(
    program: &mut Program,
    recursive: &BTreeSet<FunctionId>,
    dirty: &mut BTreeSet<FunctionId>,
) {
    let count = program.functions.len();

    for caller_idx in 0..count {
        let caller_id = FunctionId(caller_idx);
        let Some(order) = program.functions.get(caller_idx).map(Function::rpo) else {
            continue;
        };
        let mut known_closures = program
            .functions
            .get(caller_idx)
            .map(caller_closure_regs)
            .unwrap_or_default();
        for bid in order {
            let site = {
                let Some(caller) = program.functions.get(caller_idx) else {
                    continue;
                };
                let Some(block) = caller.blocks.get(bid.0) else {
                    continue;
                };
                match &block.terminator {
                    Some(Terminator::Invoke {
                        target: Target::Function(callee_id),
                        arguments,
                        normal,
                        unwind,
                        cleanup,
                        ..
                    }) => Some((
                        *callee_id,
                        None,
                        arguments.clone(),
                        *normal,
                        *unwind,
                        *cleanup,
                    )),
                    Some(Terminator::Invoke {
                        target:
                            Target::FunctionWithEnv {
                                function: callee_id,
                                environment,
                            },
                        arguments,
                        normal,
                        unwind,
                        cleanup,
                        ..
                    }) => Some((
                        *callee_id,
                        Some(*environment),
                        arguments.clone(),
                        *normal,
                        *unwind,
                        *cleanup,
                    )),
                    _ => None,
                }
            };
            let Some((callee_id, env_reg, arguments, normal, unwind, cleanup)) = site else {
                continue;
            };
            // Never inline a `cleanup: true` invoke: codegen brackets the entire call with
            // `lrt_cleanup_enter` / `lrt_cleanup_leave` to suspend/restore `rt.unwinding`.
            if cleanup {
                continue;
            }
            let eligible = {
                let Some(caller) = program.functions.get(caller_idx) else {
                    continue;
                };
                let Some(callee) = program.functions.get(callee_id.0) else {
                    continue;
                };
                let passes_closure = arguments.iter().any(|arg| known_closures.contains(arg));
                should_inline_callee(
                    caller,
                    callee,
                    callee_id,
                    caller_id,
                    recursive,
                    passes_closure,
                    program.no.is_nogc(),
                ) && callee.arity == arguments.len()
                    && (env_reg.is_some() || !function_uses_environment(callee))
                    && caller
                        .blocks
                        .get(normal.0)
                        .is_some_and(|nb| nb.params.len() <= 1)
            };
            if !eligible {
                continue;
            }
            let Some(callee_snapshot) = program.functions.get(callee_id.0).map(clone_function)
            else {
                continue;
            };
            let Some(caller_mut) = program.functions.get_mut(caller_idx) else {
                continue;
            };
            inline_callsite(
                caller_mut,
                bid,
                &callee_snapshot,
                env_reg,
                arguments,
                normal,
                unwind,
                cleanup,
            );
            known_closures = caller_closure_regs(caller_mut);
            dirty.insert(caller_id);
        }
    }
}

pub(crate) fn clone_function(func: &Function) -> Function {
    Function {
        name: func.name.clone(),
        symbol: func.symbol.clone(),
        source_loc: func.source_loc,
        arity: func.arity,
        param_abi: func.param_abi.clone(),
        wide_int_params: func.wide_int_params.clone(),
        ret_abi: func.ret_abi,
        registers: func.registers,
        reg_types: func.reg_types.clone(),
        reg_domains: func.reg_domains.clone(),
        stack_slots: func.stack_slots.clone(),
        inline_always: func.inline_always,
        nounwind: func.nounwind,
        sret_bytes: func.sret_bytes,
        pending_sret_bytes: func.pending_sret_bytes,
        mem_policy: func.mem_policy,
        draft_root_shapes: func.draft_root_shapes.clone(),
        blocks: func
            .blocks
            .iter()
            .map(|b| Block {
                params: b.params.clone(),
                instructions: b
                    .instructions
                    .iter()
                    .map(|(r, i)| (*r, clone_instruction(i)))
                    .collect(),
                terminator: b.terminator.as_ref().map(clone_terminator),
                source_loc: b.source_loc,
            })
            .collect(),
    }
}

pub(crate) fn clone_instruction(inst: &Instruction) -> Instruction {
    match inst {
        Instruction::Handle(v) => Instruction::Handle(*v),
        Instruction::ConstSmallInt(v) => Instruction::ConstSmallInt(*v),
        Instruction::ConstU32(v) => Instruction::ConstU32(*v),
        Instruction::ConstI32(v) => Instruction::ConstI32(*v),
        Instruction::ConstU64(v) => Instruction::ConstU64(*v),
        Instruction::ConstI64(v) => Instruction::ConstI64(*v),
        Instruction::RawU64(v) => Instruction::RawU64(*v),
        Instruction::UnboxU32(r) => Instruction::UnboxU32(*r),
        Instruction::UnboxI32(r) => Instruction::UnboxI32(*r),
        Instruction::U32ToSmallInt(r) => Instruction::U32ToSmallInt(*r),
        Instruction::I32ToSmallInt(r) => Instruction::I32ToSmallInt(*r),
        Instruction::U32BinOp { op, left, right } => Instruction::U32BinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::I32BinOp { op, left, right } => Instruction::I32BinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::I32Neg(r) => Instruction::I32Neg(*r),
        Instruction::U32WrapOp { op, left, right } => Instruction::U32WrapOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::U32BitUnary { op, value } => Instruction::U32BitUnary {
            op: *op,
            value: *value,
        },
        Instruction::BoxU64(r) => Instruction::BoxU64(*r),
        Instruction::UnboxU64(r) => Instruction::UnboxU64(*r),
        Instruction::BoxI64(r) => Instruction::BoxI64(*r),
        Instruction::UnboxI64(r) => Instruction::UnboxI64(*r),
        Instruction::U64ToSmallInt(r) => Instruction::U64ToSmallInt(*r),
        Instruction::I64ToSmallInt(r) => Instruction::I64ToSmallInt(*r),
        Instruction::U64BinOp { op, left, right } => Instruction::U64BinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::I64BinOp { op, left, right } => Instruction::I64BinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::I64Neg(r) => Instruction::I64Neg(*r),
        Instruction::U64WrapOp { op, left, right } => Instruction::U64WrapOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::U64BitUnary { op, value } => Instruction::U64BitUnary {
            op: *op,
            value: *value,
        },
        Instruction::Environment => Instruction::Environment,
        Instruction::FunctionAddress(f) => Instruction::FunctionAddress(*f),
        Instruction::Integer(b) => Instruction::Integer(b.clone()),
        Instruction::Float(v) => Instruction::Float(*v),
        Instruction::FloatConst(v) => Instruction::FloatConst(*v),
        Instruction::BoxF64(r) => Instruction::BoxF64(*r),
        Instruction::UnboxF64(r) => Instruction::UnboxF64(*r),
        Instruction::BitcastF64ToU64(r) => Instruction::BitcastF64ToU64(*r),
        Instruction::BitcastU64ToF64(r) => Instruction::BitcastU64ToF64(*r),
        Instruction::FloatBinOp { op, left, right } => Instruction::FloatBinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::FloatCmp { op, left, right } => Instruction::FloatCmp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::FloatUnaryOp { op, value } => Instruction::FloatUnaryOp {
            op: *op,
            value: *value,
        },
        Instruction::IntToF64(r) => Instruction::IntToF64(*r),
        Instruction::F32Const(v) => Instruction::F32Const(*v),
        Instruction::BoxF32(r) => Instruction::BoxF32(*r),
        Instruction::UnboxF32(r) => Instruction::UnboxF32(*r),
        Instruction::F32BinOp { op, left, right } => Instruction::F32BinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::F32Cmp { op, left, right } => Instruction::F32Cmp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::F32UnaryOp { op, value } => Instruction::F32UnaryOp {
            op: *op,
            value: *value,
        },
        Instruction::IntToF32(r) => Instruction::IntToF32(*r),
        Instruction::F32ToF64(r) => Instruction::F32ToF64(*r),
        Instruction::F64ToF32(r) => Instruction::F64ToF32(*r),
        Instruction::BitcastF32ToU32(r) => Instruction::BitcastF32ToU32(*r),
        Instruction::BitcastU32ToF32(r) => Instruction::BitcastU32ToF32(*r),
        Instruction::Text(b) => Instruction::Text(b.clone()),
        Instruction::Bytes(b) => Instruction::Bytes(b.clone()),
        Instruction::StaticText(id) => Instruction::StaticText(*id),
        Instruction::StaticBytes(id) => Instruction::StaticBytes(*id),
        Instruction::StaticSlotAddr(id) => Instruction::StaticSlotAddr(*id),
        Instruction::IntBinOp { op, left, right } => Instruction::IntBinOp {
            op: *op,
            left: *left,
            right: *right,
        },
        Instruction::IntUnaryOp { op, value } => Instruction::IntUnaryOp {
            op: *op,
            value: *value,
        },
        Instruction::RefineSmallInt(r) => Instruction::RefineSmallInt(*r),
        Instruction::I64ToU64(r) => Instruction::I64ToU64(*r),
        Instruction::U64ToI64(r) => Instruction::U64ToI64(*r),
        Instruction::BoolNot(r) => Instruction::BoolNot(*r),
        Instruction::EqConst { value, constant } => Instruction::EqConst {
            value: *value,
            constant: *constant,
        },
        Instruction::StackLoad(s) => Instruction::StackLoad(*s),
        Instruction::StackStore { slot, value } => Instruction::StackStore {
            slot: *slot,
            value: *value,
        },
        Instruction::StackArrayInit { count, elem } => Instruction::StackArrayInit {
            count: *count,
            elem: *elem,
        },
        Instruction::StackCompositeInit {
            kind,
            len,
            aux,
            ptr_mask,
        } => Instruction::StackCompositeInit {
            kind: *kind,
            len: *len,
            aux: *aux,
            ptr_mask: *ptr_mask,
        },
        Instruction::StackSretBuf(bytes) => Instruction::StackSretBuf(*bytes),
        Instruction::RuntimeCall { op, arguments } => Instruction::RuntimeCall {
            op: *op,
            arguments: arguments.clone(),
        },
    }
}

pub(crate) fn clone_terminator(term: &Terminator) -> Terminator {
    match term {
        Terminator::Unreachable => Terminator::Unreachable,
        Terminator::Jump(b, args) => Terminator::Jump(*b, args.clone()),
        Terminator::Branch { condition, yes, no } => Terminator::Branch {
            condition: *condition,
            yes: *yes,
            no: *no,
        },
        Terminator::Invoke {
            target,
            arguments,
            normal,
            unwind,
            cleanup,
            keep_result,
        } => Terminator::Invoke {
            target: target.clone(),
            arguments: arguments.clone(),
            normal: *normal,
            unwind: *unwind,
            cleanup: *cleanup,
            keep_result: *keep_result,
        },
        Terminator::Return(r) => Terminator::Return(*r),
    }
}

/// Inlines `callee` directly into `caller` at `call_block`, returning the block map
/// (`callee BlockId -> caller BlockId`, with `BlockId(1)` mapped to `unwind`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn inline_callsite(
    caller: &mut Function,
    call_block: BlockId,
    callee: &Function,
    env_reg: Option<Register>,
    arguments: Vec<Register>,
    normal: BlockId,
    unwind: BlockId,
    caller_cleanup: bool,
) -> HashMap<BlockId, BlockId> {
    let slot_offset = caller.stack_slots.len();
    caller.stack_slots.extend_from_slice(&callee.stack_slots);

    // 1. Allocate fresh registers for every callee register (except Environment instructions,
    //    which are mapped directly to `env_reg`).
    let mut env_dsts = BTreeSet::new();
    if env_reg.is_some() {
        for block in &callee.blocks {
            for &(dst, ref inst) in &block.instructions {
                if matches!(inst, Instruction::Environment) {
                    env_dsts.insert(dst);
                }
            }
        }
    }

    let mut reg_map: Vec<Register> = Vec::with_capacity(callee.registers);
    for idx in 0..callee.registers {
        let old = Register(idx);
        if env_dsts.contains(&old)
            && let Some(env_r) = env_reg
        {
            reg_map.push(env_r);
        } else {
            let new_reg = Register(caller.registers);
            caller.registers += 1;
            let ty = callee.reg_types.get(idx).copied().unwrap_or_default();
            caller.reg_types.push(ty);
            reg_map.push(new_reg);
        }
    }
    let map_reg = |r: Register| -> Register { reg_map.get(r.0).copied().unwrap_or(r) };
    for &(tok, shape) in &callee.draft_root_shapes {
        caller.draft_root_shapes.push((map_reg(tok), shape));
    }

    // 2. Allocate fresh blocks for every reachable callee block except `BlockId(1)` (mapped to `unwind`).
    let reachable: BTreeSet<BlockId> = callee.rpo().into_iter().collect();
    let mut block_map: HashMap<BlockId, BlockId> = HashMap::new();
    block_map.insert(BlockId(1), unwind);
    for &old_bid in &reachable {
        if old_bid == BlockId(1) {
            continue;
        }
        let new_bid = BlockId(caller.blocks.len());
        caller.blocks.push(Block::default());
        block_map.insert(old_bid, new_bid);
    }

    let normal_takes_result = caller
        .blocks
        .get(normal.0)
        .is_some_and(|b| !b.params.is_empty());

    // 3. Populate cloned blocks with remapped registers, blocks, and stack slots.
    for &old_bid in &reachable {
        if old_bid == BlockId(1) {
            continue;
        }
        let Some(&new_bid) = block_map.get(&old_bid) else {
            continue;
        };
        let Some(old_block) = callee.blocks.get(old_bid.0) else {
            continue;
        };
        let params = old_block.params.iter().map(|&r| map_reg(r)).collect();
        let mut instructions = Vec::with_capacity(old_block.instructions.len());
        for (dst, inst) in &old_block.instructions {
            if env_dsts.contains(dst) {
                continue;
            }
            let mut cloned = clone_instruction(inst);
            cloned.remap_reads(|r| *r = map_reg(*r));
            match &mut cloned {
                Instruction::StackLoad(s) => *s += slot_offset,
                Instruction::StackStore { slot, .. } => *slot += slot_offset,
                _ => {}
            }
            instructions.push((map_reg(*dst), cloned));
        }
        let terminator = old_block.terminator.as_ref().map(|term| {
            let mut cloned = clone_terminator(term);
            cloned.remap_reads(|r| *r = map_reg(*r));
            match cloned {
                Terminator::Return(ret_val) => {
                    if normal_takes_result {
                        Terminator::Jump(normal, vec![ret_val])
                    } else {
                        Terminator::Jump(normal, Vec::new())
                    }
                }
                Terminator::Jump(t, args) => {
                    let mapped_t = block_map.get(&t).copied().unwrap_or(unwind);
                    Terminator::Jump(mapped_t, args)
                }
                Terminator::Branch { condition, yes, no } => Terminator::Branch {
                    condition,
                    yes: block_map.get(&yes).copied().unwrap_or(unwind),
                    no: block_map.get(&no).copied().unwrap_or(unwind),
                },
                Terminator::Invoke {
                    target,
                    arguments: inv_args,
                    normal: inv_norm,
                    unwind: inv_unw,
                    cleanup,
                    keep_result,
                } => Terminator::Invoke {
                    target,
                    arguments: inv_args,
                    normal: block_map.get(&inv_norm).copied().unwrap_or(unwind),
                    unwind: block_map.get(&inv_unw).copied().unwrap_or(unwind),
                    cleanup: cleanup || caller_cleanup,
                    keep_result,
                },
                Terminator::Unreachable => Terminator::Unreachable,
            }
        });
        if let Some(dst_block) = caller.blocks.get_mut(new_bid.0) {
            dst_block.params = params;
            dst_block.instructions = instructions;
            dst_block.terminator = terminator;
        }
    }

    // 4. Replace callsite terminator with a direct jump into the cloned callee entry.
    let entry_bid = block_map.get(&BlockId(0)).copied().unwrap_or(normal);
    if let Some(cb) = caller.blocks.get_mut(call_block.0) {
        cb.terminator = Some(Terminator::Jump(entry_bid, arguments));
    }

    block_map
}
