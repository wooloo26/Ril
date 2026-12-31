//! MIR memory-domain inference (`MemDomain`) and active-arena `BoxF64` -> `ArenaBoxF64` rewriting.

use std::collections::{BTreeMap, HashMap};

use lang_abi::ops::RuntimeOp;

use crate::{
    Block, BlockId, Function, Instruction, MemDomain, MemPolicy, MirTy, Program, Register, Target,
    Terminator,
};

/// Returns `true` if `op` allocates a new object inside the currently active `Sys::Arena`.
pub(crate) const fn is_arena_alloc_op(op: RuntimeOp) -> bool {
    matches!(
        op,
        RuntimeOp::ArenaRecordNew
            | RuntimeOp::ArenaTupleNew
            | RuntimeOp::ArenaTagNew
            | RuntimeOp::ArenaArrayNew
            | RuntimeOp::ArenaArrayWithCapacity
            | RuntimeOp::ArenaF64ArrayNew
            | RuntimeOp::ArenaF64ArrayWithCapacity
            | RuntimeOp::ArenaRaw64ArrayNew
            | RuntimeOp::ArenaRaw64ArrayWithCapacity
            | RuntimeOp::ArenaBoxF64
    )
}

/// Returns the arena nesting delta (+1 on enter, -1 on exit, 0 otherwise) of a runtime op.
pub(crate) const fn arena_scope_delta(op: RuntimeOp) -> i32 {
    match op {
        RuntimeOp::ArenaFixedEnter | RuntimeOp::ArenaScopeEnter | RuntimeOp::ArenaScopedEnter => 1,
        RuntimeOp::ArenaScopeExit => -1,
        _ => 0,
    }
}

/// Computes block-entry arena nesting depth (and active unwind target for each block) across RPO.
pub(crate) fn compute_arena_depths(
    func: &Function,
) -> (HashMap<BlockId, usize>, HashMap<BlockId, BlockId>) {
    let initial_depth = usize::from(func.mem_policy == MemPolicy::StrictArena);
    let mut entry_depth: HashMap<BlockId, usize> = HashMap::new();
    let mut entry_unwind: HashMap<BlockId, BlockId> = HashMap::new();
    let root_unwind = if func.blocks.len() > 1 {
        BlockId(1)
    } else {
        BlockId(0)
    };
    entry_depth.insert(BlockId(0), initial_depth);
    entry_unwind.insert(BlockId(0), root_unwind);

    let order = func.rpo();
    for _ in 0..=order.len().min(8) {
        let mut changed = false;
        for &bid in &order {
            let Some(&depth_in) = entry_depth.get(&bid) else {
                continue;
            };
            let unwind_in = entry_unwind.get(&bid).copied().unwrap_or(root_unwind);
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            let mut cur_depth = depth_in;
            for (_, inst) in &block.instructions {
                if let Instruction::RuntimeCall { op, .. } = inst {
                    let delta = arena_scope_delta(*op);
                    if delta > 0 {
                        cur_depth = cur_depth.saturating_add(delta as usize);
                    } else if delta < 0 {
                        cur_depth = cur_depth.saturating_sub((-delta) as usize);
                    }
                }
            }
            let Some(term) = &block.terminator else {
                continue;
            };
            match term {
                Terminator::Jump(succ, _) => {
                    if propagate_depth(&mut entry_depth, *succ, cur_depth) {
                        changed = true;
                    }
                    entry_unwind.entry(*succ).or_insert(unwind_in);
                }
                Terminator::Branch { yes, no, .. } => {
                    if propagate_depth(&mut entry_depth, *yes, cur_depth) {
                        changed = true;
                    }
                    if propagate_depth(&mut entry_depth, *no, cur_depth) {
                        changed = true;
                    }
                    entry_unwind.entry(*yes).or_insert(unwind_in);
                    entry_unwind.entry(*no).or_insert(unwind_in);
                }
                Terminator::Invoke {
                    target,
                    normal,
                    unwind,
                    ..
                } => {
                    let mut normal_depth = cur_depth;
                    let mut normal_unwind = unwind_in;
                    if let Target::Runtime(op) = target {
                        let delta = arena_scope_delta(*op);
                        if delta > 0 {
                            normal_depth = normal_depth.saturating_add(delta as usize);
                            normal_unwind = *unwind;
                        } else if delta < 0 {
                            normal_depth = normal_depth.saturating_sub((-delta) as usize);
                        }
                    }
                    if propagate_depth(&mut entry_depth, *normal, normal_depth) {
                        changed = true;
                    }
                    entry_unwind.entry(*normal).or_insert(normal_unwind);
                    if propagate_depth(&mut entry_depth, *unwind, cur_depth) {
                        changed = true;
                    }
                    entry_unwind.entry(*unwind).or_insert(unwind_in);
                }
                Terminator::Return(_) | Terminator::Unreachable => {}
            }
        }
        if !changed {
            break;
        }
    }
    (entry_depth, entry_unwind)
}

fn propagate_depth(map: &mut HashMap<BlockId, usize>, succ: BlockId, depth: usize) -> bool {
    match map.get_mut(&succ) {
        Some(existing) => {
            if depth > *existing {
                *existing = depth;
                true
            } else {
                false
            }
        }
        None => {
            map.insert(succ, depth);
            true
        }
    }
}

/// Rewrites surviving `Instruction::BoxF64(raw)` instructions inside `StrictArena` functions
/// or inside active `Sys::Arena` scopes of `StrictFlat` functions into `Terminator::Invoke` of
/// `RuntimeOp::ArenaBoxF64`, preventing prologue stack-slot aliasing across arena loops and
/// dangling stack pointers across arena evacuation.
pub(crate) fn rewrite_arena_box_f64(program: &mut Program) {
    if program.target.is_js() || program.target.is_py() {
        return;
    }
    for func in &mut program.functions {
        if !func.mem_policy.is_strict() {
            continue;
        }
        loop {
            let (entry_depth, entry_unwind) = compute_arena_depths(func);
            let mut split_target: Option<(BlockId, usize, Register, Register, BlockId)> = None;
            for bid in func.rpo() {
                let mut cur_depth = entry_depth.get(&bid).copied().unwrap_or(0);
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                let block_unwind = match &block.terminator {
                    Some(Terminator::Invoke { unwind, .. }) => *unwind,
                    _ => entry_unwind
                        .get(&bid)
                        .copied()
                        .unwrap_or(if func.blocks.len() > 1 {
                            BlockId(1)
                        } else {
                            BlockId(0)
                        }),
                };
                for (inst_idx, (dst, inst)) in block.instructions.iter().enumerate() {
                    if let Instruction::RuntimeCall { op, .. } = inst {
                        let delta = arena_scope_delta(*op);
                        if delta > 0 {
                            cur_depth = cur_depth.saturating_add(delta as usize);
                        } else if delta < 0 {
                            cur_depth = cur_depth.saturating_sub((-delta) as usize);
                        }
                    } else if cur_depth > 0
                        && let Instruction::BoxF64(raw) = inst
                    {
                        split_target = Some((bid, inst_idx, *dst, *raw, block_unwind));
                        break;
                    }
                }
                if split_target.is_some() {
                    break;
                }
            }
            let Some((bid, inst_idx, dst, raw, unwind)) = split_target else {
                break;
            };
            let cont_id = BlockId(func.blocks.len());
            let Some(block) = func.blocks.get_mut(bid.0) else {
                break;
            };
            let tail_insts = block.instructions.split_off(inst_idx + 1);
            let _ = block.instructions.pop(); // remove `BoxF64(raw)`
            let old_term = block.terminator.replace(Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::ArenaBoxF64),
                arguments: vec![raw],
                normal: cont_id,
                unwind,
                cleanup: false,
                keep_result: true,
            });
            let loc = block.source_loc;
            func.blocks.push(Block {
                params: vec![dst],
                instructions: tail_insts,
                terminator: old_term,
                source_loc: loc,
            });
        }
    }
}

/// Infers `Function::reg_domains` for every function in `program`.
pub(crate) fn infer_domains(program: &mut Program) {
    for func in &mut program.functions {
        infer_function_domains(func);
    }
}

fn infer_function_domains(func: &mut Function) {
    let mut domains = vec![MemDomain::Any; func.registers];
    let order = func.rpo();

    // Entry parameters: non-GC scalars are `Scalar`, hidden `sret` parameter is `Stack`.
    if let Some(entry) = func.blocks.first() {
        let sret_idx = (func.sret_bytes > 0).then(|| entry.params.len().saturating_sub(1));
        for (idx, &param) in entry.params.iter().enumerate() {
            let dom = if sret_idx == Some(idx) {
                MemDomain::Stack
            } else if func
                .reg_types
                .get(param.0)
                .is_some_and(|ty| !ty.is_gc_managed())
            {
                MemDomain::Scalar
            } else {
                MemDomain::Any
            };
            if let Some(slot) = domains.get_mut(param.0) {
                *slot = dom;
            }
        }
    }

    // Track incoming `Jump` edges per block to compute block-parameter domain joins.
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();
    for &bid in &order {
        if let Some(Terminator::Jump(target, args)) =
            func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref())
        {
            incoming.entry(*target).or_default().push(args.clone());
        }
    }

    // Seed instructions & invoke results.
    for &bid in &order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            let dom = classify_inst_domain(func, dst, inst);
            if let Some(slot) = domains.get_mut(dst.0) {
                *slot = dom;
            }
        }
        if let Some(Terminator::Invoke {
            target,
            normal,
            keep_result: true,
            ..
        }) = &block.terminator
            && let Some(res) = func
                .blocks
                .get(normal.0)
                .and_then(|b| b.params.first().copied())
        {
            let dom = classify_invoke_domain(func, res, target);
            if let Some(slot) = domains.get_mut(res.0) {
                *slot = dom;
            }
        }
    }

    // Iterate block-parameter joins to fixpoint.
    for _ in 0..8 {
        let mut changed = false;
        for (&bid, edges) in &incoming {
            let Some(params) = func.blocks.get(bid.0).map(|b| b.params.clone()) else {
                continue;
            };
            for (idx, param) in params.into_iter().enumerate() {
                if func
                    .reg_types
                    .get(param.0)
                    .is_some_and(|ty| !ty.is_gc_managed())
                {
                    if domains.get(param.0).copied() != Some(MemDomain::Scalar) {
                        if let Some(slot) = domains.get_mut(param.0) {
                            *slot = MemDomain::Scalar;
                        }
                        changed = true;
                    }
                    continue;
                }
                let mut acc: Option<MemDomain> = None;
                for args in edges {
                    if let Some(&arg) = args.get(idx)
                        && arg != param
                    {
                        let d = domains.get(arg.0).copied().unwrap_or(MemDomain::Any);
                        acc = Some(match acc {
                            None => d,
                            Some(prev) => prev.join(d),
                        });
                    }
                }
                if let Some(joined) = acc
                    && domains.get(param.0).copied() != Some(joined)
                {
                    if let Some(slot) = domains.get_mut(param.0) {
                        *slot = joined;
                    }
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    func.reg_domains = domains;
}

fn classify_inst_domain(func: &Function, dst: Register, inst: &Instruction) -> MemDomain {
    match inst {
        Instruction::StackArrayInit { .. }
        | Instruction::StackCompositeInit { .. }
        | Instruction::StackSretBuf(_) => MemDomain::Stack,
        Instruction::BoxF64(_) => {
            if func.mem_policy.is_strict() {
                MemDomain::Stack
            } else {
                MemDomain::GcHeap
            }
        }
        Instruction::Float(_)
        | Instruction::Integer(_)
        | Instruction::Text(_)
        | Instruction::Bytes(_)
        | Instruction::BoxU64(_)
        | Instruction::BoxI64(_) => MemDomain::GcHeap,
        Instruction::StaticText(_) | Instruction::StaticBytes(_) => MemDomain::Static,
        Instruction::StaticSlotAddr(_) => MemDomain::ManualBuf,
        Instruction::Handle(_)
        | Instruction::ConstSmallInt(_)
        | Instruction::ConstU32(_)
        | Instruction::ConstI32(_)
        | Instruction::ConstU64(_)
        | Instruction::ConstI64(_)
        | Instruction::RawU64(_)
        | Instruction::UnboxU32(_)
        | Instruction::UnboxI32(_)
        | Instruction::U32ToSmallInt(_)
        | Instruction::I32ToSmallInt(_)
        | Instruction::U32BinOp { .. }
        | Instruction::I32BinOp { .. }
        | Instruction::I32Neg(_)
        | Instruction::U32WrapOp { .. }
        | Instruction::U32BitUnary { .. }
        | Instruction::UnboxU64(_)
        | Instruction::UnboxI64(_)
        | Instruction::U64ToSmallInt(_)
        | Instruction::I64ToSmallInt(_)
        | Instruction::U64BinOp { .. }
        | Instruction::I64BinOp { .. }
        | Instruction::I64Neg(_)
        | Instruction::U64WrapOp { .. }
        | Instruction::U64BitUnary { .. }
        | Instruction::FunctionAddress(_)
        | Instruction::FloatConst(_)
        | Instruction::UnboxF64(_)
        | Instruction::BitcastF64ToU64(_)
        | Instruction::BitcastU64ToF64(_)
        | Instruction::FloatBinOp { .. }
        | Instruction::FloatCmp { .. }
        | Instruction::FloatUnaryOp { .. }
        | Instruction::IntToF64(_)
        | Instruction::F32Const(_)
        | Instruction::BoxF32(_)
        | Instruction::UnboxF32(_)
        | Instruction::F32BinOp { .. }
        | Instruction::F32Cmp { .. }
        | Instruction::F32UnaryOp { .. }
        | Instruction::IntToF32(_)
        | Instruction::F32ToF64(_)
        | Instruction::F64ToF32(_)
        | Instruction::BitcastF32ToU32(_)
        | Instruction::BitcastU32ToF32(_)
        | Instruction::RefineSmallInt(_)
        | Instruction::I64ToU64(_)
        | Instruction::U64ToI64(_)
        | Instruction::BoolNot(_)
        | Instruction::EqConst { .. } => MemDomain::Scalar,
        Instruction::IntBinOp { .. } | Instruction::IntUnaryOp { .. } => {
            if func.reg_types.get(dst.0) == Some(&MirTy::SmallInt)
                || func.reg_types.get(dst.0) == Some(&MirTy::Bool)
            {
                MemDomain::Scalar
            } else {
                MemDomain::Any
            }
        }
        Instruction::RuntimeCall { op, .. } => classify_runtime_op_domain(func, dst, *op),
        Instruction::StackLoad(slot) => {
            if func
                .stack_slots
                .get(*slot)
                .is_some_and(|ty| !ty.is_gc_managed())
            {
                MemDomain::Scalar
            } else {
                MemDomain::Any
            }
        }
        Instruction::StackStore { .. } => MemDomain::Scalar,
        Instruction::Environment => MemDomain::Any,
    }
}

fn classify_invoke_domain(func: &Function, res: Register, target: &Target) -> MemDomain {
    if func
        .reg_types
        .get(res.0)
        .is_some_and(|ty| !ty.is_gc_managed())
    {
        return MemDomain::Scalar;
    }
    match target {
        Target::Runtime(op) => classify_runtime_op_domain(func, res, *op),
        Target::Draft(_) => MemDomain::GcHeap,
        Target::Function(_)
        | Target::FunctionWithEnv { .. }
        | Target::Foreign(_)
        | Target::Indirect { .. } => MemDomain::Any,
    }
}

fn classify_runtime_op_domain(func: &Function, dst: Register, op: RuntimeOp) -> MemDomain {
    if is_arena_alloc_op(op)
        || matches!(
            op,
            RuntimeOp::ArenaCurrent
                | RuntimeOp::ArenaFixedEnter
                | RuntimeOp::ArenaScopeEnter
                | RuntimeOp::ArenaScopedEnter
        )
    {
        return MemDomain::Arena;
    }
    if matches!(
        op,
        RuntimeOp::SysBufAlloc
            | RuntimeOp::SysBufAllocF64
            | RuntimeOp::SysBufSplitView
            | RuntimeOp::SysArenaNew
            | RuntimeOp::AtomicAlloc8
            | RuntimeOp::AtomicAlloc32
            | RuntimeOp::AtomicAlloc64
            | RuntimeOp::AtomicInitStack8
            | RuntimeOp::AtomicInitStack32
            | RuntimeOp::AtomicInitStack64
            | RuntimeOp::StaticCriticalAddr
            | RuntimeOp::MutexNew
            | RuntimeOp::ChanNew
    ) {
        return MemDomain::ManualBuf;
    }
    if matches!(
        op,
        RuntimeOp::SretCopy
            | RuntimeOp::ArraySplitView
            | RuntimeOp::SliceViewFromBytes
            | RuntimeOp::SliceViewFromSysBuf
    ) {
        return MemDomain::Stack;
    }
    if matches!(
        op,
        RuntimeOp::PromoteToGc
            | RuntimeOp::Record0
            | RuntimeOp::Record1
            | RuntimeOp::Record2
            | RuntimeOp::Record3
            | RuntimeOp::Record4
            | RuntimeOp::RecordNew
            | RuntimeOp::Tuple1
            | RuntimeOp::Tuple2
            | RuntimeOp::Tuple3
            | RuntimeOp::Tuple4
            | RuntimeOp::TupleNew
            | RuntimeOp::Tag1
            | RuntimeOp::Tag2
            | RuntimeOp::Tag3
            | RuntimeOp::Tag4
            | RuntimeOp::TagNNew
            | RuntimeOp::ArrayNew
            | RuntimeOp::ArrayWithCapacity
            | RuntimeOp::F64ArrayNew
            | RuntimeOp::F64ArrayWithCapacity
            | RuntimeOp::Raw64ArrayNew
            | RuntimeOp::Raw64ArrayWithCapacity
            | RuntimeOp::MapNew
            | RuntimeOp::MapWithCapacity
            | RuntimeOp::Closure
            | RuntimeOp::Clone
    ) {
        return MemDomain::GcHeap;
    }
    if func
        .reg_types
        .get(dst.0)
        .is_some_and(|ty| !ty.is_gc_managed())
    {
        return MemDomain::Scalar;
    }
    MemDomain::Any
}
