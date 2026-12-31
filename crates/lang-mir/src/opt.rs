use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{
    BlockId, FloatBinOp, FloatCmpOp, FloatUnaryOp, Function, FunctionId, Instruction, IntBinOp,
    IntUnaryOp, MirTy, Program, Register, ScalarAbi, Terminator,
};

use lang_abi::{
    ops::{AbiTy, MemEffect, RuntimeOp},
    value::{SMALL_INT_MAX as SMALL_MAX, SMALL_INT_MIN as SMALL_MIN, TAG_FALSE, TAG_TRUE},
};

fn make_box_inst(abi: ScalarAbi, raw: Register) -> (MirTy, Instruction) {
    match abi {
        ScalarAbi::RawF64 => (MirTy::F64, Instruction::BoxF64(raw)),
        ScalarAbi::IntU32 => (MirTy::SmallInt, Instruction::U32ToSmallInt(raw)),
        ScalarAbi::IntI32 => (MirTy::SmallInt, Instruction::I32ToSmallInt(raw)),
        ScalarAbi::IntU64 => (MirTy::Int, Instruction::BoxU64(raw)),
        ScalarAbi::IntI64 => (MirTy::Int, Instruction::BoxI64(raw)),
        ScalarAbi::Value => unreachable!("make_box_inst called on ScalarAbi::Value"),
    }
}

fn make_unbox_inst(abi: ScalarAbi, boxed: Register) -> (MirTy, Instruction) {
    match abi {
        ScalarAbi::RawF64 => (MirTy::RawF64, Instruction::UnboxF64(boxed)),
        ScalarAbi::IntU32 => (MirTy::IntU32, Instruction::UnboxU32(boxed)),
        ScalarAbi::IntI32 => (MirTy::IntI32, Instruction::UnboxI32(boxed)),
        ScalarAbi::IntU64 => (MirTy::IntU64, Instruction::UnboxU64(boxed)),
        ScalarAbi::IntI64 => (MirTy::IntI64, Instruction::UnboxI64(boxed)),
        ScalarAbi::Value => unreachable!("make_unbox_inst called on ScalarAbi::Value"),
    }
}

fn make_zero_raw_inst(abi: ScalarAbi) -> Instruction {
    match abi {
        ScalarAbi::RawF64 => Instruction::FloatConst(0),
        ScalarAbi::IntU32 => Instruction::ConstU32(0),
        ScalarAbi::IntI32 => Instruction::ConstI32(0),
        ScalarAbi::IntU64 => Instruction::ConstU64(0),
        ScalarAbi::IntI64 => Instruction::ConstI64(0),
        ScalarAbi::Value => unreachable!("make_zero_raw_inst called on ScalarAbi::Value"),
    }
}

fn inst_is_box_of(inst: &Instruction, abi: ScalarAbi) -> Option<Register> {
    match (abi, inst) {
        (ScalarAbi::RawF64, Instruction::BoxF64(r)) => Some(*r),
        (ScalarAbi::IntU32, Instruction::U32ToSmallInt(r)) => Some(*r),
        (ScalarAbi::IntI32, Instruction::I32ToSmallInt(r)) => Some(*r),
        (ScalarAbi::IntU64, Instruction::BoxU64(r) | Instruction::U64ToSmallInt(r)) => Some(*r),
        (ScalarAbi::IntI64, Instruction::BoxI64(r) | Instruction::I64ToSmallInt(r)) => Some(*r),
        _ => None,
    }
}

fn inst_is_unbox_of(inst: &Instruction, abi: ScalarAbi) -> Option<Register> {
    match (abi, inst) {
        (ScalarAbi::RawF64, Instruction::UnboxF64(r)) => Some(*r),
        (ScalarAbi::IntU32, Instruction::UnboxU32(r)) => Some(*r),
        (ScalarAbi::IntI32, Instruction::UnboxI32(r)) => Some(*r),
        (ScalarAbi::IntU64, Instruction::UnboxU64(r)) => Some(*r),
        (ScalarAbi::IntI64, Instruction::UnboxI64(r)) => Some(*r),
        _ => None,
    }
}

/// Runs intra-procedural SSA optimizations on every function in `program`:
/// 1. Redundant block-parameter elimination (prunes immutable `let` locals threaded across CFGs)
/// 2. Constant folding & branch simplification (`ConstSmallInt`, `BoolNot`, constant `Branch`)
/// 3. Dead pure instruction elimination (including unused `Instruction::Evidence`)
pub(crate) fn optimize(program: &mut Program) {
    let abis: Vec<Vec<ScalarAbi>> = program
        .functions
        .iter()
        .map(|f| f.param_abi.clone())
        .collect();
    for function in &mut program.functions {
        optimize_function_with_abis(function, &abis);
    }
    propagate_interprocedural_return_small_int(program);
}

fn normal_reachable_blocks(func: &Function) -> Vec<BlockId> {
    if func.blocks.is_empty() {
        return Vec::new();
    }
    let mut visited = vec![false; func.blocks.len()];
    let mut stack = vec![BlockId(0)];
    let mut out = Vec::new();
    while let Some(bid) = stack.pop() {
        let Some(slot) = visited.get_mut(bid.0) else {
            continue;
        };
        if *slot {
            continue;
        }
        *slot = true;
        out.push(bid);
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        match &block.terminator {
            Some(Terminator::Jump(target, _)) => stack.push(*target),
            Some(Terminator::Branch { yes, no, .. }) => {
                stack.push(*yes);
                stack.push(*no);
            }
            Some(Terminator::Invoke { normal, .. }) => stack.push(*normal),
            Some(Terminator::Return(_) | Terminator::Unreachable) | None => {}
        }
    }
    out
}

fn function_returns_small_int(func: &Function) -> bool {
    let mut saw_ret = false;
    for bid in normal_reachable_blocks(func) {
        if let Some(block) = func.blocks.get(bid.0)
            && let Some(Terminator::Return(reg)) = &block.terminator
        {
            saw_ret = true;
            if func.reg_types.get(reg.0) != Some(&MirTy::SmallInt) {
                return false;
            }
        }
    }
    saw_ret
}

pub(crate) fn propagate_interprocedural_return_small_int(program: &mut Program) {
    let abis: Vec<Vec<ScalarAbi>> = program
        .functions
        .iter()
        .map(|f| f.param_abi.clone())
        .collect();
    for _ in 0..12 {
        let returns_small: Vec<bool> = program
            .functions
            .iter()
            .map(function_returns_small_int)
            .collect();
        let mut any_changed = false;
        for func in &mut program.functions {
            let mut refined = false;
            let mut to_mark = Vec::new();
            for block in &func.blocks {
                if let Some(Terminator::Invoke {
                    target:
                        crate::Target::Function(cid)
                        | crate::Target::FunctionWithEnv { function: cid, .. },
                    normal,
                    keep_result: true,
                    ..
                }) = &block.terminator
                    && returns_small.get(cid.0).copied().unwrap_or(false)
                    && let Some(&dst) = func.blocks.get(normal.0).and_then(|b| b.params.first())
                    && func.reg_types.get(dst.0) != Some(&MirTy::SmallInt)
                {
                    to_mark.push(dst);
                }
            }
            for dst in to_mark {
                if let Some(slot) = func.reg_types.get_mut(dst.0) {
                    *slot = MirTy::SmallInt;
                    refined = true;
                }
            }
            if refined {
                optimize_function_with_abis(func, &abis);
                any_changed = true;
            }
        }
        if !any_changed {
            break;
        }
    }
}

/// Runs intra-procedural SSA optimizations only on the specified dirty `FunctionId`s.
pub(crate) fn optimize_functions(program: &mut Program, ids: &BTreeSet<FunctionId>) {
    let abis: Vec<Vec<ScalarAbi>> = program
        .functions
        .iter()
        .map(|f| f.param_abi.clone())
        .collect();
    for &id in ids {
        if let Some(function) = program.functions.get_mut(id.0) {
            optimize_function_with_abis(function, &abis);
        }
    }
}

pub(crate) fn optimize_function(function: &mut Function) {
    optimize_function_with_abis(function, &[]);
}

fn optimize_function_with_abis(function: &mut Function, fn_param_abi: &[Vec<ScalarAbi>]) {
    for _ in 0..6 {
        let mut changed = false;
        changed |= eliminate_redundant_block_params(function);
        changed |= unbox_scalar_roundtrips(function);
        changed |= unbox_scalar_block_params(function, fn_param_abi, ScalarAbi::RawF64);
        changed |= unbox_scalar_block_params(function, fn_param_abi, ScalarAbi::IntU32);
        changed |= unbox_scalar_block_params(function, fn_param_abi, ScalarAbi::IntI32);
        changed |= unbox_scalar_block_params(function, fn_param_abi, ScalarAbi::IntU64);
        changed |= unbox_scalar_block_params(function, fn_param_abi, ScalarAbi::IntI64);
        changed |= fold_constants(function);
        changed |= eliminate_redundant_loads(function);
        changed |= hoist_loop_invariant_boxed_floats(function);
        changed |= propagate_mir_types(function);
        changed |= eliminate_dead_instructions(function);
        if !changed {
            break;
        }
    }
}

/// Computes `(all_compatible, strictly_typed)` registers in `function` for a given `ScalarAbi`:
/// - `all_compatible`: registers that can safely be unboxed to `abi` without heap allocation.
/// - `strictly_typed`: registers that genuinely originated from `BoxF64`/`Float`/`BoxU64`/`BoxI64`
///   (used to avoid unboxing plain `SmallInt`-only functions to `IntU64`/`IntI64`).
fn compute_boxed_scalar_regs(
    function: &Function,
    abi: ScalarAbi,
) -> (BTreeSet<Register>, BTreeSet<Register>) {
    let Some(raw_ty) = abi.mir_ty() else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let order = function.rpo();
    let mut boxed: BTreeSet<Register> = BTreeSet::new();
    let mut strict: BTreeSet<Register> = BTreeSet::new();
    let mut invoke_targets: BTreeSet<BlockId> = BTreeSet::new();
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            match (abi, inst) {
                (ScalarAbi::RawF64, Instruction::BoxF64(_) | Instruction::Float(_)) => {
                    boxed.insert(dst);
                    strict.insert(dst);
                }
                (ScalarAbi::IntU32, Instruction::U32ToSmallInt(_)) => {
                    boxed.insert(dst);
                    strict.insert(dst);
                }
                (ScalarAbi::IntU32, Instruction::ConstSmallInt(v))
                    if *v >= 0 && *v <= i64::from(u32::MAX) =>
                {
                    boxed.insert(dst);
                }
                (ScalarAbi::IntI32, Instruction::I32ToSmallInt(_)) => {
                    boxed.insert(dst);
                    strict.insert(dst);
                }
                (ScalarAbi::IntI32, Instruction::ConstSmallInt(v))
                    if *v >= i64::from(i32::MIN) && *v <= i64::from(i32::MAX) =>
                {
                    boxed.insert(dst);
                }
                (ScalarAbi::IntU64, Instruction::BoxU64(_)) => {
                    boxed.insert(dst);
                    strict.insert(dst);
                }
                (ScalarAbi::IntU64, Instruction::U64ToSmallInt(_)) => {
                    boxed.insert(dst);
                }
                (ScalarAbi::IntU64, Instruction::ConstSmallInt(v)) if *v >= 0 => {
                    boxed.insert(dst);
                }
                (ScalarAbi::IntI64, Instruction::BoxI64(_)) => {
                    boxed.insert(dst);
                    strict.insert(dst);
                }
                (
                    ScalarAbi::IntI64,
                    Instruction::I64ToSmallInt(_) | Instruction::ConstSmallInt(_),
                ) => {
                    boxed.insert(dst);
                }
                _ => {}
            }
        }
        match &block.terminator {
            Some(Terminator::Jump(target, args)) => {
                incoming.entry(*target).or_default().push(args.clone());
            }
            Some(Terminator::Invoke { normal, unwind, .. }) => {
                invoke_targets.insert(*normal);
                invoke_targets.insert(*unwind);
            }
            _ => {}
        }
    }
    let mut candidates: BTreeSet<Register> = BTreeSet::new();
    let mut param_loc: HashMap<Register, (BlockId, usize)> = HashMap::new();
    for &bid in &order {
        if bid == BlockId(0) || invoke_targets.contains(&bid) {
            continue;
        }
        if incoming.get(&bid).is_none_or(Vec::is_empty) {
            continue;
        }
        if let Some(block) = function.blocks.get(bid.0) {
            for (idx, &param) in block.params.iter().enumerate() {
                if function.reg_types.get(param.0) != Some(&raw_ty) {
                    param_loc.insert(param, (bid, idx));
                    candidates.insert(param);
                }
            }
        }
    }
    loop {
        let mut to_remove = Vec::new();
        for &param in &candidates {
            let Some(&(bid, idx)) = param_loc.get(&param) else {
                continue;
            };
            let ok = incoming.get(&bid).is_some_and(|edges| {
                edges.iter().all(|edge| {
                    edge.get(idx)
                        .is_some_and(|arg| boxed.contains(arg) || candidates.contains(arg))
                })
            });
            if !ok {
                to_remove.push(param);
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for p in to_remove {
            candidates.remove(&p);
        }
    }
    // Propagate `strict` through accepted candidate block params.
    loop {
        let mut grew = false;
        for &param in &candidates {
            if strict.contains(&param) {
                continue;
            }
            if let Some(&(bid, idx)) = param_loc.get(&param)
                && let Some(edges) = incoming.get(&bid)
                && edges
                    .iter()
                    .any(|edge| edge.get(idx).is_some_and(|a| strict.contains(a)))
            {
                strict.insert(param);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    boxed.extend(candidates);
    (boxed, strict)
}

/// Interprocedurally unboxes `RawF64`, `IntU64`, and `IntI64` parameters and return values on
/// direct-only MIR functions (`Function` / `FunctionWithEnv` targets whose address is never taken
/// and which are neither `program.entry` nor exported).
pub(crate) fn unbox_scalar_functions(program: &mut Program) {
    let fn_count = program.functions.len();
    if fn_count == 0 {
        return;
    }

    // Inlining leaves the original definitions in the program. A discarded
    // caller cannot constrain the ABI of a function that is still reachable.
    let reachable = crate::analysis::reachable_functions(program);
    let mut ineligible: BTreeSet<usize> = BTreeSet::new();
    if program.exports.is_empty() || !program.target.is_c() {
        ineligible.insert(program.entry.0);
    }
    if !program.target.is_c() {
        for exp in &program.exports {
            ineligible.insert(exp.function.0);
        }
    }
    for isr in &program.interrupts {
        ineligible.insert(isr.function.0);
    }
    for (idx, func) in program.functions.iter().enumerate() {
        if func.name.starts_with("__test_") {
            ineligible.insert(idx);
        }
        for block in &func.blocks {
            for (_, inst) in &block.instructions {
                if let Instruction::FunctionAddress(fid) = inst {
                    ineligible.insert(fid.0);
                }
            }
        }
    }

    // On `--target c`, exported library functions marshal native `double`, `uint64_t`, and
    // full-width `int64_t` directly in the generated C wrapper (`header.rs`), so seed
    // `param_abi` directly from `FfiSchema`.
    if program.target.is_c() {
        const SMI_MIN: i128 = -(1i128 << 62);
        const SMI_MAX: i128 = (1i128 << 62) - 1;
        let schema_seed_abi = |schema: &crate::FfiSchema| -> Option<ScalarAbi> {
            match schema {
                crate::FfiSchema::F64 { .. } => Some(ScalarAbi::RawF64),
                crate::FfiSchema::Int {
                    min: Some(lo),
                    max: Some(hi),
                    ..
                } if *lo >= 0 && *hi > SMI_MAX && *hi <= i128::from(u64::MAX) => {
                    Some(ScalarAbi::IntU64)
                }
                crate::FfiSchema::Int {
                    min: Some(lo),
                    max: Some(hi),
                    ..
                } if (*lo < SMI_MIN || *hi > SMI_MAX)
                    && *lo >= i128::from(i64::MIN)
                    && *hi <= i128::from(i64::MAX) =>
                {
                    Some(ScalarAbi::IntI64)
                }
                _ => None,
            }
        };
        let mut seeded_dirty: BTreeSet<FunctionId> = BTreeSet::new();
        let seed_params: Vec<(usize, usize, ScalarAbi)> = program
            .exports
            .iter()
            .filter(|e| !ineligible.contains(&e.function.0))
            .flat_map(|e| {
                let fid = e.function.0;
                e.params
                    .iter()
                    .enumerate()
                    .filter_map(move |(pi, p)| schema_seed_abi(&p.schema).map(|a| (fid, pi, a)))
            })
            .collect();
        for (fid, param_idx, abi) in seed_params {
            let Some(raw_ty) = abi.mir_ty() else {
                continue;
            };
            if let Some(func) = program.functions.get_mut(fid)
                && func
                    .param_abi
                    .get(param_idx)
                    .copied()
                    .unwrap_or(ScalarAbi::Value)
                    == ScalarAbi::Value
            {
                if let Some(slot) = func.param_abi.get_mut(param_idx) {
                    *slot = abi;
                }
                if let Some(param_reg) = func
                    .blocks
                    .first()
                    .and_then(|b| b.params.get(param_idx).copied())
                {
                    if let Some(slot) = func.reg_types.get_mut(param_reg.0) {
                        *slot = raw_ty;
                    }
                    let (boxed_ty, box_inst) = make_box_inst(abi, param_reg);
                    let p_boxed = Register(func.registers);
                    func.registers += 1;
                    func.reg_types.push(boxed_ty);
                    let mut repl = HashMap::new();
                    repl.insert(param_reg, p_boxed);
                    substitute_registers(func, &repl);
                    if let Some(entry) = func.blocks.first_mut() {
                        entry.instructions.insert(0, (p_boxed, box_inst));
                    }
                    seeded_dirty.insert(FunctionId(fid));
                }
            }
        }
        if !seeded_dirty.is_empty() {
            optimize_functions(program, &seeded_dirty);
        }
    }

    let abi_kinds: &[ScalarAbi] = if program.target.is_c() {
        &[
            ScalarAbi::RawF64,
            ScalarAbi::IntU32,
            ScalarAbi::IntI32,
            ScalarAbi::IntU64,
            ScalarAbi::IntI64,
        ]
    } else {
        &[ScalarAbi::RawF64, ScalarAbi::IntU64, ScalarAbi::IntI64]
    };

    for _round in 0..10 {
        let mut dirty: BTreeSet<FunctionId> = BTreeSet::new();

        for &abi in abi_kinds {
            let Some(raw_ty) = abi.mir_ty() else {
                continue;
            };

            // 1. Return-value unboxing for eligible direct-only functions.
            let mut unbox_returns: Vec<usize> = Vec::new();
            for (fid, func) in program.functions.iter().enumerate() {
                if ineligible.contains(&fid) || func.ret_abi != ScalarAbi::Value {
                    continue;
                }
                let (boxed, strict) = compute_boxed_scalar_regs(func, abi);
                let normal_blocks = normal_reachable_blocks(func);
                let mut has_return = false;
                let mut has_strict = false;
                let mut all_ok = true;
                for &bid in &normal_blocks {
                    if let Some(block) = func.blocks.get(bid.0)
                        && let Some(Terminator::Return(r)) = &block.terminator
                    {
                        has_return = true;
                        if !boxed.contains(r) {
                            all_ok = false;
                            break;
                        }
                        if strict.contains(r) {
                            has_strict = true;
                        }
                    }
                }
                if has_return && all_ok && has_strict {
                    unbox_returns.push(fid);
                }
            }

            for fid in unbox_returns {
                if let Some(func) = program.functions.get_mut(fid) {
                    func.ret_abi = abi;
                    let normal_set: BTreeSet<BlockId> =
                        normal_reachable_blocks(func).into_iter().collect();
                    let order = func.rpo();
                    for bid in order {
                        let ret_reg = func.blocks.get(bid.0).and_then(|b| match b.terminator {
                            Some(Terminator::Return(r)) => Some(r),
                            _ => None,
                        });
                        if let Some(r) = ret_reg
                            && func.reg_types.get(r.0) != Some(&raw_ty)
                        {
                            let raw = Register(func.registers);
                            func.registers += 1;
                            func.reg_types.push(raw_ty);
                            let inst = if normal_set.contains(&bid) {
                                make_unbox_inst(abi, r).1
                            } else {
                                make_zero_raw_inst(abi)
                            };
                            if let Some(block) = func.blocks.get_mut(bid.0) {
                                block.instructions.push((raw, inst));
                                block.terminator = Some(Terminator::Return(raw));
                            }
                        }
                    }
                    dirty.insert(FunctionId(fid));
                }
                for (caller_idx, caller) in program.functions.iter_mut().enumerate() {
                    let mut normal_blocks: Vec<BlockId> = Vec::new();
                    for block in &caller.blocks {
                        if let Some(Terminator::Invoke {
                            target,
                            normal,
                            keep_result: true,
                            ..
                        }) = &block.terminator
                        {
                            let callee = match target {
                                crate::Target::Function(f)
                                | crate::Target::FunctionWithEnv { function: f, .. } => Some(f.0),
                                _ => None,
                            };
                            if callee == Some(fid) {
                                normal_blocks.push(*normal);
                            }
                        }
                    }
                    if normal_blocks.is_empty() {
                        continue;
                    }
                    let mut repl: HashMap<Register, Register> = HashMap::new();
                    let mut inserts: Vec<(BlockId, Register, Register)> = Vec::new();
                    for nb_id in normal_blocks {
                        if let Some(p) = caller
                            .blocks
                            .get(nb_id.0)
                            .and_then(|nb| nb.params.first().copied())
                            && caller.reg_types.get(p.0) != Some(&raw_ty)
                        {
                            if let Some(slot) = caller.reg_types.get_mut(p.0) {
                                *slot = raw_ty;
                            }
                            let (boxed_ty, _) = make_box_inst(abi, p);
                            let p_boxed = Register(caller.registers);
                            caller.registers += 1;
                            caller.reg_types.push(boxed_ty);
                            repl.insert(p, p_boxed);
                            inserts.push((nb_id, p_boxed, p));
                        }
                    }
                    if !repl.is_empty() {
                        substitute_registers(caller, &repl);
                        for (nb_id, p_boxed, p_raw) in inserts {
                            if let Some(nb) = caller.blocks.get_mut(nb_id.0) {
                                nb.instructions
                                    .insert(0, (p_boxed, make_box_inst(abi, p_raw).1));
                            }
                        }
                        dirty.insert(FunctionId(caller_idx));
                    }
                }
            }

            // 2. Parameter unboxing for eligible direct-only functions.
            let boxed_per_fn: Vec<(BTreeSet<Register>, BTreeSet<Register>)> = program
                .functions
                .iter()
                .map(|f| compute_boxed_scalar_regs(f, abi))
                .collect();
            let mut call_sites_per_fn: Vec<Vec<(usize, BlockId, Vec<Register>)>> =
                vec![Vec::new(); fn_count];
            for (caller_idx, caller) in program.functions.iter().enumerate() {
                if reachable.get(caller_idx) != Some(&true) {
                    continue;
                }
                for &bid in &caller.rpo() {
                    if let Some(block) = caller.blocks.get(bid.0)
                        && let Some(Terminator::Invoke {
                            target, arguments, ..
                        }) = &block.terminator
                    {
                        let callee = match target {
                            crate::Target::Function(f)
                            | crate::Target::FunctionWithEnv { function: f, .. } => Some(f.0),
                            _ => None,
                        };
                        if let Some(cf) = callee
                            && let Some(sites) = call_sites_per_fn.get_mut(cf)
                        {
                            sites.push((caller_idx, bid, arguments.clone()));
                        }
                    }
                }
            }

            let mut unbox_params = Vec::new();
            for (fid, func) in program.functions.iter().enumerate() {
                if ineligible.contains(&fid) || func.arity == 0 {
                    continue;
                }
                let Some(sites) = call_sites_per_fn.get(fid) else {
                    continue;
                };
                if sites.is_empty() {
                    continue;
                }
                let Some(entry) = func.blocks.first() else {
                    continue;
                };
                // Check which entry params are unboxed directly inside `func`.
                let mut unboxed_inside = BTreeSet::new();
                for block in &func.blocks {
                    for (_, inst) in &block.instructions {
                        if let Some(src) = inst_is_unbox_of(inst, abi) {
                            unboxed_inside.insert(src);
                        }
                    }
                }
                for (param_idx, &param_reg) in entry.params.iter().enumerate() {
                    if func
                        .param_abi
                        .get(param_idx)
                        .copied()
                        .unwrap_or(ScalarAbi::Value)
                        != ScalarAbi::Value
                    {
                        continue;
                    }
                    // The declared range lets a caller pass a proven small
                    // integer or a nonnegative signed magnitude to a U64 slot.
                    let declared = func
                        .wide_int_params
                        .iter()
                        .find_map(|(reg, kind)| (*reg == param_reg).then_some(*kind));
                    if declared.is_some_and(|kind| kind != abi) {
                        continue;
                    }
                    let declared_wide = declared.is_some();
                    let mut saw_strict = unboxed_inside.contains(&param_reg);
                    let all_callers_ok = sites.iter().all(|(caller_idx, _, args)| {
                        let Some(&arg) = args.get(param_idx) else {
                            return false;
                        };
                        let Some((caller_boxed, caller_strict)) = boxed_per_fn.get(*caller_idx)
                        else {
                            return false;
                        };
                        let Some(caller) = program.functions.get(*caller_idx) else {
                            return false;
                        };
                        let arg_ty = caller.reg_types.get(arg.0);
                        let is_raw = arg_ty == Some(&raw_ty);
                        if caller_strict.contains(&arg) || is_raw {
                            saw_strict = true;
                        }
                        caller_boxed.contains(&arg)
                            || (declared_wide
                                && (matches!(arg_ty, Some(MirTy::SmallInt | MirTy::Int))
                                    || caller.wide_int_params.contains(&(arg, abi))))
                            || (*caller_idx == fid && arg == param_reg)
                            || is_raw
                    });
                    if all_callers_ok && saw_strict {
                        unbox_params.push((fid, param_idx, declared_wide));
                    }
                }
            }

            for (fid, param_idx, declared_wide) in unbox_params {
                if let Some(func) = program.functions.get_mut(fid) {
                    if let Some(slot) = func.param_abi.get_mut(param_idx) {
                        *slot = abi;
                    }
                    if let Some(param_reg) = func
                        .blocks
                        .first()
                        .and_then(|b| b.params.get(param_idx).copied())
                    {
                        if let Some(slot) = func.reg_types.get_mut(param_reg.0) {
                            *slot = raw_ty;
                        }
                        let (boxed_ty, box_inst) = make_box_inst(abi, param_reg);
                        let p_boxed = Register(func.registers);
                        func.registers += 1;
                        func.reg_types.push(boxed_ty);
                        let mut repl = HashMap::new();
                        repl.insert(param_reg, p_boxed);
                        substitute_registers(func, &repl);
                        if let Some(entry) = func.blocks.first_mut() {
                            entry.instructions.insert(0, (p_boxed, box_inst));
                        }
                        dirty.insert(FunctionId(fid));
                    }
                }
                for (caller_idx, caller) in program.functions.iter_mut().enumerate() {
                    let mut sites: Vec<(BlockId, Register)> = Vec::new();
                    for (b_idx, block) in caller.blocks.iter().enumerate() {
                        if let Some(Terminator::Invoke {
                            target, arguments, ..
                        }) = &block.terminator
                        {
                            let callee = match target {
                                crate::Target::Function(f)
                                | crate::Target::FunctionWithEnv { function: f, .. } => Some(f.0),
                                _ => None,
                            };
                            if callee == Some(fid)
                                && let Some(&arg) = arguments.get(param_idx)
                            {
                                sites.push((BlockId(b_idx), arg));
                            }
                        }
                    }
                    if sites.is_empty() {
                        continue;
                    }
                    let mut conversions = HashMap::new();
                    if declared_wide {
                        for (dst, inst) in caller.blocks.iter().flat_map(|b| &b.instructions) {
                            match (abi, inst) {
                                (ScalarAbi::IntU64, Instruction::BoxI64(r)) => {
                                    conversions.insert(*dst, *r);
                                }
                                (ScalarAbi::IntI64, Instruction::BoxU64(r)) => {
                                    conversions.insert(*dst, *r);
                                }
                                _ => {}
                            }
                        }
                    }
                    for (bid, arg) in sites {
                        if caller.reg_types.get(arg.0) == Some(&raw_ty) {
                            continue;
                        }
                        let raw = Register(caller.registers);
                        caller.registers += 1;
                        caller.reg_types.push(raw_ty);
                        if let Some(block) = caller.blocks.get_mut(bid.0) {
                            let inst = match (abi, conversions.get(&arg)) {
                                (ScalarAbi::IntU64, Some(&r)) => Instruction::I64ToU64(r),
                                (ScalarAbi::IntI64, Some(&r)) => Instruction::U64ToI64(r),
                                _ => make_unbox_inst(abi, arg).1,
                            };
                            block.instructions.push((raw, inst));
                            if let Some(Terminator::Invoke { arguments, .. }) =
                                &mut block.terminator
                                && let Some(slot) = arguments.get_mut(param_idx)
                            {
                                *slot = raw;
                            }
                        }
                        dirty.insert(FunctionId(caller_idx));
                    }
                }
            }
        }

        if dirty.is_empty() {
            break;
        }
        optimize_functions(program, &dirty);
    }
}

/// Computes interprocedural `nounwind` facts across all functions in `program`.
pub(crate) fn compute_nounwind(program: &mut Program) {
    let n = program.functions.len();
    let mut nounwind = vec![true; n];

    // Precompute intraprocedural infallibility (instructions + runtime calls + indirect/draft).
    for (idx, func) in program.functions.iter().enumerate() {
        let order = func.rpo();
        let mut small_consts: HashMap<Register, i64> = HashMap::new();
        for &bid in &order {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for &(dst, ref inst) in &block.instructions {
                if let Instruction::ConstSmallInt(v) = inst {
                    small_consts.insert(dst, *v);
                }
            }
        }
        let mut ok = true;
        for &bid in &order {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                match inst {
                    Instruction::IntBinOp {
                        op: IntBinOp::Div | IntBinOp::Rem,
                        right,
                        ..
                    } if !small_consts.get(right).is_some_and(|&v| v != 0) => {
                        ok = false;
                        break;
                    }
                    Instruction::IntBinOp {
                        op: IntBinOp::Shl | IntBinOp::Shr,
                        right,
                        ..
                    } if !small_consts.get(right).is_some_and(|&v| v >= 0) => {
                        ok = false;
                        break;
                    }
                    _ => {}
                }
            }
            if !ok {
                break;
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                match target {
                    crate::Target::Runtime(op) if !op.is_nounwind() => {
                        ok = false;
                        break;
                    }
                    crate::Target::Indirect { .. }
                    | crate::Target::Draft(_)
                    | crate::Target::Foreign(_) => {
                        ok = false;
                        break;
                    }
                    _ => {}
                }
            }
        }
        if let Some(slot) = nounwind.get_mut(idx) {
            *slot = ok;
        }
    }

    // Fixed-point propagation across direct function calls.
    loop {
        let mut changed = false;
        for (idx, func) in program.functions.iter().enumerate() {
            if !nounwind.get(idx).copied().unwrap_or(false) {
                continue;
            }
            let order = func.rpo();
            'blocks: for &bid in &order {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                    let callee = match target {
                        crate::Target::Function(fid)
                        | crate::Target::FunctionWithEnv { function: fid, .. } => Some(*fid),
                        _ => None,
                    };
                    if let Some(fid) = callee
                        && !nounwind.get(fid.0).copied().unwrap_or(false)
                    {
                        if let Some(slot) = nounwind.get_mut(idx) {
                            *slot = false;
                        }
                        changed = true;
                        break 'blocks;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    for (func, nw) in program.functions.iter_mut().zip(nounwind) {
        func.nounwind = nw;
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum OperandKey {
    Reg(Register),
    RawU64(u64),
    SmallInt(i64),
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum LoadKey {
    ArrayGet(OperandKey, OperandKey),
    F64ArrayGet(OperandKey, OperandKey),
    RecordGet(OperandKey, OperandKey),
    RecordGetF64(OperandKey, OperandKey),
    Len(OperandKey),
    IsTagId(OperandKey, OperandKey),
}

/// Eliminates redundant array, record, `len`, and tag-id loads along single-predecessor
/// chains using Ril's disjoint object-kind memory model (e.g. record field updates never
/// alias array elements, so repeated `bodies[i]` loads collapse to one).
fn eliminate_redundant_loads(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut has_draft = false;
    let mut pred_count: HashMap<BlockId, usize> = HashMap::new();
    let mut single_pred: HashMap<BlockId, BlockId> = HashMap::new();
    let mut op_consts: HashMap<Register, OperandKey> = HashMap::new();

    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::RawU64(v) => {
                    op_consts.insert(dst, OperandKey::RawU64(*v));
                }
                Instruction::ConstSmallInt(v) => {
                    op_consts.insert(dst, OperandKey::SmallInt(*v));
                }
                _ => {}
            }
        }
        if let Some(term) = &block.terminator {
            if matches!(
                term,
                Terminator::Invoke {
                    target: crate::Target::Draft(_) | crate::Target::Foreign(_),
                    ..
                }
            ) {
                has_draft = true;
            }
            for succ in term.successors() {
                let count = pred_count.entry(succ).or_insert(0);
                *count += 1;
                if *count == 1 {
                    single_pred.insert(succ, bid);
                } else {
                    single_pred.remove(&succ);
                }
            }
        }
    }
    if has_draft {
        return false;
    }

    let canon = |r: Register| op_consts.get(&r).copied().unwrap_or(OperandKey::Reg(r));
    let mut out_avail: HashMap<BlockId, HashMap<LoadKey, Register>> = HashMap::new();
    let mut replacements: HashMap<Register, Register> = HashMap::new();
    let mut rewrites: Vec<(BlockId, BlockId, Option<Register>, Register)> = Vec::new();

    for &bid in &order {
        let mut avail = if bid != BlockId(0)
            && let Some(&pred) = single_pred.get(&bid)
            && let Some(pred_map) = out_avail.get(&pred)
        {
            // Only inherit along non-unwind edges.
            let is_unwind = function.blocks.get(pred.0).is_some_and(|pb| {
                matches!(
                    &pb.terminator,
                    Some(Terminator::Invoke { unwind, .. }) if *unwind == bid
                )
            });
            if is_unwind {
                HashMap::new()
            } else {
                pred_map.clone()
            }
        } else {
            HashMap::new()
        };

        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            if let Instruction::RuntimeCall { op, arguments } = inst {
                match (*op, arguments.as_slice()) {
                    (RuntimeOp::IsTagId, [o, t]) => {
                        let key = LoadKey::IsTagId(
                            canon(resolve_reg(&replacements, *o)),
                            canon(resolve_reg(&replacements, *t)),
                        );
                        if let Some(&cached) = avail.get(&key) {
                            let cached = resolve_reg(&replacements, cached);
                            replacements.insert(dst, cached);
                        } else {
                            avail.insert(key, dst);
                        }
                    }
                    (RuntimeOp::ArrayGetProved, [a, k]) => {
                        let key = LoadKey::ArrayGet(
                            canon(resolve_reg(&replacements, *a)),
                            canon(resolve_reg(&replacements, *k)),
                        );
                        if let Some(&cached) = avail.get(&key) {
                            let cached = resolve_reg(&replacements, cached);
                            replacements.insert(dst, cached);
                        } else {
                            avail.insert(key, dst);
                        }
                    }
                    (RuntimeOp::F64ArrayGetProved, [a, k]) => {
                        let key = LoadKey::F64ArrayGet(
                            canon(resolve_reg(&replacements, *a)),
                            canon(resolve_reg(&replacements, *k)),
                        );
                        if let Some(&cached) = avail.get(&key) {
                            let cached = resolve_reg(&replacements, cached);
                            replacements.insert(dst, cached);
                        } else {
                            avail.insert(key, dst);
                        }
                    }
                    _ => match op.mem_effect() {
                        MemEffect::Pure => {}
                        MemEffect::WriteRecord => {
                            avail.retain(|k, _| {
                                !matches!(k, LoadKey::RecordGet(..) | LoadKey::RecordGetF64(..))
                            });
                        }
                        MemEffect::WriteF64Array => {
                            avail.retain(|k, _| !matches!(k, LoadKey::F64ArrayGet(..)));
                        }
                        MemEffect::WriteF64ArrayLen => {
                            avail.retain(|k, _| {
                                !matches!(k, LoadKey::F64ArrayGet(..) | LoadKey::Len(_))
                            });
                        }
                        MemEffect::WriteArray => {
                            avail.retain(|k, _| !matches!(k, LoadKey::ArrayGet(..)));
                        }
                        MemEffect::WriteArrayLen => {
                            avail.retain(|k, _| {
                                !matches!(
                                    k,
                                    LoadKey::ArrayGet(..)
                                        | LoadKey::F64ArrayGet(..)
                                        | LoadKey::Len(_)
                                )
                            });
                        }
                        MemEffect::ClobberAll => avail.clear(),
                    },
                }
            }
        }
        if let Some(Terminator::Invoke {
            target,
            arguments,
            normal,
            cleanup,
            ..
        }) = &block.terminator
        {
            let normal_unique = pred_count.get(normal).copied().unwrap_or(0) == 1;
            let normal_param = function.blocks.get(normal.0).and_then(|nb| {
                (nb.params.len() == 1)
                    .then(|| nb.params.first().copied())
                    .flatten()
            });

            let load_key = if !*cleanup && let crate::Target::Runtime(op) = target {
                match (*op, arguments.as_slice()) {
                    (RuntimeOp::ArrayGet, [a, k]) => Some(LoadKey::ArrayGet(
                        canon(resolve_reg(&replacements, *a)),
                        canon(resolve_reg(&replacements, *k)),
                    )),
                    (RuntimeOp::F64ArrayGet, [a, k]) => Some(LoadKey::F64ArrayGet(
                        canon(resolve_reg(&replacements, *a)),
                        canon(resolve_reg(&replacements, *k)),
                    )),
                    (RuntimeOp::RecordGet, [r, i]) => Some(LoadKey::RecordGet(
                        canon(resolve_reg(&replacements, *r)),
                        canon(resolve_reg(&replacements, *i)),
                    )),
                    (RuntimeOp::RecordGetF64, [r, i]) => Some(LoadKey::RecordGetF64(
                        canon(resolve_reg(&replacements, *r)),
                        canon(resolve_reg(&replacements, *i)),
                    )),
                    (RuntimeOp::Len, [o]) => {
                        Some(LoadKey::Len(canon(resolve_reg(&replacements, *o))))
                    }
                    (RuntimeOp::IsTagId, [o, t]) => Some(LoadKey::IsTagId(
                        canon(resolve_reg(&replacements, *o)),
                        canon(resolve_reg(&replacements, *t)),
                    )),
                    _ => None,
                }
            } else {
                None
            };

            if let Some(key) = load_key {
                if normal_unique && let Some(&cached) = avail.get(&key) {
                    let cached = resolve_reg(&replacements, cached);
                    if let Some(param) = normal_param {
                        replacements.insert(param, cached);
                    }
                    rewrites.push((bid, *normal, normal_param, cached));
                } else if normal_unique && let Some(param) = normal_param {
                    avail.insert(key, param);
                }
            } else if let crate::Target::Runtime(op) = target {
                match op.mem_effect() {
                    MemEffect::WriteRecord => {
                        avail.retain(|k, _| {
                            !matches!(k, LoadKey::RecordGet(..) | LoadKey::RecordGetF64(..))
                        });
                    }
                    MemEffect::WriteF64Array => {
                        avail.retain(|k, _| !matches!(k, LoadKey::F64ArrayGet(..)));
                    }
                    MemEffect::WriteF64ArrayLen => {
                        avail.retain(|k, _| {
                            !matches!(k, LoadKey::F64ArrayGet(..) | LoadKey::Len(_))
                        });
                    }
                    MemEffect::WriteArray => {
                        avail.retain(|k, _| !matches!(k, LoadKey::ArrayGet(..)));
                    }
                    MemEffect::WriteArrayLen => {
                        avail.retain(|k, _| {
                            !matches!(
                                k,
                                LoadKey::ArrayGet(..) | LoadKey::F64ArrayGet(..) | LoadKey::Len(_)
                            )
                        });
                    }
                    MemEffect::Pure => {}
                    MemEffect::ClobberAll => avail.clear(),
                }
            } else {
                avail.clear();
            }
        }
        out_avail.insert(bid, avail);
    }

    if rewrites.is_empty() && replacements.is_empty() {
        return false;
    }

    for (bid, normal, _param, _cached) in rewrites {
        if let Some(nb) = function.blocks.get_mut(normal.0) {
            nb.params.clear();
        }
        if let Some(block) = function.blocks.get_mut(bid.0) {
            block.terminator = Some(Terminator::Jump(normal, Vec::new()));
        }
    }
    if !replacements.is_empty() {
        substitute_registers(function, &replacements);
    }
    true
}

/// Hoists `BoxF64(FloatConst(bits))` out of natural loops into the loop's unique
/// outside-loop `Jump` preheader, eliminating per-iteration heap boxing of float constants.
fn hoist_loop_invariant_boxed_floats(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut rpo_pos: HashMap<BlockId, usize> = HashMap::new();
    for (idx, &bid) in order.iter().enumerate() {
        rpo_pos.insert(bid, idx);
    }
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    let mut float_consts: HashMap<Register, u64> = HashMap::new();
    let mut back_edges: Vec<(BlockId, BlockId)> = Vec::new();

    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            if let Instruction::FloatConst(bits) = inst {
                float_consts.insert(dst, *bits);
            }
        }
        if let Some(term) = &block.terminator {
            let from_pos = rpo_pos.get(&bid).copied().unwrap_or(usize::MAX);
            for succ in term.successors() {
                preds.entry(succ).or_default().push(bid);
                let to_pos = rpo_pos.get(&succ).copied().unwrap_or(usize::MAX);
                if to_pos <= from_pos {
                    back_edges.push((bid, succ));
                }
            }
        }
    }
    if back_edges.is_empty() || float_consts.is_empty() {
        return false;
    }

    // Map each loop block to the unique Jump preheader of its enclosing natural loop.
    let mut block_preheader: HashMap<BlockId, BlockId> = HashMap::new();
    for (tail, header) in back_edges {
        let mut loop_blocks = BTreeSet::new();
        loop_blocks.insert(header);
        let mut stack = vec![tail];
        while let Some(cur) = stack.pop() {
            if loop_blocks.insert(cur)
                && let Some(ps) = preds.get(&cur)
            {
                for &p in ps {
                    if !loop_blocks.contains(&p) {
                        stack.push(p);
                    }
                }
            }
        }
        let outside_preds: Vec<BlockId> = preds
            .get(&header)
            .into_iter()
            .flatten()
            .copied()
            .filter(|p| !loop_blocks.contains(p))
            .collect();
        if let [pre] = outside_preds.as_slice() {
            let pre = *pre;
            let is_jump = function.blocks.get(pre.0).is_some_and(
                |b| matches!(b.terminator, Some(Terminator::Jump(t, _)) if t == header),
            );
            if is_jump {
                for b in loop_blocks {
                    block_preheader.entry(b).or_insert(pre);
                }
            }
        }
    }
    if block_preheader.is_empty() {
        return false;
    }

    let mut hoisted: HashMap<(BlockId, u64), Register> = HashMap::new();
    let mut replacements: HashMap<Register, Register> = HashMap::new();
    let mut to_remove: BTreeSet<Register> = BTreeSet::new();

    for &bid in &order {
        let Some(&pre) = block_preheader.get(&bid) else {
            continue;
        };
        if pre == bid {
            continue;
        }
        let candidates: Vec<(Register, u64)> = function
            .blocks
            .get(bid.0)
            .map(|b| {
                b.instructions
                    .iter()
                    .filter_map(|&(dst, ref inst)| {
                        if let Instruction::BoxF64(raw) = inst {
                            float_consts.get(raw).map(|&bits| (dst, bits))
                        } else {
                            None
                        }
                    })
                    .collect()
            })
            .unwrap_or_default();
        for (dst, bits) in candidates {
            let hoisted_reg = *hoisted.entry((pre, bits)).or_insert_with(|| {
                let raw_id = Register(function.registers);
                function.registers += 1;
                function.reg_types.push(MirTy::RawF64);
                let boxed_id = Register(function.registers);
                function.registers += 1;
                function.reg_types.push(MirTy::F64);
                if let Some(pb) = function.blocks.get_mut(pre.0) {
                    pb.instructions
                        .push((raw_id, Instruction::FloatConst(bits)));
                    pb.instructions
                        .push((boxed_id, Instruction::BoxF64(raw_id)));
                }
                boxed_id
            });
            replacements.insert(dst, hoisted_reg);
            to_remove.insert(dst);
        }
    }

    if replacements.is_empty() {
        return false;
    }
    substitute_registers(function, &replacements);
    for block in &mut function.blocks {
        block
            .instructions
            .retain(|(dst, _)| !to_remove.contains(dst));
    }
    true
}

/// Refines `MirTy::Any`/`MirTy::Int` on block parameters and bitwise/rem/shr results when
/// all incoming values are guaranteed non-GC immediate types (`Bool`, `Unit`, `SmallInt`).
fn propagate_mir_types(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut invoke_targets = BTreeSet::new();
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        match &block.terminator {
            Some(Terminator::Jump(target, args)) => {
                incoming.entry(*target).or_default().push(args.clone());
            }
            Some(Terminator::Invoke { normal, unwind, .. }) => {
                invoke_targets.insert(*normal);
                invoke_targets.insert(*unwind);
            }
            _ => {}
        }
    }
    let mut const_one: BTreeSet<Register> = BTreeSet::new();
    let mut inc_of: HashMap<Register, Register> = HashMap::new();
    let mut lt_small_bound: BTreeSet<(BlockId, Register)> = BTreeSet::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            if matches!(inst, Instruction::ConstSmallInt(1)) {
                const_one.insert(dst);
            }
        }
    }
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        let mut lt_conds: HashMap<Register, (Register, Register)> = HashMap::new();
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::IntBinOp {
                    op: IntBinOp::Add,
                    left,
                    right,
                } if const_one.contains(right) => {
                    inc_of.insert(dst, *left);
                }
                Instruction::IntBinOp {
                    op: IntBinOp::Lt,
                    left,
                    right,
                } => {
                    lt_conds.insert(dst, (*left, *right));
                }
                _ => {}
            }
        }
        if let Some(Terminator::Branch { condition, .. }) = &block.terminator
            && let Some(&(lhs, rhs)) = lt_conds.get(condition)
            && function.reg_types.get(rhs.0) == Some(&MirTy::SmallInt)
        {
            lt_small_bound.insert((bid, lhs));
        }
    }
    let mut changed = false;
    // Greatest-fixed-point SmallInt phi-cycle refinement (handles loop-carried `var`s
    // with inner `if`/`match` joins such as `header_sum <-> if_join_sum`).
    {
        let mut candidates: BTreeSet<Register> = BTreeSet::new();
        let mut param_loc: HashMap<Register, (BlockId, usize)> = HashMap::new();
        for &bid in &order {
            if bid == BlockId(0) || invoke_targets.contains(&bid) {
                continue;
            }
            if incoming.get(&bid).is_none_or(Vec::is_empty) {
                continue;
            }
            if let Some(block) = function.blocks.get(bid.0) {
                for (idx, &param) in block.params.iter().enumerate() {
                    if matches!(
                        function.reg_types.get(param.0),
                        Some(MirTy::Any | MirTy::Int)
                    ) {
                        param_loc.insert(param, (bid, idx));
                        candidates.insert(param);
                    }
                }
            }
        }
        loop {
            let mut to_remove = Vec::new();
            for &param in &candidates {
                let Some(&(bid, idx)) = param_loc.get(&param) else {
                    continue;
                };
                let ok = incoming.get(&bid).is_some_and(|edges| {
                    edges.iter().all(|edge| {
                        edge.get(idx).is_some_and(|&arg| {
                            arg == param
                                || function.reg_types.get(arg.0) == Some(&MirTy::SmallInt)
                                || candidates.contains(&arg)
                        })
                    })
                });
                if !ok {
                    to_remove.push(param);
                }
            }
            if to_remove.is_empty() {
                break;
            }
            for p in to_remove {
                candidates.remove(&p);
            }
        }
        for param in candidates {
            if let Some(slot) = function.reg_types.get_mut(param.0) {
                *slot = MirTy::SmallInt;
                changed = true;
            }
        }
    }
    for &bid in &order {
        if let Some(block) = function.blocks.get(bid.0) {
            if bid != BlockId(0)
                && !invoke_targets.contains(&bid)
                && let Some(edges) = incoming.get(&bid)
                && !edges.is_empty()
            {
                for (idx, &param) in block.params.iter().enumerate() {
                    let cur = function
                        .reg_types
                        .get(param.0)
                        .copied()
                        .unwrap_or(MirTy::Any);
                    if !cur.is_gc_managed() {
                        continue;
                    }
                    if lt_small_bound.contains(&(bid, param)) {
                        let mut incs = Vec::new();
                        let mut has_small_init = false;
                        let mut ok_ind = true;
                        for edge in edges {
                            let Some(&arg) = edge.get(idx) else {
                                ok_ind = false;
                                break;
                            };
                            if arg == param {
                                continue;
                            }
                            if inc_of.get(&arg) == Some(&param) {
                                incs.push(arg);
                            } else if function.reg_types.get(arg.0) == Some(&MirTy::SmallInt) {
                                has_small_init = true;
                            } else {
                                ok_ind = false;
                                break;
                            }
                        }
                        if ok_ind && has_small_init && !incs.is_empty() {
                            if let Some(slot) = function.reg_types.get_mut(param.0) {
                                *slot = MirTy::SmallInt;
                                changed = true;
                            }
                            for inc_reg in incs {
                                if let Some(slot) = function.reg_types.get_mut(inc_reg.0)
                                    && *slot != MirTy::SmallInt
                                {
                                    *slot = MirTy::SmallInt;
                                    changed = true;
                                }
                            }
                            continue;
                        }
                    }
                    let mut agreed: Option<MirTy> = None;
                    let mut ok = true;
                    for edge in edges {
                        let Some(&arg) = edge.get(idx) else {
                            ok = false;
                            break;
                        };
                        if arg == param {
                            continue;
                        }
                        let ty = function.reg_types.get(arg.0).copied().unwrap_or(MirTy::Any);
                        if !matches!(ty, MirTy::Bool | MirTy::Unit | MirTy::SmallInt) {
                            ok = false;
                            break;
                        }
                        match agreed {
                            None => agreed = Some(ty),
                            Some(prev) if prev == ty => {}
                            Some(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok
                        && let Some(refined) = agreed
                        && let Some(slot) = function.reg_types.get_mut(param.0)
                    {
                        *slot = refined;
                        changed = true;
                    }
                }
            }
            for &(dst, ref inst) in &block.instructions {
                if let Instruction::IntBinOp {
                    op:
                        IntBinOp::BitAnd
                        | IntBinOp::BitOr
                        | IntBinOp::BitXor
                        | IntBinOp::Rem
                        | IntBinOp::Shr,
                    left,
                    right,
                } = inst
                    && function.reg_types.get(dst.0) != Some(&MirTy::SmallInt)
                    && function.reg_types.get(left.0) == Some(&MirTy::SmallInt)
                    && function.reg_types.get(right.0) == Some(&MirTy::SmallInt)
                    && let Some(slot) = function.reg_types.get_mut(dst.0)
                {
                    *slot = MirTy::SmallInt;
                    changed = true;
                }
                if let Instruction::IntUnaryOp {
                    op: IntUnaryOp::BitNot,
                    value,
                } = inst
                    && function.reg_types.get(dst.0) != Some(&MirTy::SmallInt)
                    && function.reg_types.get(value.0) == Some(&MirTy::SmallInt)
                    && let Some(slot) = function.reg_types.get_mut(dst.0)
                {
                    *slot = MirTy::SmallInt;
                    changed = true;
                }
            }
        }
    }
    changed
}

/// Cancels `Unbox*(Box*(raw)) -> raw` and folds `UnboxU64/I64(ConstSmallInt(v)) -> ConstU64/I64(v)`.
fn unbox_scalar_roundtrips(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut boxed_f64: HashMap<Register, Register> = HashMap::new();
    let mut boxed_f32: HashMap<Register, Register> = HashMap::new();
    let mut boxed_u32: HashMap<Register, Register> = HashMap::new();
    let mut boxed_i32: HashMap<Register, Register> = HashMap::new();
    let mut boxed_u64: HashMap<Register, Register> = HashMap::new();
    let mut boxed_i64: HashMap<Register, Register> = HashMap::new();
    let mut wide_consts: HashMap<Register, i128> = HashMap::new();
    let mut small_consts: HashMap<Register, i64> = HashMap::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::BoxF64(raw) => {
                    boxed_f64.insert(dst, *raw);
                }
                Instruction::BoxF32(raw) => {
                    boxed_f32.insert(dst, *raw);
                }
                Instruction::U32ToSmallInt(raw) => {
                    boxed_u32.insert(dst, *raw);
                }
                Instruction::I32ToSmallInt(raw) => {
                    boxed_i32.insert(dst, *raw);
                }
                Instruction::BoxU64(raw) | Instruction::U64ToSmallInt(raw) => {
                    boxed_u64.insert(dst, *raw);
                }
                Instruction::BoxI64(raw) | Instruction::I64ToSmallInt(raw) => {
                    boxed_i64.insert(dst, *raw);
                }
                Instruction::ConstU64(v) => {
                    wide_consts.insert(dst, i128::from(*v));
                }
                Instruction::ConstI64(v) => {
                    wide_consts.insert(dst, i128::from(*v));
                }
                Instruction::U64BinOp { op, left, right }
                | Instruction::I64BinOp { op, left, right } => {
                    // A folded wide constant can cross a signed/unsigned
                    // boundary without boxing only if its exact value fits.
                    if let (Some(&a), Some(&b)) = (wide_consts.get(left), wide_consts.get(right)) {
                        let value = match op {
                            IntBinOp::Add => a.checked_add(b),
                            IntBinOp::Sub => a.checked_sub(b),
                            _ => None,
                        };
                        if let Some(value) = value
                            && match inst {
                                Instruction::U64BinOp { .. } => u64::try_from(value).is_ok(),
                                _ => i64::try_from(value).is_ok(),
                            }
                        {
                            wide_consts.insert(dst, value);
                        }
                    }
                }
                Instruction::ConstSmallInt(v) => {
                    small_consts.insert(dst, *v);
                }
                _ => {}
            }
        }
    }
    let mut replacements: HashMap<Register, Register> = HashMap::new();
    let mut changed = false;
    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        let old_insts = std::mem::take(&mut block.instructions);
        let mut new_insts = Vec::with_capacity(old_insts.len());
        for (dst, mut inst) in old_insts {
            match &mut inst {
                Instruction::RefineSmallInt(src) => {
                    // Only this use is range-checked. Tag the original raw
                    // scalar here and keep all earlier wide uses intact.
                    if let Some(&raw) = boxed_u64.get(src) {
                        inst = Instruction::U64ToSmallInt(raw);
                        changed = true;
                    } else if let Some(&raw) = boxed_i64.get(src) {
                        inst = Instruction::I64ToSmallInt(raw);
                        changed = true;
                    }
                }
                Instruction::UnboxF64(src) => {
                    if let Some(&raw) = boxed_f64.get(src) {
                        replacements.insert(dst, raw);
                    }
                }
                Instruction::UnboxF32(src) => {
                    if let Some(&raw) = boxed_f32.get(src) {
                        replacements.insert(dst, raw);
                    }
                }
                Instruction::UnboxU32(src) => {
                    if let Some(&raw) = boxed_u32.get(src) {
                        replacements.insert(dst, raw);
                    } else if let Some(&v) = small_consts.get(src)
                        && v >= 0
                        && v <= i64::from(u32::MAX)
                    {
                        inst = Instruction::ConstU32(v as u32);
                        changed = true;
                    }
                }
                Instruction::UnboxI32(src) => {
                    if let Some(&raw) = boxed_i32.get(src) {
                        replacements.insert(dst, raw);
                    } else if let Some(&v) = small_consts.get(src)
                        && v >= i64::from(i32::MIN)
                        && v <= i64::from(i32::MAX)
                    {
                        inst = Instruction::ConstI32(v as i32);
                        changed = true;
                    }
                }
                Instruction::UnboxU64(src) => {
                    if let Some(&raw) = boxed_u64.get(src) {
                        replacements.insert(dst, raw);
                    } else if let Some(v) = small_consts
                        .get(src)
                        .copied()
                        .map(i128::from)
                        .or_else(|| {
                            boxed_i64
                                .get(src)
                                .and_then(|raw| wide_consts.get(raw))
                                .copied()
                        })
                        .and_then(|v| u64::try_from(v).ok())
                    {
                        inst = Instruction::ConstU64(v);
                        changed = true;
                    }
                }
                Instruction::UnboxI64(src) => {
                    if let Some(&raw) = boxed_i64.get(src) {
                        replacements.insert(dst, raw);
                    } else if let Some(v) = small_consts.get(src).copied().or_else(|| {
                        let raw = boxed_u64.get(src)?;
                        i64::try_from(*wide_consts.get(raw)?).ok()
                    }) {
                        inst = Instruction::ConstI64(v);
                        changed = true;
                    }
                }
                Instruction::IntBinOp { op, left, right }
                    if matches!(
                        op,
                        IntBinOp::Eq
                            | IntBinOp::Ne
                            | IntBinOp::Lt
                            | IntBinOp::Le
                            | IntBinOp::Gt
                            | IntBinOp::Ge
                    ) =>
                {
                    let op = *op;
                    let lhs = *left;
                    let rhs = *right;
                    let resolve_i64 = |reg: Register,
                                       boxed_i64: &HashMap<Register, Register>,
                                       small_consts: &HashMap<Register, i64>,
                                       reg_types: &mut Vec<MirTy>,
                                       registers: &mut usize,
                                       new_insts: &mut Vec<(Register, Instruction)>|
                     -> Option<Register> {
                        if let Some(&raw) = boxed_i64.get(&reg) {
                            return Some(raw);
                        }
                        if let Some(&v) = small_consts.get(&reg) {
                            let r = Register(*registers);
                            *registers += 1;
                            reg_types.push(MirTy::IntI64);
                            new_insts.push((r, Instruction::ConstI64(v)));
                            return Some(r);
                        }
                        if reg_types.get(reg.0) == Some(&MirTy::SmallInt) {
                            let r = Register(*registers);
                            *registers += 1;
                            reg_types.push(MirTy::IntI64);
                            new_insts.push((r, Instruction::UnboxI64(reg)));
                            return Some(r);
                        }
                        None
                    };
                    let resolve_u64 = |reg: Register,
                                       boxed_u64: &HashMap<Register, Register>,
                                       small_consts: &HashMap<Register, i64>,
                                       reg_types: &mut Vec<MirTy>,
                                       registers: &mut usize,
                                       new_insts: &mut Vec<(Register, Instruction)>|
                     -> Option<Register> {
                        if let Some(&raw) = boxed_u64.get(&reg) {
                            return Some(raw);
                        }
                        if let Some(&v) = small_consts.get(&reg)
                            && v >= 0
                        {
                            let r = Register(*registers);
                            *registers += 1;
                            reg_types.push(MirTy::IntU64);
                            new_insts.push((r, Instruction::ConstU64(v as u64)));
                            return Some(r);
                        }
                        None
                    };
                    if boxed_i64.contains_key(&lhs) || boxed_i64.contains_key(&rhs) {
                        let saved_len = new_insts.len();
                        let saved_regs = function.registers;
                        if let Some(a) = resolve_i64(
                            lhs,
                            &boxed_i64,
                            &small_consts,
                            &mut function.reg_types,
                            &mut function.registers,
                            &mut new_insts,
                        ) && let Some(b) = resolve_i64(
                            rhs,
                            &boxed_i64,
                            &small_consts,
                            &mut function.reg_types,
                            &mut function.registers,
                            &mut new_insts,
                        ) {
                            inst = Instruction::I64BinOp {
                                op,
                                left: a,
                                right: b,
                            };
                            changed = true;
                        } else {
                            new_insts.truncate(saved_len);
                            function.registers = saved_regs;
                            function.reg_types.truncate(saved_regs);
                        }
                    } else if boxed_u64.contains_key(&lhs) || boxed_u64.contains_key(&rhs) {
                        let saved_len = new_insts.len();
                        let saved_regs = function.registers;
                        if let Some(a) = resolve_u64(
                            lhs,
                            &boxed_u64,
                            &small_consts,
                            &mut function.reg_types,
                            &mut function.registers,
                            &mut new_insts,
                        ) && let Some(b) = resolve_u64(
                            rhs,
                            &boxed_u64,
                            &small_consts,
                            &mut function.reg_types,
                            &mut function.registers,
                            &mut new_insts,
                        ) {
                            inst = Instruction::U64BinOp {
                                op,
                                left: a,
                                right: b,
                            };
                            changed = true;
                        } else {
                            new_insts.truncate(saved_len);
                            function.registers = saved_regs;
                            function.reg_types.truncate(saved_regs);
                        }
                    }
                }
                _ => {}
            }
            new_insts.push((dst, inst));
        }
        block.instructions = new_insts;
    }
    if !replacements.is_empty() {
        substitute_registers(function, &replacements);
        for &bid in &order {
            if let Some(block) = function.blocks.get_mut(bid.0) {
                block
                    .instructions
                    .retain(|(dst, _)| !replacements.contains_key(dst));
            }
        }
        changed = true;
    }
    changed
}

/// Promotes Jump-only block parameters (such as `recur` accumulators and `if`/`match` merge
/// values) from boxed `Value` to unboxed `RawF64` / `IntU64` / `IntI64`.
fn unbox_scalar_block_params(
    function: &mut Function,
    fn_param_abi: &[Vec<ScalarAbi>],
    abi: ScalarAbi,
) -> bool {
    let Some(raw_ty) = abi.mir_ty() else {
        return false;
    };
    let order = function.rpo();
    let mut boxed_from: HashMap<Register, Register> = HashMap::new();
    let mut small_consts: HashMap<Register, i64> = HashMap::new();
    let mut strict_boxed: BTreeSet<Register> = BTreeSet::new();
    let mut unbox_sources: BTreeSet<Register> = BTreeSet::new();
    let mut invoke_targets: BTreeSet<BlockId> = BTreeSet::new();
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();

    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            if let Some(raw) = inst_is_box_of(inst, abi) {
                boxed_from.insert(dst, raw);
                if matches!(
                    inst,
                    Instruction::BoxF64(_)
                        | Instruction::U32ToSmallInt(_)
                        | Instruction::I32ToSmallInt(_)
                        | Instruction::BoxU64(_)
                        | Instruction::BoxI64(_)
                ) {
                    strict_boxed.insert(dst);
                }
            } else if let Some(src) = inst_is_unbox_of(inst, abi) {
                unbox_sources.insert(src);
            } else if let Instruction::ConstSmallInt(v) = inst
                && ((abi == ScalarAbi::IntU32 && *v >= 0 && *v <= i64::from(u32::MAX))
                    || (abi == ScalarAbi::IntI32
                        && *v >= i64::from(i32::MIN)
                        && *v <= i64::from(i32::MAX))
                    || (abi == ScalarAbi::IntU64 && *v >= 0)
                    || abi == ScalarAbi::IntI64)
            {
                small_consts.insert(dst, *v);
            }
        }
        match &block.terminator {
            Some(Terminator::Jump(target, args)) => {
                incoming.entry(*target).or_default().push(args.clone());
            }
            Some(Terminator::Invoke { normal, unwind, .. }) => {
                invoke_targets.insert(*normal);
                invoke_targets.insert(*unwind);
            }
            _ => {}
        }
    }

    if strict_boxed.is_empty() && unbox_sources.is_empty() {
        return false;
    }

    let mut param_location: HashMap<Register, (BlockId, usize)> = HashMap::new();
    let mut candidates: BTreeSet<Register> = BTreeSet::new();
    for &bid in &order {
        if bid == BlockId(0) || invoke_targets.contains(&bid) {
            continue;
        }
        let Some(edges) = incoming.get(&bid) else {
            continue;
        };
        if edges.is_empty() {
            continue;
        }
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for (idx, &param) in block.params.iter().enumerate() {
            if function.reg_types.get(param.0) != Some(&raw_ty) {
                param_location.insert(param, (bid, idx));
                candidates.insert(param);
            }
        }
    }

    loop {
        let mut to_remove = Vec::new();
        for &param in &candidates {
            let Some(&(bid, idx)) = param_location.get(&param) else {
                continue;
            };
            let Some(edges) = incoming.get(&bid) else {
                to_remove.push(param);
                continue;
            };
            let ok = edges.iter().all(|edge| {
                edge.get(idx).is_some_and(|arg| {
                    boxed_from.contains_key(arg)
                        || small_consts.contains_key(arg)
                        || candidates.contains(arg)
                        || function.reg_types.get(arg.0) == Some(&raw_ty)
                })
            });
            if !ok {
                to_remove.push(param);
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for p in to_remove {
            candidates.remove(&p);
        }
    }

    // Keep candidates that either feed an Unbox of `abi`, or receive a strict Box of `abi`
    // (critical for `if`/`match` merges returning `U64`/`I64` like `sha512_k`).
    let mut useful: BTreeSet<Register> = candidates
        .iter()
        .copied()
        .filter(|p| {
            unbox_sources.contains(p)
                || param_location.get(p).is_some_and(|&(bid, idx)| {
                    incoming.get(&bid).is_some_and(|edges| {
                        edges
                            .iter()
                            .any(|e| e.get(idx).is_some_and(|a| strict_boxed.contains(a)))
                    })
                })
        })
        .collect();
    loop {
        let mut grew = false;
        for &target_p in &useful.clone() {
            if let Some(&(bid, idx)) = param_location.get(&target_p)
                && let Some(edges) = incoming.get(&bid)
            {
                for edge in edges {
                    if let Some(&arg) = edge.get(idx)
                        && candidates.contains(&arg)
                        && useful.insert(arg)
                    {
                        grew = true;
                    }
                }
            }
        }
        for &cand in &candidates {
            if !useful.contains(&cand)
                && let Some(&(bid, idx)) = param_location.get(&cand)
                && let Some(edges) = incoming.get(&bid)
                && edges
                    .iter()
                    .any(|e| e.get(idx).is_some_and(|a| useful.contains(a)))
                && useful.insert(cand)
            {
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }

    if useful.is_empty() {
        return false;
    }

    // 1. Mark promoted params as `raw_ty`.
    for &p in &useful {
        if let Some(ty) = function.reg_types.get_mut(p.0) {
            *ty = raw_ty;
        }
    }

    // 2. Cancel every Unbox*(p) where p is now `raw_ty`.
    let mut replacements: HashMap<Register, Register> = HashMap::new();
    for &bid in &order {
        if let Some(block) = function.blocks.get(bid.0) {
            for &(dst, ref inst) in &block.instructions {
                if let Some(src) = inst_is_unbox_of(inst, abi)
                    && useful.contains(&src)
                {
                    replacements.insert(dst, src);
                }
            }
        }
    }
    if !replacements.is_empty() {
        substitute_registers(function, &replacements);
        for &bid in &order {
            if let Some(block) = function.blocks.get_mut(bid.0) {
                block
                    .instructions
                    .retain(|(dst, _)| !replacements.contains_key(dst));
            }
        }
    }

    // 3. Rewrite incoming Jump args targeting promoted params: Box*(raw) -> raw,
    //    or ConstSmallInt(v) -> ConstU64/ConstI64(v).
    let target_params: HashMap<BlockId, Vec<Register>> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (BlockId(i), b.params.clone()))
        .collect();
    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        let mut new_consts = Vec::new();
        if let Some(Terminator::Jump(target, args)) = &mut block.terminator
            && let Some(params) = target_params.get(target)
        {
            for (arg, param) in args.iter_mut().zip(params) {
                if useful.contains(param)
                    && !useful.contains(arg)
                    && function.reg_types.get(arg.0) != Some(&raw_ty)
                {
                    if let Some(&raw) = boxed_from.get(arg) {
                        *arg = raw;
                    } else if let Some(&v) = small_consts.get(arg) {
                        let id = Register(function.registers);
                        function.registers += 1;
                        function.reg_types.push(raw_ty);
                        let cinst = match abi {
                            ScalarAbi::IntU32 => Instruction::ConstU32(v as u32),
                            ScalarAbi::IntI32 => Instruction::ConstI32(v as i32),
                            ScalarAbi::IntU64 => Instruction::ConstU64(v as u64),
                            ScalarAbi::IntI64 => Instruction::ConstI64(v),
                            _ => unreachable!(),
                        };
                        new_consts.push((id, cinst));
                        *arg = id;
                    }
                }
            }
        }
        block.instructions.extend(new_consts);
    }

    // 4. For any remaining boxed-expecting use of a promoted param `p`, materialize Box*(p).
    let box_use = |r: &mut Register,
                   local_boxed: &mut HashMap<Register, Register>,
                   new_insts: &mut Vec<(Register, Instruction)>,
                   registers: &mut usize,
                   reg_types: &mut Vec<MirTy>| {
        if useful.contains(r) {
            let boxed = *local_boxed.entry(*r).or_insert_with(|| {
                let (boxed_ty, box_inst) = make_box_inst(abi, *r);
                let id = Register(*registers);
                *registers += 1;
                reg_types.push(boxed_ty);
                new_insts.push((id, box_inst));
                id
            });
            *r = boxed;
        }
    };

    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        let mut local_boxed: HashMap<Register, Register> = HashMap::new();
        let mut new_insts = Vec::with_capacity(block.instructions.len());
        let old_insts = std::mem::take(&mut block.instructions);
        for (dst, mut inst) in old_insts {
            let native_for_abi = matches!(
                (abi, &inst),
                (
                    ScalarAbi::RawF64,
                    Instruction::BoxF64(_)
                        | Instruction::BitcastF64ToU64(_)
                        | Instruction::F64ToF32(_)
                        | Instruction::FloatBinOp { .. }
                        | Instruction::FloatCmp { .. }
                        | Instruction::FloatUnaryOp { .. },
                ) | (
                    ScalarAbi::IntU32,
                    Instruction::U32ToSmallInt(_)
                        | Instruction::U32BinOp { .. }
                        | Instruction::U32WrapOp { .. }
                        | Instruction::U32BitUnary { .. },
                ) | (
                    ScalarAbi::IntI32,
                    Instruction::I32ToSmallInt(_)
                        | Instruction::I32BinOp { .. }
                        | Instruction::I32Neg(_),
                ) | (
                    ScalarAbi::IntU64,
                    Instruction::BoxU64(_)
                        | Instruction::U64ToI64(_)
                        | Instruction::U64ToSmallInt(_)
                        | Instruction::BitcastU64ToF64(_)
                        | Instruction::BitcastU32ToF32(_)
                        | Instruction::U64BinOp { .. }
                        | Instruction::U64WrapOp { .. }
                        | Instruction::U64BitUnary { .. },
                ) | (
                    ScalarAbi::IntI64,
                    Instruction::BoxI64(_)
                        | Instruction::I64ToU64(_)
                        | Instruction::I64ToSmallInt(_)
                        | Instruction::I64BinOp { .. }
                        | Instruction::I64Neg(_),
                )
            );
            if native_for_abi {
                new_insts.push((dst, inst));
                continue;
            }
            match &mut inst {
                Instruction::RuntimeCall { op, arguments } => {
                    let params = op.meta().params;
                    for (idx, arg) in arguments.iter_mut().enumerate() {
                        let expects_raw = match abi {
                            ScalarAbi::RawF64 => params.get(idx) == Some(&AbiTy::F64),
                            ScalarAbi::IntU64 | ScalarAbi::IntI64 => matches!(
                                (*op, idx),
                                (RuntimeOp::Raw64ArrayPush, 1)
                                    | (
                                        RuntimeOp::Raw64ArraySet | RuntimeOp::Raw64ArraySetProved,
                                        2
                                    )
                            ),
                            ScalarAbi::IntU32 | ScalarAbi::IntI32 | ScalarAbi::Value => false,
                        };
                        if !expects_raw {
                            box_use(
                                arg,
                                &mut local_boxed,
                                &mut new_insts,
                                &mut function.registers,
                                &mut function.reg_types,
                            );
                        }
                    }
                }
                _ => {
                    inst.remap_reads(|r| {
                        box_use(
                            r,
                            &mut local_boxed,
                            &mut new_insts,
                            &mut function.registers,
                            &mut function.reg_types,
                        );
                    });
                }
            }
            new_insts.push((dst, inst));
        }
        if let Some(term) = &mut block.terminator {
            match term {
                Terminator::Jump(target, args) => {
                    let params = target_params.get(target);
                    for (idx, arg) in args.iter_mut().enumerate() {
                        let param_is_raw = params
                            .and_then(|ps| ps.get(idx))
                            .is_some_and(|p| function.reg_types.get(p.0) == Some(&raw_ty));
                        if !param_is_raw {
                            box_use(
                                arg,
                                &mut local_boxed,
                                &mut new_insts,
                                &mut function.registers,
                                &mut function.reg_types,
                            );
                        }
                    }
                }
                Terminator::Invoke {
                    target: crate::Target::Runtime(op),
                    arguments,
                    ..
                } => {
                    let params = op.meta().params;
                    for (idx, arg) in arguments.iter_mut().enumerate() {
                        let expects_raw = match abi {
                            ScalarAbi::RawF64 => params.get(idx) == Some(&AbiTy::F64),
                            ScalarAbi::IntU64 | ScalarAbi::IntI64 => matches!(
                                (*op, idx),
                                (RuntimeOp::Raw64ArrayPush, 1)
                                    | (
                                        RuntimeOp::Raw64ArraySet | RuntimeOp::Raw64ArraySetProved,
                                        2
                                    )
                            ),
                            ScalarAbi::IntU32 | ScalarAbi::IntI32 | ScalarAbi::Value => false,
                        };
                        if !expects_raw {
                            box_use(
                                arg,
                                &mut local_boxed,
                                &mut new_insts,
                                &mut function.registers,
                                &mut function.reg_types,
                            );
                        }
                    }
                }
                Terminator::Return(arg) => {
                    if function.ret_abi != abi {
                        box_use(
                            arg,
                            &mut local_boxed,
                            &mut new_insts,
                            &mut function.registers,
                            &mut function.reg_types,
                        );
                    }
                }
                Terminator::Invoke {
                    target: crate::Target::Function(fid),
                    arguments,
                    ..
                } => {
                    let params = fn_param_abi.get(fid.0).map(Vec::as_slice).unwrap_or(&[]);
                    for (idx, arg) in arguments.iter_mut().enumerate() {
                        if params.get(idx).copied().unwrap_or(ScalarAbi::Value) != abi {
                            box_use(
                                arg,
                                &mut local_boxed,
                                &mut new_insts,
                                &mut function.registers,
                                &mut function.reg_types,
                            );
                        }
                    }
                }
                Terminator::Invoke {
                    target:
                        crate::Target::FunctionWithEnv {
                            function: fid,
                            environment,
                        },
                    arguments,
                    ..
                } => {
                    box_use(
                        environment,
                        &mut local_boxed,
                        &mut new_insts,
                        &mut function.registers,
                        &mut function.reg_types,
                    );
                    let params = fn_param_abi.get(fid.0).map(Vec::as_slice).unwrap_or(&[]);
                    for (idx, arg) in arguments.iter_mut().enumerate() {
                        if params.get(idx).copied().unwrap_or(ScalarAbi::Value) != abi {
                            box_use(
                                arg,
                                &mut local_boxed,
                                &mut new_insts,
                                &mut function.registers,
                                &mut function.reg_types,
                            );
                        }
                    }
                }
                _ => {
                    term.remap_reads(|r| {
                        box_use(
                            r,
                            &mut local_boxed,
                            &mut new_insts,
                            &mut function.registers,
                            &mut function.reg_types,
                        );
                    });
                }
            }
        }
        block.instructions = new_insts;
    }

    true
}

/// Removes any block parameter `p` of a Jump-targeted block `B` where every incoming edge
/// passes either the same register `r` or `p` itself (e.g. immutable `let` bindings carried
/// across `if`/`match`/`while`/`for` merge blocks).
fn eliminate_redundant_block_params(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut invoke_targets = BTreeSet::new();
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();

    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        match &block.terminator {
            Some(Terminator::Jump(target, args)) => {
                incoming.entry(*target).or_default().push(args.clone());
            }
            Some(Terminator::Invoke { normal, unwind, .. }) => {
                invoke_targets.insert(*normal);
                invoke_targets.insert(*unwind);
            }
            _ => {}
        }
    }

    let mut replacements: HashMap<Register, Register> = HashMap::new();
    let mut remove_indices: BTreeMap<BlockId, Vec<usize>> = BTreeMap::new();

    for &bid in &order {
        if bid == BlockId(0) || invoke_targets.contains(&bid) {
            continue;
        }
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        if block.params.is_empty() {
            continue;
        }
        let Some(edges) = incoming.get(&bid) else {
            continue;
        };
        if edges.is_empty() {
            continue;
        }
        let mut to_remove = Vec::new();
        for (idx, &param) in block.params.iter().enumerate() {
            let mut candidate: Option<Register> = None;
            let mut uniform = true;
            for edge in edges {
                let Some(&arg) = edge.get(idx) else {
                    uniform = false;
                    break;
                };
                if arg == param {
                    continue;
                }
                match candidate {
                    None => candidate = Some(arg),
                    Some(prev) if prev == arg => {}
                    Some(_) => {
                        uniform = false;
                        break;
                    }
                }
            }
            if uniform && let Some(replacement) = candidate {
                replacements.insert(param, replacement);
                to_remove.push(idx);
            }
        }
        if !to_remove.is_empty() {
            remove_indices.insert(bid, to_remove);
        }
    }

    if replacements.is_empty() {
        return false;
    }

    for (&bid, indices) in &remove_indices {
        if let Some(block) = function.blocks.get_mut(bid.0) {
            let remove_set: BTreeSet<usize> = indices.iter().copied().collect();
            let mut idx = 0usize;
            block.params.retain(|_| {
                let keep = !remove_set.contains(&idx);
                idx += 1;
                keep
            });
        }
    }

    for block in &mut function.blocks {
        if let Some(Terminator::Jump(target, args)) = &mut block.terminator
            && let Some(indices) = remove_indices.get(target)
        {
            let remove_set: BTreeSet<usize> = indices.iter().copied().collect();
            let mut idx = 0usize;
            args.retain(|_| {
                let keep = !remove_set.contains(&idx);
                idx += 1;
                keep
            });
        }
    }

    substitute_registers(function, &replacements);
    true
}

#[derive(Clone, Copy)]
enum ConstVal {
    SmallInt(i64),
    F64(u64),
    Bool(bool),
    Handle(u64),
}

fn fold_constants(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut constants: HashMap<Register, ConstVal> = HashMap::new();
    let mut changed = false;

    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        for (dst, inst) in &mut block.instructions {
            match inst {
                Instruction::ConstSmallInt(n) => {
                    constants.insert(*dst, ConstVal::SmallInt(*n));
                }
                Instruction::FloatConst(bits) => {
                    constants.insert(*dst, ConstVal::F64(*bits));
                }
                Instruction::FloatUnaryOp { op, value } => {
                    if let Some(ConstVal::F64(bits)) = constants.get(value).copied() {
                        let f = f64::from_bits(bits);
                        let res = match op {
                            FloatUnaryOp::Neg => -f,
                            FloatUnaryOp::Sqrt => f.sqrt(),
                            FloatUnaryOp::Floor => f.floor(),
                            FloatUnaryOp::Ceil => f.ceil(),
                            FloatUnaryOp::Trunc => f.trunc(),
                        };
                        let res_bits = res.to_bits();
                        *inst = Instruction::FloatConst(res_bits);
                        constants.insert(*dst, ConstVal::F64(res_bits));
                        changed = true;
                    }
                }
                Instruction::FloatBinOp { op, left, right } => {
                    if let (Some(ConstVal::F64(a)), Some(ConstVal::F64(b))) =
                        (constants.get(left).copied(), constants.get(right).copied())
                    {
                        let (fa, fb) = (f64::from_bits(a), f64::from_bits(b));
                        let res = match op {
                            FloatBinOp::Add => fa + fb,
                            FloatBinOp::Sub => fa - fb,
                            FloatBinOp::Mul => fa * fb,
                            FloatBinOp::Div => fa / fb,
                        };
                        let res_bits = res.to_bits();
                        *inst = Instruction::FloatConst(res_bits);
                        constants.insert(*dst, ConstVal::F64(res_bits));
                        changed = true;
                    }
                }
                Instruction::FloatCmp { op, left, right } => {
                    if let (Some(ConstVal::F64(a)), Some(ConstVal::F64(b))) =
                        (constants.get(left).copied(), constants.get(right).copied())
                    {
                        let (fa, fb) = (f64::from_bits(a), f64::from_bits(b));
                        let res = match op {
                            FloatCmpOp::Eq => fa == fb,
                            FloatCmpOp::Ne => fa != fb,
                            FloatCmpOp::Lt => fa < fb,
                            FloatCmpOp::Le => fa <= fb,
                            FloatCmpOp::Gt => fa > fb,
                            FloatCmpOp::Ge => fa >= fb,
                        };
                        *inst = Instruction::Handle(if res { TAG_TRUE } else { TAG_FALSE });
                        constants.insert(*dst, ConstVal::Bool(res));
                        changed = true;
                    }
                }
                Instruction::IntToF64(value) => {
                    if let Some(ConstVal::SmallInt(n)) = constants.get(value).copied() {
                        let bits = (n as f64).to_bits();
                        *inst = Instruction::FloatConst(bits);
                        constants.insert(*dst, ConstVal::F64(bits));
                        changed = true;
                    }
                }
                Instruction::Handle(TAG_TRUE) => {
                    constants.insert(*dst, ConstVal::Bool(true));
                }
                Instruction::Handle(TAG_FALSE) => {
                    constants.insert(*dst, ConstVal::Bool(false));
                }
                Instruction::Handle(raw) => {
                    constants.insert(*dst, ConstVal::Handle(*raw));
                }
                Instruction::EqConst { value, constant } => {
                    if let Some(ConstVal::Handle(raw)) = constants.get(value).copied() {
                        let matched = raw == *constant;
                        *inst = Instruction::Handle(if matched { TAG_TRUE } else { TAG_FALSE });
                        constants.insert(*dst, ConstVal::Bool(matched));
                        changed = true;
                    }
                }
                Instruction::BoolNot(src) => {
                    if let Some(ConstVal::Bool(b)) = constants.get(src).copied() {
                        let flipped = !b;
                        *inst = Instruction::Handle(if flipped { TAG_TRUE } else { TAG_FALSE });
                        constants.insert(*dst, ConstVal::Bool(flipped));
                        changed = true;
                    }
                }
                Instruction::IntUnaryOp { op, value } => {
                    if let Some(ConstVal::SmallInt(n)) = constants.get(value).copied() {
                        let folded = match op {
                            IntUnaryOp::BitNot => Some(!n),
                            IntUnaryOp::Neg => n
                                .checked_neg()
                                .filter(|&v| (SMALL_MIN..=SMALL_MAX).contains(&v)),
                        };
                        if let Some(res) = folded {
                            *inst = Instruction::ConstSmallInt(res);
                            if let Some(ty) = function.reg_types.get_mut(dst.0) {
                                *ty = super::MirTy::SmallInt;
                            }
                            constants.insert(*dst, ConstVal::SmallInt(res));
                            changed = true;
                        }
                    }
                }
                Instruction::IntBinOp { op, left, right } => {
                    if let (Some(ConstVal::SmallInt(a)), Some(ConstVal::SmallInt(b))) =
                        (constants.get(left).copied(), constants.get(right).copied())
                    {
                        match op {
                            IntBinOp::Eq
                            | IntBinOp::Ne
                            | IntBinOp::Lt
                            | IntBinOp::Le
                            | IntBinOp::Gt
                            | IntBinOp::Ge => {
                                let res = match op {
                                    IntBinOp::Eq => a == b,
                                    IntBinOp::Ne => a != b,
                                    IntBinOp::Lt => a < b,
                                    IntBinOp::Le => a <= b,
                                    IntBinOp::Gt => a > b,
                                    IntBinOp::Ge => a >= b,
                                    _ => false,
                                };
                                *inst = Instruction::Handle(if res { TAG_TRUE } else { TAG_FALSE });
                                constants.insert(*dst, ConstVal::Bool(res));
                                changed = true;
                            }
                            IntBinOp::Add
                            | IntBinOp::Sub
                            | IntBinOp::Mul
                            | IntBinOp::Div
                            | IntBinOp::Rem
                            | IntBinOp::BitAnd
                            | IntBinOp::BitOr
                            | IntBinOp::BitXor
                            | IntBinOp::Shl
                            | IntBinOp::Shr => {
                                let res = match op {
                                    IntBinOp::Add => a.checked_add(b),
                                    IntBinOp::Sub => a.checked_sub(b),
                                    IntBinOp::Mul => a.checked_mul(b),
                                    IntBinOp::Div if b != 0 => a.checked_div(b),
                                    IntBinOp::Rem if b != 0 => a.checked_rem(b),
                                    IntBinOp::BitAnd => Some(a & b),
                                    IntBinOp::BitOr => Some(a | b),
                                    IntBinOp::BitXor => Some(a ^ b),
                                    IntBinOp::Shl if (0..63).contains(&b) => {
                                        a.checked_mul(1_i64 << b)
                                    }
                                    IntBinOp::Shr if b >= 0 => Some(a >> b.min(63)),
                                    _ => None,
                                };
                                if let Some(val) =
                                    res.filter(|&v| (SMALL_MIN..=SMALL_MAX).contains(&v))
                                {
                                    *inst = Instruction::ConstSmallInt(val);
                                    if let Some(ty) = function.reg_types.get_mut(dst.0) {
                                        *ty = super::MirTy::SmallInt;
                                    }
                                    constants.insert(*dst, ConstVal::SmallInt(val));
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(Terminator::Branch { condition, yes, no }) = &block.terminator
            && let Some(ConstVal::Bool(b)) = constants.get(condition).copied()
        {
            let target = if b { *yes } else { *no };
            block.terminator = Some(Terminator::Jump(target, Vec::new()));
            changed = true;
        }
    }

    changed
}

pub(super) fn eliminate_dead_instructions(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut used = BTreeSet::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for (_, inst) in &block.instructions {
            inst.visit_reads(|reg| {
                used.insert(reg);
            });
        }
        if let Some(term) = &block.terminator {
            term.visit_reads(|reg| {
                used.insert(reg);
            });
        }
    }
    let mut removed = false;
    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        let before = block.instructions.len();
        block.instructions.retain(|(reg, inst)| {
            matches!(inst, Instruction::StackStore { .. })
                || matches!(inst, Instruction::RuntimeCall { op, .. } if !op.is_dce_safe())
                || used.contains(reg)
        });
        if block.instructions.len() != before {
            removed = true;
        }
    }
    removed
}

fn resolve_reg(map: &HashMap<Register, Register>, mut reg: Register) -> Register {
    let max_steps = map.len();
    let mut steps = 0;
    while let Some(&next) = map.get(&reg) {
        if next == reg || steps >= max_steps {
            break;
        }
        reg = next;
        steps += 1;
    }
    reg
}

fn substitute_registers(function: &mut Function, map: &HashMap<Register, Register>) {
    for block in &mut function.blocks {
        for (_, inst) in &mut block.instructions {
            inst.remap_reads(|reg| *reg = resolve_reg(map, *reg));
        }
        if let Some(term) = &mut block.terminator {
            term.remap_reads(|reg| *reg = resolve_reg(map, *reg));
        }
    }
}
