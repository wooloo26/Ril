use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{
    BlockId, FloatBinOp, FloatCmpOp, FloatUnaryOp, Function, FunctionId, Instruction, IntBinOp,
    IntUnaryOp, MirTy, Program, Register, Terminator,
};

use lang_abi::{
    ops::{AbiTy, MemEffect, RuntimeOp},
    value::{SMALL_INT_MAX as SMALL_MAX, SMALL_INT_MIN as SMALL_MIN, TAG_FALSE, TAG_TRUE},
};

/// Runs intra-procedural SSA optimizations on every function in `program`:
/// 1. Redundant block-parameter elimination (prunes immutable `let` locals threaded across CFGs)
/// 2. Constant folding & branch simplification (`ConstSmallInt`, `BoolNot`, constant `Branch`)
/// 3. Dead pure instruction elimination (including unused `Instruction::Evidence`)
pub(crate) fn optimize(program: &mut Program) {
    for function in &mut program.functions {
        optimize_function(function);
    }
}

/// Runs intra-procedural SSA optimizations only on the specified dirty `FunctionId`s.
pub(crate) fn optimize_functions(program: &mut Program, ids: &BTreeSet<FunctionId>) {
    for &id in ids {
        if let Some(function) = program.functions.get_mut(id.0) {
            optimize_function(function);
        }
    }
}

pub(crate) fn optimize_function(function: &mut Function) {
    for _ in 0..6 {
        let mut changed = false;
        changed |= eliminate_redundant_block_params(function);
        changed |= unbox_f64_roundtrips(function);
        changed |= unbox_f64_block_params(function);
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
    let mut changed = false;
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
            }
        }
    }
    changed
}

/// Cancels `UnboxF64(BoxF64(raw)) -> raw` across the function.
fn unbox_f64_roundtrips(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut boxed_from: HashMap<Register, Register> = HashMap::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            if let Instruction::BoxF64(raw) = inst {
                boxed_from.insert(dst, *raw);
            }
        }
    }
    if boxed_from.is_empty() {
        return false;
    }
    let mut replacements: HashMap<Register, Register> = HashMap::new();
    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            if let Instruction::UnboxF64(src) = inst
                && let Some(&raw) = boxed_from.get(src)
            {
                replacements.insert(dst, raw);
            }
        }
    }
    if replacements.is_empty() {
        return false;
    }
    substitute_registers(function, &replacements);
    // Remove cancelled UnboxF64 instructions so they do not keep BoxF64 alive.
    for &bid in &order {
        if let Some(block) = function.blocks.get_mut(bid.0) {
            block
                .instructions
                .retain(|(dst, _)| !replacements.contains_key(dst));
        }
    }
    true
}

/// Promotes Jump-only block parameters (such as `recur` f64 accumulators and `if`/`match`
/// f64 merge values) from boxed `Value` to unboxed `MirTy::RawF64` whenever all incoming
/// edges provide `BoxF64(raw)` or another promoted block parameter.
fn unbox_f64_block_params(function: &mut Function) -> bool {
    let order = function.rpo();
    let mut boxed_from: HashMap<Register, Register> = HashMap::new();
    let mut unbox_sources: BTreeSet<Register> = BTreeSet::new();
    let mut invoke_targets: BTreeSet<BlockId> = BTreeSet::new();
    let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();

    for &bid in &order {
        let Some(block) = function.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::BoxF64(raw) => {
                    boxed_from.insert(dst, *raw);
                }
                Instruction::UnboxF64(src) => {
                    unbox_sources.insert(*src);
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

    if boxed_from.is_empty() || unbox_sources.is_empty() {
        return false;
    }

    // Collect all Jump-only non-entry non-RawF64 block parameters.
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
            if function.reg_types.get(param.0) != Some(&MirTy::RawF64) {
                param_location.insert(param, (bid, idx));
                candidates.insert(param);
            }
        }
    }

    // Fixed-point pruning: every incoming arg to a candidate must be BoxF64(raw) or another candidate.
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
                edge.get(idx)
                    .is_some_and(|arg| boxed_from.contains_key(arg) || candidates.contains(arg))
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

    // Keep only candidates that actually feed an UnboxF64 (directly or through Jump chains).
    let mut useful: BTreeSet<Register> = candidates
        .iter()
        .copied()
        .filter(|p| unbox_sources.contains(p))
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
        if !grew {
            break;
        }
    }

    if useful.is_empty() {
        return false;
    }

    // 1. Mark promoted params as MirTy::RawF64.
    for &p in &useful {
        if let Some(ty) = function.reg_types.get_mut(p.0) {
            *ty = MirTy::RawF64;
        }
    }

    // 2. Cancel every UnboxF64(p) where p is now RawF64.
    let mut replacements: HashMap<Register, Register> = HashMap::new();
    for &bid in &order {
        if let Some(block) = function.blocks.get(bid.0) {
            for &(dst, ref inst) in &block.instructions {
                if let Instruction::UnboxF64(src) = inst
                    && useful.contains(src)
                {
                    replacements.insert(dst, *src);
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

    // 3. Rewrite incoming Jump args targeting promoted params: BoxF64(raw) -> raw.
    let target_params: HashMap<BlockId, Vec<Register>> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (BlockId(i), b.params.clone()))
        .collect();
    for &bid in &order {
        if let Some(block) = function.blocks.get_mut(bid.0)
            && let Some(Terminator::Jump(target, args)) = &mut block.terminator
            && let Some(params) = target_params.get(target)
        {
            for (arg, param) in args.iter_mut().zip(params) {
                if useful.contains(param)
                    && !useful.contains(arg)
                    && let Some(&raw) = boxed_from.get(arg)
                {
                    *arg = raw;
                }
            }
        }
    }

    // 4. For any remaining boxed-expecting use of a promoted param `p`, materialize BoxF64(p)
    // right before the use inside that block.
    for &bid in &order {
        let Some(block) = function.blocks.get_mut(bid.0) else {
            continue;
        };
        let mut local_boxed: HashMap<Register, Register> = HashMap::new();
        let mut new_insts = Vec::with_capacity(block.instructions.len());
        let old_insts = std::mem::take(&mut block.instructions);
        for (dst, mut inst) in old_insts {
            // Instructions that genuinely expect RawF64 operands do not need boxing.
            match &mut inst {
                Instruction::BoxF64(_)
                | Instruction::BitcastF64ToU64(_)
                | Instruction::FloatBinOp { .. }
                | Instruction::FloatCmp { .. }
                | Instruction::FloatUnaryOp { .. } => {}
                Instruction::RuntimeCall { op, arguments } => {
                    let params = op.meta().params;
                    for (idx, arg) in arguments.iter_mut().enumerate() {
                        let arg_is_raw_f64 = params.get(idx) == Some(&AbiTy::F64);
                        if !arg_is_raw_f64 && useful.contains(arg) {
                            let boxed = *local_boxed.entry(*arg).or_insert_with(|| {
                                let id = Register(function.registers);
                                function.registers += 1;
                                function.reg_types.push(MirTy::F64);
                                new_insts.push((id, Instruction::BoxF64(*arg)));
                                id
                            });
                            *arg = boxed;
                        }
                    }
                }
                _ => {
                    inst.remap_reads(|r| {
                        if useful.contains(r) {
                            let boxed = *local_boxed.entry(*r).or_insert_with(|| {
                                let id = Register(function.registers);
                                function.registers += 1;
                                function.reg_types.push(MirTy::F64);
                                new_insts.push((id, Instruction::BoxF64(*r)));
                                id
                            });
                            *r = boxed;
                        }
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
                            .is_some_and(|p| function.reg_types.get(p.0) == Some(&MirTy::RawF64));
                        if !param_is_raw && useful.contains(arg) {
                            let boxed = *local_boxed.entry(*arg).or_insert_with(|| {
                                let id = Register(function.registers);
                                function.registers += 1;
                                function.reg_types.push(MirTy::F64);
                                new_insts.push((id, Instruction::BoxF64(*arg)));
                                id
                            });
                            *arg = boxed;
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
                        let arg_is_raw_f64 = params.get(idx) == Some(&AbiTy::F64);
                        if !arg_is_raw_f64 && useful.contains(arg) {
                            let boxed = *local_boxed.entry(*arg).or_insert_with(|| {
                                let id = Register(function.registers);
                                function.registers += 1;
                                function.reg_types.push(MirTy::F64);
                                new_insts.push((id, Instruction::BoxF64(*arg)));
                                id
                            });
                            *arg = boxed;
                        }
                    }
                }
                _ => {
                    term.remap_reads(|r| {
                        if useful.contains(r) {
                            let boxed = *local_boxed.entry(*r).or_insert_with(|| {
                                let id = Register(function.registers);
                                function.registers += 1;
                                function.reg_types.push(MirTy::F64);
                                new_insts.push((id, Instruction::BoxF64(*r)));
                                id
                            });
                            *r = boxed;
                        }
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
    let mut steps = 0;
    while let Some(&next) = map.get(&reg) {
        if next == reg || steps > 64 {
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
