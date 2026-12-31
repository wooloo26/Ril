//! Interprocedural stack-promotion passes (M1 First Half — NO implicit recursive ADT regions):
//!
//! 1. **Win 1 (`scalarize_readonly_aggregate_params`, all 4 backends)**: Clones direct-only
//!    non-exported non-`sret` callees (including self-recursive helpers) whose formal parameter
//!    is only accessed via constant-indexed `RecordGet`/`RecordGetF64`/`Load` into a scalarized
//!    worker accepting unpacked scalar fields (`len <= 8`, `MAX_SPECS_PER_FN = 4`, arity `<= 16`),
//!    enabling intra-procedural SROA to eliminate the caller's aggregate allocation completely.
//! 2. **Win 2 (`inline_nonescaping_aggregate_helpers`, all 4 backends)**: Targeted mini-inlining
//!    (up to 2 callsites/caller, `blocks <= 60`) of direct non-recursive helpers that receive a
//!    local aggregate without escaping it, exposing `mut`/`ref` field updates to SROA.
//! 3. **Win 3b (`promote_nonescaping_scalar_composites`, Native + C11 only)**: Promotes remaining
//!    non-escaping, non-cyclic, strictly scalar-only (`ptr_mask == 0`) local aggregates
//!    (`1 <= len <= 64`) in non-`StrictArena` functions to `Instruction::StackCompositeInit`,
//!    guided by an interprocedural MIR escape + non-GC-store fixpoint.

use std::collections::{BTreeSet, HashMap, VecDeque};

use super::{
    Block, BlockId, Function, FunctionId, Instruction, MemPolicy, MirTy, Program, Register,
    RuntimeOp, ScalarAbi, StackCompositeKind, Target, Terminator,
    inline::{
        can_inline_across_policy, clone_function, find_recursive_functions,
        function_uses_environment, inline_callsite, is_root_fail_block,
    },
};

const MAX_SCALARIZE_LEN: usize = 8;
const MAX_SPECS_PER_FN: usize = 4;
const MAX_SCALARIZED_ARITY: usize = 16;
const MAX_SCALARIZE_CALLEE_BLOCKS: usize = 200;

const MAX_MINI_INLINE_BLOCKS: usize = 60;
const MAX_MINI_INLINE_CALLER_BLOCKS: usize = 800;
const MAX_MINI_INLINES_PER_CALLER: usize = 2;

fn alloc_reg(func: &mut Function, ty: MirTy) -> Register {
    let r = Register(func.registers);
    func.registers += 1;
    func.reg_types.push(ty);
    r
}

fn collect_consts(
    func: &Function,
) -> (
    HashMap<Register, usize>,
    HashMap<Register, u64>,
    HashMap<Register, Register>,
) {
    let mut const_int = HashMap::new();
    let mut const_u64 = HashMap::new();
    let mut bitcast_f64_src = HashMap::new();
    for block in &func.blocks {
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::ConstSmallInt(n) => {
                    if let Ok(u) = usize::try_from(*n) {
                        const_int.insert(dst, u);
                    }
                }
                Instruction::Integer(bytes) => {
                    if let Ok(s) = std::str::from_utf8(bytes)
                        && let Ok(u) = s.parse::<usize>()
                    {
                        const_int.insert(dst, u);
                    }
                }
                Instruction::RawU64(n) => {
                    const_u64.insert(dst, *n);
                }
                Instruction::BitcastF64ToU64(src) => {
                    bitcast_f64_src.insert(dst, *src);
                }
                _ => {}
            }
        }
    }
    (const_int, const_u64, bitcast_f64_src)
}

fn collect_address_taken(program: &Program) -> BTreeSet<FunctionId> {
    let mut taken = BTreeSet::new();
    taken.insert(program.entry);
    for exp in &program.exports {
        taken.insert(exp.function);
    }
    for intr in &program.interrupts {
        taken.insert(intr.function);
    }
    for func in &program.functions {
        for block in &func.blocks {
            for (_, inst) in &block.instructions {
                if let Instruction::FunctionAddress(fid) = inst {
                    taken.insert(*fid);
                }
            }
        }
    }
    taken
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum AggShape {
    Record { shape_id: u32, len: usize },
    Tuple { len: usize },
}

impl AggShape {
    const fn len(self) -> usize {
        match self {
            Self::Record { len, .. } | Self::Tuple { len } => len,
        }
    }
}

fn collect_local_aggregates(
    func: &Function,
    const_u64: &HashMap<Register, u64>,
    shapes: &[Vec<(String, bool)>],
) -> HashMap<Register, AggShape> {
    let mut map = HashMap::new();
    for bid in func.rpo() {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &block.instructions {
            match inst {
                Instruction::StackCompositeInit { kind, len, aux, .. } if *len > 0 => match kind {
                    StackCompositeKind::Record => {
                        if shapes.get(*aux as usize).is_some_and(|fs| fs.len() == *len) {
                            map.insert(
                                dst,
                                AggShape::Record {
                                    shape_id: *aux,
                                    len: *len,
                                },
                            );
                        }
                    }
                    StackCompositeKind::Tuple | StackCompositeKind::ScopedEnvironment(_) => {
                        map.insert(dst, AggShape::Tuple { len: *len });
                    }
                    StackCompositeKind::Tag => {}
                },
                Instruction::RuntimeCall { op, arguments } => match (*op, arguments.as_slice()) {
                    (
                        RuntimeOp::Record1
                        | RuntimeOp::Record2
                        | RuntimeOp::Record3
                        | RuntimeOp::Record4,
                        [shape_r, rest @ ..],
                    ) => {
                        if let Some(&sid) = const_u64.get(shape_r)
                            && let Ok(sid_u32) = u32::try_from(sid)
                            && shapes
                                .get(sid_u32 as usize)
                                .is_some_and(|fs| fs.len() == rest.len())
                        {
                            map.insert(
                                dst,
                                AggShape::Record {
                                    shape_id: sid_u32,
                                    len: rest.len(),
                                },
                            );
                        }
                    }
                    (RuntimeOp::RecordNew, [shape_r, len_r]) => {
                        if let (Some(&sid), Some(&len)) =
                            (const_u64.get(shape_r), const_u64.get(len_r))
                            && let (Ok(sid_u32), Ok(len_usize)) =
                                (u32::try_from(sid), usize::try_from(len))
                            && len_usize > 0
                            && shapes
                                .get(sid_u32 as usize)
                                .is_some_and(|fs| fs.len() == len_usize)
                        {
                            map.insert(
                                dst,
                                AggShape::Record {
                                    shape_id: sid_u32,
                                    len: len_usize,
                                },
                            );
                        }
                    }
                    (RuntimeOp::Tuple1, [_]) => {
                        map.insert(dst, AggShape::Tuple { len: 1 });
                    }
                    (RuntimeOp::Tuple2, [_, _]) => {
                        map.insert(dst, AggShape::Tuple { len: 2 });
                    }
                    (RuntimeOp::Tuple3, [_, _, _]) => {
                        map.insert(dst, AggShape::Tuple { len: 3 });
                    }
                    (RuntimeOp::Tuple4, [_, _, _, _]) => {
                        map.insert(dst, AggShape::Tuple { len: 4 });
                    }
                    (RuntimeOp::TupleNew, [len_r]) => {
                        if let Some(&len) = const_u64.get(len_r)
                            && let Ok(len_usize) = usize::try_from(len)
                            && len_usize > 0
                        {
                            map.insert(dst, AggShape::Tuple { len: len_usize });
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    map
}

#[derive(Clone, Debug)]
enum ReadonlyParamUsage {
    Record {
        /// `(slot, is_f64)` pairs read from this parameter.
        reads: Vec<(BlockId, usize, bool, BlockId, bool)>,
        self_calls: Vec<BlockId>,
    },
    Tuple {
        reads: Vec<(BlockId, usize, BlockId, bool)>,
        self_calls: Vec<BlockId>,
    },
}

fn analyze_readonly_param(
    func: &Function,
    fid: FunctionId,
    p_idx: usize,
) -> Option<ReadonlyParamUsage> {
    let entry = func.blocks.first()?;
    let param_reg = *entry.params.get(p_idx)?;
    if func.param_abi.get(p_idx) != Some(&ScalarAbi::Value) {
        return None;
    }
    let (const_int, const_u64, _) = collect_consts(func);

    let mut rec_reads = Vec::new();
    let mut tup_reads = Vec::new();
    let mut self_calls = Vec::new();

    for bid in func.rpo() {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (_, inst) in &block.instructions {
            let mut reads_p = false;
            inst.visit_reads(|r| {
                if r == param_reg {
                    reads_p = true;
                }
            });
            if reads_p {
                return None;
            }
        }
        let Some(term) = &block.terminator else {
            continue;
        };
        let mut reads_p = false;
        term.visit_reads(|r| {
            if r == param_reg {
                reads_p = true;
            }
        });
        if !reads_p {
            continue;
        }
        match term {
            Terminator::Invoke {
                target: Target::Runtime(op @ (RuntimeOp::RecordGet | RuntimeOp::RecordGetF64)),
                arguments,
                normal,
                cleanup: false,
                keep_result,
                ..
            } => {
                let [arg0, idx_r] = arguments.as_slice() else {
                    return None;
                };
                if *arg0 != param_reg || *idx_r == param_reg {
                    return None;
                }
                let &slot_u64 = const_u64.get(idx_r)?;
                let slot = usize::try_from(slot_u64).ok()?;
                rec_reads.push((
                    bid,
                    slot,
                    *op == RuntimeOp::RecordGetF64,
                    *normal,
                    *keep_result,
                ));
            }
            Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::Load),
                arguments,
                normal,
                cleanup: false,
                keep_result,
                ..
            } => {
                let [arg0, idx_r] = arguments.as_slice() else {
                    return None;
                };
                if *arg0 != param_reg || *idx_r == param_reg {
                    return None;
                }
                let &slot = const_int.get(idx_r)?;
                tup_reads.push((bid, slot, *normal, *keep_result));
            }
            Terminator::Invoke {
                target: Target::Function(cid),
                arguments,
                cleanup: false,
                ..
            } if *cid == fid
                && arguments.get(p_idx) == Some(&param_reg)
                && arguments
                    .iter()
                    .enumerate()
                    .all(|(i, &a)| i == p_idx || a != param_reg) =>
            {
                self_calls.push(bid);
            }
            _ => return None,
        }
    }

    match (!rec_reads.is_empty(), !tup_reads.is_empty()) {
        (true, false) => Some(ReadonlyParamUsage::Record {
            reads: rec_reads,
            self_calls,
        }),
        (false, true) => Some(ReadonlyParamUsage::Tuple {
            reads: tup_reads,
            self_calls,
        }),
        _ => None,
    }
}

fn shape_matches_usage(
    shape: AggShape,
    usage: &ReadonlyParamUsage,
    shapes: &[Vec<(String, bool)>],
) -> bool {
    if shape.len() == 0 || shape.len() > MAX_SCALARIZE_LEN {
        return false;
    }
    match (shape, usage) {
        (AggShape::Record { shape_id, len }, ReadonlyParamUsage::Record { reads, .. }) => {
            let Some(fields) = shapes.get(shape_id as usize) else {
                return false;
            };
            fields.len() == len
                && reads.iter().all(|&(_, slot, is_f64, _, _)| {
                    fields.get(slot).is_some_and(|&(_, f_f64)| f_f64 == is_f64)
                })
        }
        (AggShape::Tuple { len }, ReadonlyParamUsage::Tuple { reads, .. }) => {
            reads.iter().all(|&(_, slot, _, _)| slot < len)
        }
        _ => false,
    }
}

/// Win 1 (all 4 backends): scalarizes read-only aggregate parameters across direct calls
/// (including self-recursive helpers) by cloning a worker accepting unpacked scalar fields.
pub(super) fn scalarize_readonly_aggregate_params(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    let addr_taken = collect_address_taken(program);
    let shapes = program.record_shapes.clone();
    let orig_count = program.functions.len();

    // 1. Analyze eligible direct-only callees.
    let mut callee_usages: HashMap<(FunctionId, usize), ReadonlyParamUsage> = HashMap::new();
    for idx in 0..orig_count {
        let fid = FunctionId(idx);
        if addr_taken.contains(&fid) {
            continue;
        }
        let Some(func) = program.functions.get(idx) else {
            continue;
        };
        if func.sret_bytes > 0
            || func.arity == 0
            || func.arity > 8
            || func.blocks.len() < 2
            || func.blocks.len() > MAX_SCALARIZE_CALLEE_BLOCKS
            || function_uses_environment(func)
        {
            continue;
        }
        for p_idx in 0..func.arity {
            if let Some(usage) = analyze_readonly_param(func, fid, p_idx) {
                callee_usages.insert((fid, p_idx), usage);
            }
        }
    }
    if callee_usages.is_empty() {
        return dirty;
    }

    // 2. Find direct callsites passing a locally constructed matching aggregate.
    struct CallRewrite {
        caller_id: FunctionId,
        call_block: BlockId,
        callee_id: FunctionId,
        p_idx: usize,
        shape: AggShape,
        arg_reg: Register,
        arguments: Vec<Register>,
        normal: BlockId,
        unwind: BlockId,
        keep_result: bool,
    }

    let mut rewrites = Vec::new();
    for caller_idx in 0..orig_count {
        let caller_id = FunctionId(caller_idx);
        let Some(caller) = program.functions.get(caller_idx) else {
            continue;
        };
        let (_, const_u64, _) = collect_consts(caller);
        let local_aggs = collect_local_aggregates(caller, &const_u64, &shapes);
        if local_aggs.is_empty() {
            continue;
        }
        for bid in caller.rpo() {
            let Some(block) = caller.blocks.get(bid.0) else {
                continue;
            };
            let Some(Terminator::Invoke {
                target: Target::Function(callee_id),
                arguments,
                normal,
                unwind,
                cleanup: false,
                keep_result,
            }) = &block.terminator
            else {
                continue;
            };
            if *callee_id == caller_id {
                continue;
            }
            let Some(callee) = program.functions.get(callee_id.0) else {
                continue;
            };
            if callee.arity != arguments.len() {
                continue;
            }
            for (p_idx, &arg_reg) in arguments.iter().enumerate() {
                let Some(&shape) = local_aggs.get(&arg_reg) else {
                    continue;
                };
                if callee.arity - 1 + shape.len() > MAX_SCALARIZED_ARITY {
                    continue;
                }
                if let Some(usage) = callee_usages.get(&(*callee_id, p_idx))
                    && shape_matches_usage(shape, usage, &shapes)
                {
                    rewrites.push(CallRewrite {
                        caller_id,
                        call_block: bid,
                        callee_id: *callee_id,
                        p_idx,
                        shape,
                        arg_reg,
                        arguments: arguments.clone(),
                        normal: *normal,
                        unwind: *unwind,
                        keep_result: *keep_result,
                    });
                    break;
                }
            }
        }
    }
    if rewrites.is_empty() {
        return dirty;
    }

    // 3. Create deduplicated scalarized worker clones (capped per callee) and rewrite callsites.
    let mut specs_per_callee: HashMap<FunctionId, usize> = HashMap::new();
    let mut worker_cache: HashMap<(FunctionId, usize, AggShape), FunctionId> = HashMap::new();

    for rw in rewrites {
        let key = (rw.callee_id, rw.p_idx, rw.shape);
        let worker_id = if let Some(&existing) = worker_cache.get(&key) {
            existing
        } else {
            let count = specs_per_callee.entry(rw.callee_id).or_insert(0);
            if *count >= MAX_SPECS_PER_FN {
                continue;
            }
            let Some(usage) = callee_usages.get(&(rw.callee_id, rw.p_idx)) else {
                continue;
            };
            let Some(orig) = program.functions.get(rw.callee_id.0) else {
                continue;
            };
            let new_fid = FunctionId(program.functions.len());
            let mut worker = clone_function(orig);
            worker.name = format!("{}_sroa_p{}_{}", worker.name, rw.p_idx, new_fid.0);
            worker.symbol = format!("{}_sroa_p{}_{}", worker.symbol, rw.p_idx, new_fid.0);

            let field_tys: Vec<(MirTy, ScalarAbi)> = match rw.shape {
                AggShape::Record { shape_id, .. } => shapes
                    .get(shape_id as usize)
                    .map(|fs| {
                        fs.iter()
                            .map(|&(_, is_f64)| {
                                if is_f64 {
                                    (MirTy::RawF64, ScalarAbi::RawF64)
                                } else {
                                    (MirTy::Any, ScalarAbi::Value)
                                }
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
                AggShape::Tuple { len } => vec![(MirTy::Any, ScalarAbi::Value); len],
            };
            let mut field_regs = Vec::with_capacity(field_tys.len());
            let mut field_abis = Vec::with_capacity(field_tys.len());
            for (ty, abi) in field_tys {
                field_regs.push(alloc_reg(&mut worker, ty));
                field_abis.push(abi);
            }
            if let Some(entry) = worker.blocks.first_mut() {
                entry
                    .params
                    .splice(rw.p_idx..=rw.p_idx, field_regs.iter().copied());
            }
            worker
                .param_abi
                .splice(rw.p_idx..=rw.p_idx, field_abis.iter().copied());
            worker.arity = worker.param_abi.len();

            match usage {
                ReadonlyParamUsage::Record { reads, self_calls } => {
                    for &(bid, slot, _, normal, keep_result) in reads {
                        if let Some(&freg) = field_regs.get(slot) {
                            let takes = keep_result
                                && worker
                                    .blocks
                                    .get(normal.0)
                                    .is_some_and(|b| !b.params.is_empty());
                            if let Some(blk) = worker.blocks.get_mut(bid.0) {
                                blk.terminator = Some(Terminator::Jump(
                                    normal,
                                    if takes { vec![freg] } else { Vec::new() },
                                ));
                            }
                        }
                    }
                    for &bid in self_calls {
                        if let Some(blk) = worker.blocks.get_mut(bid.0)
                            && let Some(Terminator::Invoke {
                                target, arguments, ..
                            }) = &mut blk.terminator
                        {
                            *target = Target::Function(new_fid);
                            arguments.splice(rw.p_idx..=rw.p_idx, field_regs.iter().copied());
                        }
                    }
                }
                ReadonlyParamUsage::Tuple { reads, self_calls } => {
                    for &(bid, slot, normal, keep_result) in reads {
                        if let Some(&freg) = field_regs.get(slot) {
                            let takes = keep_result
                                && worker
                                    .blocks
                                    .get(normal.0)
                                    .is_some_and(|b| !b.params.is_empty());
                            if let Some(blk) = worker.blocks.get_mut(bid.0) {
                                blk.terminator = Some(Terminator::Jump(
                                    normal,
                                    if takes { vec![freg] } else { Vec::new() },
                                ));
                            }
                        }
                    }
                    for &bid in self_calls {
                        if let Some(blk) = worker.blocks.get_mut(bid.0)
                            && let Some(Terminator::Invoke {
                                target, arguments, ..
                            }) = &mut blk.terminator
                        {
                            *target = Target::Function(new_fid);
                            arguments.splice(rw.p_idx..=rw.p_idx, field_regs.iter().copied());
                        }
                    }
                }
            }

            program.functions.push(worker);
            *count += 1;
            worker_cache.insert(key, new_fid);
            dirty.insert(new_fid);
            new_fid
        };

        // Rewrite caller callsite: extract scalar fields from `rw.arg_reg`, then call `worker_id`.
        let Some(caller) = program.functions.get_mut(rw.caller_id.0) else {
            continue;
        };
        let mut cur_bid = rw.call_block;
        let mut extracted = Vec::with_capacity(rw.shape.len());
        match rw.shape {
            AggShape::Record { shape_id, .. } => {
                let Some(fields) = shapes.get(shape_id as usize) else {
                    continue;
                };
                for (slot, &(_, is_f64)) in fields.iter().enumerate() {
                    let idx_r = alloc_reg(caller, MirTy::RawU64);
                    let val_r = alloc_reg(caller, if is_f64 { MirTy::RawF64 } else { MirTy::Any });
                    let next_bid = BlockId(caller.blocks.len());
                    caller.blocks.push(Block {
                        params: vec![val_r],
                        instructions: Vec::new(),
                        terminator: None,
                        source_loc: None,
                    });
                    if let Some(blk) = caller.blocks.get_mut(cur_bid.0) {
                        blk.instructions
                            .push((idx_r, Instruction::RawU64(slot as u64)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(if is_f64 {
                                RuntimeOp::RecordGetF64
                            } else {
                                RuntimeOp::RecordGet
                            }),
                            arguments: vec![rw.arg_reg, idx_r],
                            normal: next_bid,
                            unwind: rw.unwind,
                            cleanup: false,
                            keep_result: true,
                        });
                    }
                    extracted.push(val_r);
                    cur_bid = next_bid;
                }
            }
            AggShape::Tuple { len } => {
                for slot in 0..len {
                    let idx_r = alloc_reg(caller, MirTy::SmallInt);
                    let val_r = alloc_reg(caller, MirTy::Any);
                    let next_bid = BlockId(caller.blocks.len());
                    caller.blocks.push(Block {
                        params: vec![val_r],
                        instructions: Vec::new(),
                        terminator: None,
                        source_loc: None,
                    });
                    if let Some(blk) = caller.blocks.get_mut(cur_bid.0) {
                        blk.instructions
                            .push((idx_r, Instruction::ConstSmallInt(slot as i64)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(RuntimeOp::Load),
                            arguments: vec![rw.arg_reg, idx_r],
                            normal: next_bid,
                            unwind: rw.unwind,
                            cleanup: false,
                            keep_result: true,
                        });
                    }
                    extracted.push(val_r);
                    cur_bid = next_bid;
                }
            }
        }
        let mut new_args = rw.arguments;
        new_args.splice(rw.p_idx..=rw.p_idx, extracted);
        if let Some(blk) = caller.blocks.get_mut(cur_bid.0) {
            blk.terminator = Some(Terminator::Invoke {
                target: Target::Function(worker_id),
                arguments: new_args,
                normal: rw.normal,
                unwind: rw.unwind,
                cleanup: false,
                keep_result: rw.keep_result,
            });
        }
        dirty.insert(rw.caller_id);
    }

    dirty
}

/// Checks conservatively whether formal parameter `p_idx` of `func` never escapes `func`
/// (only used as `arg[0]` of direct aggregate read/write runtime ops, never returned, stored,
/// or passed to any call).
fn param_strictly_local_in_callee(func: &Function, p_idx: usize) -> bool {
    let Some(param_reg) = func
        .blocks
        .first()
        .and_then(|b| b.params.get(p_idx))
        .copied()
    else {
        return false;
    };
    let mut regs = BTreeSet::new();
    regs.insert(param_reg);
    let mut changed = true;
    while changed {
        changed = false;
        for bid in func.rpo() {
            if let Some(Terminator::Jump(target, args)) =
                func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref())
                && let Some(tblk) = func.blocks.get(target.0)
            {
                for (&arg, &param) in args.iter().zip(&tblk.params) {
                    if regs.contains(&arg) && regs.insert(param) {
                        changed = true;
                    }
                }
            }
        }
    }
    for bid in func.rpo() {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (_, inst) in &block.instructions {
            let mut reads = false;
            inst.visit_reads(|r| {
                if regs.contains(&r) {
                    reads = true;
                }
            });
            if !reads {
                continue;
            }
            let ok = match inst {
                Instruction::EqConst { .. } => true,
                Instruction::RuntimeCall {
                    op:
                        RuntimeOp::IsTagId
                        | RuntimeOp::ArrayGetProved
                        | RuntimeOp::ArraySetProved
                        | RuntimeOp::F64ArrayGetProved
                        | RuntimeOp::F64ArraySetProved
                        | RuntimeOp::Raw64ArrayGetProved
                        | RuntimeOp::Raw64ArraySetProved,
                    arguments,
                } => {
                    arguments.first().is_some_and(|r| regs.contains(r))
                        && arguments.iter().skip(1).all(|r| !regs.contains(r))
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        if let Some(term) = &block.terminator {
            let mut reads = false;
            term.visit_reads(|r| {
                if regs.contains(&r) {
                    reads = true;
                }
            });
            if !reads {
                continue;
            }
            let ok = match term {
                Terminator::Jump(_, _) => true,
                Terminator::Invoke {
                    target:
                        Target::Runtime(
                            RuntimeOp::RecordGet
                            | RuntimeOp::RecordGetF64
                            | RuntimeOp::RecordSet
                            | RuntimeOp::RecordSetF64
                            | RuntimeOp::Load
                            | RuntimeOp::Store
                            | RuntimeOp::Len
                            | RuntimeOp::ArrayGet
                            | RuntimeOp::ArraySet
                            | RuntimeOp::Append,
                        ),
                    arguments,
                    cleanup: false,
                    ..
                } => {
                    arguments.first().is_some_and(|r| regs.contains(r))
                        && arguments.iter().skip(1).all(|r| !regs.contains(r))
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

/// Win 2 (all 4 backends): targeted mini-inlining of up to 2 direct non-recursive helpers per
/// caller when passing a locally constructed aggregate into a non-escaping formal parameter,
/// allowing intra-procedural SROA to eliminate the caller's aggregate allocation.
pub(super) fn inline_nonescaping_aggregate_helpers(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    let recursive = find_recursive_functions(program);
    let shapes = program.record_shapes.clone();
    let fn_count = program.functions.len();

    let mut non_escaping: HashMap<(FunctionId, usize), bool> = HashMap::new();
    for idx in 0..fn_count {
        let fid = FunctionId(idx);
        if recursive.contains(&fid) {
            continue;
        }
        let Some(callee) = program.functions.get(idx) else {
            continue;
        };
        if callee.sret_bytes > 0
            || callee.blocks.len() < 2
            || callee.blocks.len() > MAX_MINI_INLINE_BLOCKS
            || !is_root_fail_block(callee)
            || function_uses_environment(callee)
        {
            continue;
        }
        for p_idx in 0..callee.arity {
            if param_strictly_local_in_callee(callee, p_idx) {
                non_escaping.insert((fid, p_idx), true);
            }
        }
    }
    if non_escaping.is_empty() {
        return dirty;
    }

    for caller_idx in 0..fn_count {
        let caller_id = FunctionId(caller_idx);
        let mut inlined_count = 0usize;
        while inlined_count < MAX_MINI_INLINES_PER_CALLER {
            let site = {
                let Some(caller) = program.functions.get(caller_idx) else {
                    break;
                };
                let (_, const_u64, _) = collect_consts(caller);
                let mut local_aggs: BTreeSet<Register> =
                    collect_local_aggregates(caller, &const_u64, &shapes)
                        .into_keys()
                        .collect();
                for bid in caller.rpo() {
                    if let Some(blk) = caller.blocks.get(bid.0) {
                        for &(dst, ref inst) in &blk.instructions {
                            if matches!(
                                inst,
                                Instruction::RuntimeCall {
                                    op: RuntimeOp::ArrayNew
                                        | RuntimeOp::Tag1
                                        | RuntimeOp::Tag2
                                        | RuntimeOp::Tag3
                                        | RuntimeOp::Tag4
                                        | RuntimeOp::TagNNew,
                                    ..
                                }
                            ) {
                                local_aggs.insert(dst);
                            }
                        }
                    }
                }
                if local_aggs.is_empty() {
                    break;
                }
                let mut found = None;
                for bid in caller.rpo() {
                    let Some(blk) = caller.blocks.get(bid.0) else {
                        continue;
                    };
                    let Some(Terminator::Invoke {
                        target: Target::Function(callee_id),
                        arguments,
                        normal,
                        unwind,
                        cleanup: false,
                        ..
                    }) = &blk.terminator
                    else {
                        continue;
                    };
                    if *callee_id == caller_id || recursive.contains(callee_id) {
                        continue;
                    }
                    let Some(callee) = program.functions.get(callee_id.0) else {
                        continue;
                    };
                    if callee.arity != arguments.len()
                        || caller.blocks.len() + callee.blocks.len() > MAX_MINI_INLINE_CALLER_BLOCKS
                        || !can_inline_across_policy(caller, callee)
                        || !caller
                            .blocks
                            .get(normal.0)
                            .is_some_and(|nb| nb.params.len() <= 1)
                    {
                        continue;
                    }
                    let passes_local_nonescaping = arguments.iter().enumerate().any(|(i, arg)| {
                        local_aggs.contains(arg)
                            && non_escaping.get(&(*callee_id, i)).copied().unwrap_or(false)
                    });
                    if passes_local_nonescaping {
                        found = Some((bid, *callee_id, arguments.clone(), *normal, *unwind));
                        break;
                    }
                }
                found
            };
            let Some((call_block, callee_id, arguments, normal, unwind)) = site else {
                break;
            };
            let Some(callee_snapshot) = program.functions.get(callee_id.0).map(clone_function)
            else {
                break;
            };
            let Some(caller_mut) = program.functions.get_mut(caller_idx) else {
                break;
            };
            inline_callsite(
                caller_mut,
                call_block,
                &callee_snapshot,
                None,
                arguments,
                normal,
                unwind,
                false,
            );
            inlined_count += 1;
            dirty.insert(caller_id);
        }
    }

    dirty
}

/// Computes greatest-fixpoint interprocedural safety: `(fid, p_idx)` is `true` iff `func` is
/// non-`StrictArena`, `sret_bytes == 0`, and formal parameter `p_idx` is only read, mutated with
/// non-GC scalar values, or passed to direct callees whose target param is also safe.
fn compute_stack_scalar_composite_safe_params(program: &Program) -> Vec<Vec<bool>> {
    let n = program.functions.len();
    let mut safe: Vec<Vec<bool>> = program
        .functions
        .iter()
        .map(|f| {
            let ok_fn = f.mem_policy != MemPolicy::StrictArena && f.sret_bytes == 0;
            vec![ok_fn; f.arity]
        })
        .collect();

    // Precompute SSA alias sets for each `(fid, p_idx)`.
    let mut alias_sets: Vec<Vec<BTreeSet<Register>>> = Vec::with_capacity(n);
    for func in &program.functions {
        let mut per_param = Vec::with_capacity(func.arity);
        let order = func.rpo();
        for p_idx in 0..func.arity {
            let mut set = BTreeSet::new();
            if let Some(&p_reg) = func.blocks.first().and_then(|b| b.params.get(p_idx)) {
                set.insert(p_reg);
                let mut grew = true;
                while grew {
                    grew = false;
                    for &bid in &order {
                        if let Some(Terminator::Jump(target, args)) =
                            func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref())
                            && let Some(tblk) = func.blocks.get(target.0)
                        {
                            for (&arg, &param) in args.iter().zip(&tblk.params) {
                                if set.contains(&arg) && set.insert(param) {
                                    grew = true;
                                }
                            }
                        }
                    }
                }
            }
            per_param.push(set);
        }
        alias_sets.push(per_param);
    }

    let reg_is_scalar = |func: &Function, r: Register| -> bool {
        !func
            .reg_types
            .get(r.0)
            .copied()
            .unwrap_or(MirTy::Any)
            .is_gc_managed()
    };

    for _ in 0..n.min(16).saturating_add(2) {
        let mut changed = false;
        for fid in 0..n {
            let Some(func) = program.functions.get(fid) else {
                continue;
            };
            let order = func.rpo();
            for p_idx in 0..func.arity {
                if !safe
                    .get(fid)
                    .and_then(|v| v.get(p_idx))
                    .copied()
                    .unwrap_or(false)
                {
                    continue;
                }
                let Some(regs) = alias_sets.get(fid).and_then(|v| v.get(p_idx)) else {
                    continue;
                };
                let mut ok = true;
                'blocks: for &bid in &order {
                    let Some(blk) = func.blocks.get(bid.0) else {
                        continue;
                    };
                    for (_, inst) in &blk.instructions {
                        let mut reads = false;
                        inst.visit_reads(|r| {
                            if regs.contains(&r) {
                                reads = true;
                            }
                        });
                        if !reads {
                            continue;
                        }
                        let inst_ok = match inst {
                            Instruction::EqConst { .. } => true,
                            Instruction::RuntimeCall {
                                op: RuntimeOp::IsTagId,
                                arguments,
                            } => {
                                arguments.first().is_some_and(|r| regs.contains(r))
                                    && arguments.iter().skip(1).all(|r| !regs.contains(r))
                            }
                            _ => false,
                        };
                        if !inst_ok {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    let Some(term) = &blk.terminator else {
                        continue;
                    };
                    let mut reads = false;
                    term.visit_reads(|r| {
                        if regs.contains(&r) {
                            reads = true;
                        }
                    });
                    if !reads {
                        continue;
                    }
                    let term_ok = match term {
                        Terminator::Jump(_, _) => true,
                        Terminator::Invoke {
                            target:
                                Target::Runtime(
                                    RuntimeOp::RecordGet
                                    | RuntimeOp::RecordGetF64
                                    | RuntimeOp::Load,
                                ),
                            arguments,
                            cleanup: false,
                            ..
                        } => {
                            arguments.first().is_some_and(|r| regs.contains(r))
                                && arguments.iter().skip(1).all(|r| !regs.contains(r))
                        }
                        Terminator::Invoke {
                            target:
                                Target::Runtime(
                                    RuntimeOp::RecordSet
                                    | RuntimeOp::RecordSetF64
                                    | RuntimeOp::Store,
                                ),
                            arguments,
                            cleanup: false,
                            ..
                        } => {
                            if let [base, idx, val] = arguments.as_slice() {
                                regs.contains(base)
                                    && !regs.contains(idx)
                                    && !regs.contains(val)
                                    && reg_is_scalar(func, *val)
                            } else {
                                false
                            }
                        }
                        Terminator::Invoke {
                            target: Target::Function(cid),
                            arguments,
                            cleanup: false,
                            ..
                        } => arguments.iter().enumerate().all(|(i, arg)| {
                            !regs.contains(arg)
                                || safe
                                    .get(cid.0)
                                    .and_then(|v| v.get(i))
                                    .copied()
                                    .unwrap_or(false)
                        }),
                        _ => false,
                    };
                    if !term_ok {
                        ok = false;
                        break 'blocks;
                    }
                }
                if !ok && let Some(slot) = safe.get_mut(fid).and_then(|v| v.get_mut(p_idx)) {
                    *slot = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    safe
}

fn block_in_cfg_cycle(func: &Function, start: BlockId) -> bool {
    let mut visited = BTreeSet::new();
    let mut q = VecDeque::new();
    if let Some(term) = func.blocks.get(start.0).and_then(|b| b.terminator.as_ref()) {
        for s in term.successors() {
            if s == start {
                return true;
            }
            if visited.insert(s) {
                q.push_back(s);
            }
        }
    }
    while let Some(cur) = q.pop_front() {
        if let Some(term) = func.blocks.get(cur.0).and_then(|b| b.terminator.as_ref()) {
            for s in term.successors() {
                if s == start {
                    return true;
                }
                if visited.insert(s) {
                    q.push_back(s);
                }
            }
        }
    }
    false
}

/// Win 3b (Native + C11 ONLY): promotes remaining non-escaping, non-cyclic, scalar-only
/// (`ptr_mask == 0`, `1 <= len <= 64`) local aggregates in non-`StrictArena` functions to
/// `Instruction::StackCompositeInit`, using `safe_params` to allow passing them to non-escaping
/// direct callees without heap allocation or GC rooting.
pub(super) fn promote_nonescaping_scalar_composites(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    let safe_params = compute_stack_scalar_composite_safe_params(program);
    let shapes = program.record_shapes.clone();

    for (fn_idx, func) in program.functions.iter_mut().enumerate() {
        if func.mem_policy == MemPolicy::StrictArena || func.sret_bytes > 0 {
            continue;
        }
        if promote_scalar_composites_in_fn(func, &safe_params, &shapes) {
            dirty.insert(FunctionId(fn_idx));
        }
    }
    dirty
}

fn promote_scalar_composites_in_fn(
    func: &mut Function,
    safe_params: &[Vec<bool>],
    shapes: &[Vec<(String, bool)>],
) -> bool {
    let mut any_changed = false;
    for _ in 0..8 {
        if !promote_one_scalar_composite(func, safe_params, shapes) {
            break;
        }
        any_changed = true;
    }
    any_changed
}

fn promote_one_scalar_composite(
    func: &mut Function,
    safe_params: &[Vec<bool>],
    shapes: &[Vec<(String, bool)>],
) -> bool {
    let order = func.rpo();
    let (entry_depths, entry_unwinds) = crate::domains::compute_arena_depths(func);
    let (_, const_u64, bitcast_f64_src) = collect_consts(func);

    let reg_is_scalar = |r: Register| -> bool {
        !func
            .reg_types
            .get(r.0)
            .copied()
            .unwrap_or(MirTy::Any)
            .is_gc_managed()
    };

    struct PromoCand {
        alloc_block: BlockId,
        inst_idx: usize,
        alloc_reg: Register,
        kind: StackCompositeKind,
        len: usize,
        aux: u32,
        /// Initial field writes needed after replacing `Record1..4`/`Tuple1..4`/`Tag1..4` with
        /// `StackCompositeInit`: `(slot, val_reg, is_f64)`. Empty for `*New` ops (already stored).
        init_writes: Vec<(usize, Register, bool)>,
    }

    let mut candidate: Option<PromoCand> = None;

    'search: for &bid in &order {
        if entry_depths.get(&bid).copied().unwrap_or(0) > 0 {
            continue;
        }
        if block_in_cfg_cycle(func, bid) {
            continue;
        }
        let Some(blk) = func.blocks.get(bid.0) else {
            continue;
        };
        for (inst_idx, &(dst, ref inst)) in blk.instructions.iter().enumerate() {
            let Instruction::RuntimeCall { op, arguments } = inst else {
                continue;
            };
            let parsed = match (*op, arguments.as_slice()) {
                (
                    RuntimeOp::Record1
                    | RuntimeOp::Record2
                    | RuntimeOp::Record3
                    | RuntimeOp::Record4,
                    [shape_r, rest @ ..],
                ) => {
                    let Some(&sid) = const_u64.get(shape_r) else {
                        continue;
                    };
                    let Ok(sid_u32) = u32::try_from(sid) else {
                        continue;
                    };
                    let Some(fields) = shapes.get(sid_u32 as usize) else {
                        continue;
                    };
                    if fields.len() != rest.len() || rest.is_empty() || rest.len() > 64 {
                        continue;
                    }
                    let mut writes = Vec::with_capacity(rest.len());
                    let mut all_scalar = true;
                    for (slot, (&val, &(_, is_f64))) in rest.iter().zip(fields.iter()).enumerate() {
                        if is_f64 {
                            if let Some(&raw_f64) = bitcast_f64_src.get(&val) {
                                writes.push((slot, raw_f64, true));
                            } else {
                                all_scalar = false;
                                break;
                            }
                        } else if reg_is_scalar(val) {
                            writes.push((slot, val, false));
                        } else {
                            all_scalar = false;
                            break;
                        }
                    }
                    if !all_scalar {
                        continue;
                    }
                    (StackCompositeKind::Record, rest.len(), sid_u32, writes)
                }
                (RuntimeOp::RecordNew, [shape_r, len_r]) => {
                    let (Some(&sid), Some(&len)) = (const_u64.get(shape_r), const_u64.get(len_r))
                    else {
                        continue;
                    };
                    let (Ok(sid_u32), Ok(len_usize)) = (u32::try_from(sid), usize::try_from(len))
                    else {
                        continue;
                    };
                    if len_usize == 0
                        || len_usize > 64
                        || !shapes
                            .get(sid_u32 as usize)
                            .is_some_and(|fs| fs.len() == len_usize)
                    {
                        continue;
                    }
                    (StackCompositeKind::Record, len_usize, sid_u32, Vec::new())
                }
                (
                    RuntimeOp::Tuple1 | RuntimeOp::Tuple2 | RuntimeOp::Tuple3 | RuntimeOp::Tuple4,
                    vals,
                ) => {
                    if vals.is_empty() || !vals.iter().all(|&v| reg_is_scalar(v)) {
                        continue;
                    }
                    let writes = vals
                        .iter()
                        .enumerate()
                        .map(|(i, &v)| (i, v, false))
                        .collect();
                    (StackCompositeKind::Tuple, vals.len(), 0, writes)
                }
                (RuntimeOp::TupleNew, [len_r]) => {
                    let Some(&len) = const_u64.get(len_r) else {
                        continue;
                    };
                    let Ok(len_usize) = usize::try_from(len) else {
                        continue;
                    };
                    if len_usize == 0 || len_usize > 64 {
                        continue;
                    }
                    (StackCompositeKind::Tuple, len_usize, 0, Vec::new())
                }
                (RuntimeOp::Tag1 | RuntimeOp::Tag2 | RuntimeOp::Tag3 | RuntimeOp::Tag4, args) => {
                    let Some((tag_r, vals)) = args.split_first() else {
                        continue;
                    };
                    let Some(&tid) = const_u64.get(tag_r) else {
                        continue;
                    };
                    let Ok(tid_u32) = u32::try_from(tid) else {
                        continue;
                    };
                    if vals.is_empty() || !vals.iter().all(|&v| reg_is_scalar(v)) {
                        continue;
                    }
                    let writes = vals
                        .iter()
                        .enumerate()
                        .map(|(i, &v)| (i, v, false))
                        .collect();
                    (StackCompositeKind::Tag, vals.len(), tid_u32, writes)
                }
                (RuntimeOp::TagNNew, [tag_r, len_r]) => {
                    let (Some(&tid), Some(&len)) = (const_u64.get(tag_r), const_u64.get(len_r))
                    else {
                        continue;
                    };
                    let (Ok(tid_u32), Ok(len_usize)) = (u32::try_from(tid), usize::try_from(len))
                    else {
                        continue;
                    };
                    if len_usize == 0 || len_usize > 64 {
                        continue;
                    }
                    (StackCompositeKind::Tag, len_usize, tid_u32, Vec::new())
                }
                _ => continue,
            };

            // Track SSA alias closure of `dst` and ensure no non-candidate merge.
            let mut aliases = BTreeSet::new();
            aliases.insert(dst);
            let mut grew = true;
            while grew {
                grew = false;
                for &b in &order {
                    if let Some(Terminator::Jump(target, args)) =
                        func.blocks.get(b.0).and_then(|bl| bl.terminator.as_ref())
                        && let Some(tblk) = func.blocks.get(target.0)
                    {
                        for (&arg, &param) in args.iter().zip(&tblk.params) {
                            if aliases.contains(&arg) && aliases.insert(param) {
                                grew = true;
                            }
                        }
                    }
                }
            }
            let mut all_uses_safe = true;
            for &b in &order {
                if let Some(Terminator::Jump(target, args)) =
                    func.blocks.get(b.0).and_then(|bl| bl.terminator.as_ref())
                    && let Some(tblk) = func.blocks.get(target.0)
                {
                    for (&arg, &param) in args.iter().zip(&tblk.params) {
                        if aliases.contains(&param) && !aliases.contains(&arg) {
                            all_uses_safe = false;
                            break;
                        }
                    }
                }
            }
            if !all_uses_safe {
                continue;
            }

            // Verify every use of `aliases` across the function is non-escaping & scalar-only.
            for &b in &order {
                let Some(bl) = func.blocks.get(b.0) else {
                    continue;
                };
                for (_, uinst) in &bl.instructions {
                    let mut reads = false;
                    uinst.visit_reads(|r| {
                        if aliases.contains(&r) {
                            reads = true;
                        }
                    });
                    if !reads {
                        continue;
                    }
                    let inst_ok = match uinst {
                        Instruction::EqConst { .. } => true,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::IsTagId,
                            arguments,
                        } => {
                            arguments.first().is_some_and(|r| aliases.contains(r))
                                && arguments.iter().skip(1).all(|r| !aliases.contains(r))
                        }
                        _ => false,
                    };
                    if !inst_ok {
                        all_uses_safe = false;
                        break;
                    }
                }
                if !all_uses_safe {
                    break;
                }
                let Some(term) = &bl.terminator else {
                    continue;
                };
                let mut reads = false;
                term.visit_reads(|r| {
                    if aliases.contains(&r) {
                        reads = true;
                    }
                });
                if !reads {
                    continue;
                }
                let term_ok = match term {
                    Terminator::Jump(_, _) => true,
                    Terminator::Invoke {
                        target:
                            Target::Runtime(
                                RuntimeOp::RecordGet | RuntimeOp::RecordGetF64 | RuntimeOp::Load,
                            ),
                        arguments,
                        cleanup: false,
                        ..
                    } => {
                        arguments.first().is_some_and(|r| aliases.contains(r))
                            && arguments.iter().skip(1).all(|r| !aliases.contains(r))
                    }
                    Terminator::Invoke {
                        target:
                            Target::Runtime(
                                RuntimeOp::RecordSet | RuntimeOp::RecordSetF64 | RuntimeOp::Store,
                            ),
                        arguments,
                        cleanup: false,
                        ..
                    } => {
                        if let [base, idx, val] = arguments.as_slice() {
                            aliases.contains(base)
                                && !aliases.contains(idx)
                                && !aliases.contains(val)
                                && reg_is_scalar(*val)
                        } else {
                            false
                        }
                    }
                    Terminator::Invoke {
                        target: Target::Function(cid),
                        arguments,
                        cleanup: false,
                        ..
                    } => arguments.iter().enumerate().all(|(i, arg)| {
                        !aliases.contains(arg)
                            || safe_params
                                .get(cid.0)
                                .and_then(|v| v.get(i))
                                .copied()
                                .unwrap_or(false)
                    }),
                    _ => false,
                };
                if !term_ok {
                    all_uses_safe = false;
                    break;
                }
            }

            if all_uses_safe {
                candidate = Some(PromoCand {
                    alloc_block: bid,
                    inst_idx,
                    alloc_reg: dst,
                    kind: parsed.0,
                    len: parsed.1,
                    aux: parsed.2,
                    init_writes: parsed.3,
                });
                break 'search;
            }
        }
    }

    let Some(cand) = candidate else {
        return false;
    };

    // Replace the heap allocation with `StackCompositeInit { ptr_mask: 0 }`.
    if let Some(blk) = func.blocks.get_mut(cand.alloc_block.0)
        && let Some((_, inst)) = blk.instructions.get_mut(cand.inst_idx)
    {
        *inst = Instruction::StackCompositeInit {
            kind: cand.kind,
            len: cand.len,
            aux: cand.aux,
            ptr_mask: 0,
        };
    }

    if cand.init_writes.is_empty() {
        return true;
    }

    // Split `cand.alloc_block` right after `cand.inst_idx` to emit the initial field stores.
    let unwind = match func
        .blocks
        .get(cand.alloc_block.0)
        .and_then(|b| b.terminator.as_ref())
    {
        Some(Terminator::Invoke { unwind, .. }) => *unwind,
        _ => entry_unwinds
            .get(&cand.alloc_block)
            .copied()
            .unwrap_or(if func.blocks.len() > 1 {
                BlockId(1)
            } else {
                BlockId(0)
            }),
    };
    let (tail_insts, tail_term) = {
        let Some(blk) = func.blocks.get_mut(cand.alloc_block.0) else {
            return false;
        };
        let rest = blk.instructions.split_off(cand.inst_idx + 1);
        let term = blk.terminator.take();
        (rest, term)
    };
    let mut cur_bid = cand.alloc_block;
    for (slot, val_reg, is_f64) in cand.init_writes {
        let next_bid = BlockId(func.blocks.len());
        func.blocks.push(Block::default());
        match cand.kind {
            StackCompositeKind::Record => {
                let idx_r = alloc_reg(func, MirTy::RawU64);
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions
                        .push((idx_r, Instruction::RawU64(slot as u64)));
                    blk.terminator = Some(Terminator::Invoke {
                        target: Target::Runtime(if is_f64 {
                            RuntimeOp::RecordSetF64
                        } else {
                            RuntimeOp::RecordSet
                        }),
                        arguments: vec![cand.alloc_reg, idx_r, val_reg],
                        normal: next_bid,
                        unwind,
                        cleanup: false,
                        keep_result: false,
                    });
                }
            }
            StackCompositeKind::Tuple
            | StackCompositeKind::ScopedEnvironment(_)
            | StackCompositeKind::Tag => {
                let idx_r = alloc_reg(func, MirTy::SmallInt);
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions
                        .push((idx_r, Instruction::ConstSmallInt(slot as i64)));
                    blk.terminator = Some(Terminator::Invoke {
                        target: Target::Runtime(RuntimeOp::Store),
                        arguments: vec![cand.alloc_reg, idx_r, val_reg],
                        normal: next_bid,
                        unwind,
                        cleanup: false,
                        keep_result: false,
                    });
                }
            }
        }
        cur_bid = next_bid;
    }
    if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
        blk.instructions = tail_insts;
        blk.terminator = tail_term;
    }
    true
}
