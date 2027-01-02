use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::{BlockId, Function, FunctionId, Instruction, Register, RuntimeOp, Target, Terminator};

use super::{EffectSummary, collect_const_u64};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum HandlerEnv {
    Unit,
    Reg(Register),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct LocalHandler {
    pub(super) fn_id: FunctionId,
    pub(super) arity: usize,
    pub(super) env: HandlerEnv,
    /// Additional evidence arguments appended after the normal call arguments
    /// when `fn_id` is a specialized nested `with` handler.
    pub(super) extra_args: Vec<Register>,
    /// True when this handler is a strictly tail-resumptive `@ctl` arm (takes a trailing dummy `k = unit`).
    pub(super) is_tail_ctl: bool,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum EnvDedupKey {
    Tuple(Vec<Register>),
    Reg(Register),
}

pub(super) struct KnownValues {
    pub(super) const_u64: HashMap<Register, u64>,
    pub(super) is_unit: HashSet<Register>,
    pub(super) known_closures: HashMap<Register, (FunctionId, usize, Register)>,
    pub(super) array_items: HashMap<Register, Vec<Register>>,
    /// Immutable closure-environment tuples (`lrt_tuple1..4` or `lrt_tuple_new` + `lrt_store` only).
    pub(super) immutable_env_tuples: HashMap<Register, Vec<Register>>,
}

impl KnownValues {
    pub(super) fn analyze(func: &Function) -> Self {
        let order = func.rpo();
        let const_u64 = collect_const_u64(func);
        let mut const_int: HashMap<Register, usize> = HashMap::new();
        let mut is_unit = HashSet::new();
        let mut fn_addrs: HashMap<Register, FunctionId> = HashMap::new();

        // First scan: find all registers used in potentially mutating or escaping positions
        // so record/tuple/array reconstructions are 100% sound.
        let mut rec_set_blocks: HashMap<Register, Vec<(BlockId, Option<usize>, Register)>> =
            HashMap::new();
        let mut rec_bad_use: HashSet<Register> = HashSet::new();
        let mut tuple_bad_use: HashSet<Register> = HashSet::new();
        let mut array_bad_use: HashSet<Register> = HashSet::new();

        for &bid in &order {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for &(dst, ref inst) in &block.instructions {
                match inst {
                    Instruction::FunctionAddress(fid) => {
                        fn_addrs.insert(dst, *fid);
                    }
                    Instruction::Handle(v) if *v == 0 || (*v & 0b111) == 0b100 => {
                        is_unit.insert(dst);
                    }
                    Instruction::ConstSmallInt(n) => {
                        if let Ok(value) = usize::try_from(*n) {
                            const_int.insert(dst, value);
                        }
                    }
                    Instruction::Integer(bytes) => {
                        if let Ok(text) = std::str::from_utf8(bytes)
                            && let Ok(value) = text.parse::<usize>()
                        {
                            const_int.insert(dst, value);
                        }
                    }
                    _ => {}
                }
                if let Instruction::RuntimeCall {
                    op: RuntimeOp::Closure,
                    arguments,
                } = inst
                    && let [addr_r, arity_r, env_r] = arguments.as_slice()
                {
                    rec_bad_use.insert(*addr_r);
                    rec_bad_use.insert(*arity_r);
                    rec_bad_use.insert(*env_r);
                    // Passing `env_r` to `lrt_closure` does NOT mutate `env_r`!
                    array_bad_use.insert(*env_r);
                } else {
                    inst.visit_reads(|r| {
                        rec_bad_use.insert(r);
                        tuple_bad_use.insert(r);
                        array_bad_use.insert(r);
                    });
                }
            }
            if let Some(term) = &block.terminator {
                match term {
                    Terminator::Invoke {
                        target: Target::Runtime(op),
                        arguments,
                        ..
                    } => match (*op, arguments.as_slice()) {
                        (RuntimeOp::RecordGet, [rec, _idx]) => {
                            // Reading a record field is fine for `rec`.
                            let _ = rec;
                        }
                        (RuntimeOp::RecordSet, [rec, idx_r, val_r]) => {
                            let slot = const_u64.get(idx_r).and_then(|&v| usize::try_from(v).ok());
                            rec_set_blocks
                                .entry(*rec)
                                .or_default()
                                .push((bid, slot, *val_r));
                            rec_bad_use.insert(*val_r);
                            tuple_bad_use.insert(*rec);
                            array_bad_use.insert(*rec);
                        }
                        (RuntimeOp::Append, [col, item]) => {
                            // Appending to an array during construction is fine for `col`,
                            // while `item` escapes into `col`.
                            rec_bad_use.insert(*col);
                            rec_bad_use.insert(*item);
                            tuple_bad_use.insert(*col);
                            tuple_bad_use.insert(*item);
                            array_bad_use.insert(*item);
                        }
                        (RuntimeOp::Store, [col, idx_r, item]) => {
                            // Initializing a tuple slot via `lrt_store` before closure capture is fine for `col`.
                            rec_bad_use.insert(*col);
                            rec_bad_use.insert(*idx_r);
                            rec_bad_use.insert(*item);
                            tuple_bad_use.insert(*idx_r);
                            tuple_bad_use.insert(*item);
                            array_bad_use.insert(*col);
                            array_bad_use.insert(*idx_r);
                            array_bad_use.insert(*item);
                        }
                        (RuntimeOp::Closure, [addr_r, arity_r, env_r]) => {
                            rec_bad_use.insert(*addr_r);
                            rec_bad_use.insert(*arity_r);
                            rec_bad_use.insert(*env_r);
                            // Passing `env_r` to `lrt_closure` does NOT mutate `env_r`!
                            array_bad_use.insert(*env_r);
                        }
                        (RuntimeOp::HandlerPushFnFrame, [entries_r]) => {
                            rec_bad_use.insert(*entries_r);
                            tuple_bad_use.insert(*entries_r);
                            // `lrt_handler_push_fn_frame` only reads `entries_r`.
                        }
                        _ => {
                            term.visit_reads(|r| {
                                rec_bad_use.insert(r);
                                tuple_bad_use.insert(r);
                                array_bad_use.insert(r);
                            });
                        }
                    },
                    _ => {
                        term.visit_reads(|r| {
                            rec_bad_use.insert(r);
                            tuple_bad_use.insert(r);
                            array_bad_use.insert(r);
                        });
                    }
                }
            }
        }

        // Second scan in RPO: reconstruct closures, records, arrays, and env tuples.
        let mut known_closures: HashMap<Register, (FunctionId, usize, Register)> = HashMap::new();
        let mut record_fields: HashMap<Register, Vec<Option<Register>>> = HashMap::new();
        let mut record_read_seen: HashSet<Register> = HashSet::new();
        let mut array_items: HashMap<Register, Vec<Register>> = HashMap::new();
        let mut tuple_slots: HashMap<Register, Vec<Option<Register>>> = HashMap::new();
        let mut tuple_frozen: HashSet<Register> = HashSet::new();

        for &bid in &order {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for &(dst, ref inst) in &block.instructions {
                match inst {
                    Instruction::StackCompositeInit {
                        kind: crate::StackCompositeKind::Tuple,
                        len,
                        ..
                    } if !tuple_bad_use.contains(&dst) && *len <= 64 => {
                        tuple_slots.insert(dst, vec![None; *len]);
                        continue;
                    }
                    Instruction::StackCompositeInit {
                        kind: crate::StackCompositeKind::Record,
                        len,
                        ..
                    } if !rec_bad_use.contains(&dst) && *len <= 64 => {
                        record_fields.insert(dst, vec![None; *len]);
                        continue;
                    }
                    _ => {}
                }
                let Instruction::RuntimeCall { op, arguments } = inst else {
                    continue;
                };
                match (*op, arguments.as_slice()) {
                    (RuntimeOp::Closure, [addr_r, arity_r, env_r]) => {
                        tuple_frozen.insert(*env_r);
                        if let (Some(&fid), Some(&arity)) =
                            (fn_addrs.get(addr_r), const_u64.get(arity_r))
                            && let Ok(arity_usize) = usize::try_from(arity)
                        {
                            known_closures.insert(dst, (fid, arity_usize, *env_r));
                        }
                    }
                    (RuntimeOp::Tuple1, [v0]) if !tuple_bad_use.contains(&dst) => {
                        tuple_slots.insert(dst, vec![Some(*v0)]);
                    }
                    (RuntimeOp::Tuple2, [v0, v1]) if !tuple_bad_use.contains(&dst) => {
                        tuple_slots.insert(dst, vec![Some(*v0), Some(*v1)]);
                    }
                    (RuntimeOp::Tuple3, [v0, v1, v2]) if !tuple_bad_use.contains(&dst) => {
                        tuple_slots.insert(dst, vec![Some(*v0), Some(*v1), Some(*v2)]);
                    }
                    (RuntimeOp::Tuple4, [v0, v1, v2, v3]) if !tuple_bad_use.contains(&dst) => {
                        tuple_slots.insert(dst, vec![Some(*v0), Some(*v1), Some(*v2), Some(*v3)]);
                    }
                    (RuntimeOp::TupleNew, [len_r]) if !tuple_bad_use.contains(&dst) => {
                        if let Some(&len) = const_u64.get(len_r)
                            && let Ok(len_usize) = usize::try_from(len)
                            && len_usize <= 64
                        {
                            tuple_slots.insert(dst, vec![None; len_usize]);
                        }
                    }
                    (RuntimeOp::ArrayNew, []) if !array_bad_use.contains(&dst) => {
                        array_items.insert(dst, Vec::new());
                    }
                    (RuntimeOp::Record1, [_shape, v0])
                        if !rec_bad_use.contains(&dst) && !rec_set_blocks.contains_key(&dst) =>
                    {
                        record_fields.insert(dst, vec![Some(*v0)]);
                    }
                    (RuntimeOp::Record2, [_shape, v0, v1])
                        if !rec_bad_use.contains(&dst) && !rec_set_blocks.contains_key(&dst) =>
                    {
                        record_fields.insert(dst, vec![Some(*v0), Some(*v1)]);
                    }
                    (RuntimeOp::Record3, [_shape, v0, v1, v2])
                        if !rec_bad_use.contains(&dst) && !rec_set_blocks.contains_key(&dst) =>
                    {
                        record_fields.insert(dst, vec![Some(*v0), Some(*v1), Some(*v2)]);
                    }
                    (RuntimeOp::Record4, [_shape, v0, v1, v2, v3])
                        if !rec_bad_use.contains(&dst) && !rec_set_blocks.contains_key(&dst) =>
                    {
                        record_fields.insert(dst, vec![Some(*v0), Some(*v1), Some(*v2), Some(*v3)]);
                    }
                    (RuntimeOp::RecordNew, [_shape, len_r]) if !rec_bad_use.contains(&dst) => {
                        if let Some(&len) = const_u64.get(len_r)
                            && let Ok(len_usize) = usize::try_from(len)
                            && len_usize <= 64
                        {
                            record_fields.insert(dst, vec![None; len_usize]);
                        }
                    }
                    _ => {}
                }
            }
            let Some(Terminator::Invoke {
                target: Target::Runtime(op),
                arguments,
                normal,
                ..
            }) = &block.terminator
            else {
                continue;
            };
            let res = func
                .blocks
                .get(normal.0)
                .and_then(|b| b.params.first().copied());
            match (*op, arguments.as_slice(), res) {
                (RuntimeOp::Closure, [addr_r, arity_r, env_r], Some(clos_r)) => {
                    tuple_frozen.insert(*env_r);
                    if let (Some(&fid), Some(&arity)) =
                        (fn_addrs.get(addr_r), const_u64.get(arity_r))
                        && let Ok(arity_usize) = usize::try_from(arity)
                    {
                        known_closures.insert(clos_r, (fid, arity_usize, *env_r));
                    }
                }
                (RuntimeOp::Tuple1, [v0], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    tuple_slots.insert(tup_r, vec![Some(*v0)]);
                }
                (RuntimeOp::Tuple2, [v0, v1], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    tuple_slots.insert(tup_r, vec![Some(*v0), Some(*v1)]);
                }
                (RuntimeOp::Tuple3, [v0, v1, v2], Some(tup_r))
                    if !tuple_bad_use.contains(&tup_r) =>
                {
                    tuple_slots.insert(tup_r, vec![Some(*v0), Some(*v1), Some(*v2)]);
                }
                (RuntimeOp::Tuple4, [v0, v1, v2, v3], Some(tup_r))
                    if !tuple_bad_use.contains(&tup_r) =>
                {
                    tuple_slots.insert(tup_r, vec![Some(*v0), Some(*v1), Some(*v2), Some(*v3)]);
                }
                (RuntimeOp::TupleNew, [len_r], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    if let Some(&len) = const_u64.get(len_r)
                        && let Ok(len_usize) = usize::try_from(len)
                        && len_usize <= 64
                    {
                        tuple_slots.insert(tup_r, vec![None; len_usize]);
                    }
                }
                (RuntimeOp::Store, [col_r, idx_r, item_r], _) => {
                    if tuple_frozen.contains(col_r) {
                        tuple_slots.remove(col_r);
                    } else if let Some(slots) = tuple_slots.get_mut(col_r) {
                        if let Some(&slot_idx) = const_int.get(idx_r)
                            && let Some(slot) = slots.get_mut(slot_idx)
                            && slot.is_none()
                        {
                            *slot = Some(*item_r);
                        } else {
                            tuple_slots.remove(col_r);
                        }
                    }
                }
                (RuntimeOp::ArrayNew, [], Some(arr_r)) if !array_bad_use.contains(&arr_r) => {
                    array_items.insert(arr_r, Vec::new());
                }
                (RuntimeOp::Append, [col_r, item_r], _) => {
                    if let Some(items) = array_items.get_mut(col_r) {
                        items.push(*item_r);
                    }
                }
                (RuntimeOp::Record1, [_shape, v0], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0)]);
                }
                (RuntimeOp::Record2, [_shape, v0, v1], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0), Some(*v1)]);
                }
                (RuntimeOp::Record3, [_shape, v0, v1, v2], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0), Some(*v1), Some(*v2)]);
                }
                (RuntimeOp::Record4, [_shape, v0, v1, v2, v3], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0), Some(*v1), Some(*v2), Some(*v3)]);
                }
                (RuntimeOp::RecordNew, [_shape, len_r], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) =>
                {
                    if let Some(&len) = const_u64.get(len_r)
                        && let Ok(len_usize) = usize::try_from(len)
                        && len_usize <= 64
                    {
                        record_fields.insert(rec_r, vec![None; len_usize]);
                    }
                }
                (RuntimeOp::RecordSet, [rec_r, idx_r, val_r], _) => {
                    if record_read_seen.contains(rec_r) {
                        // Mutation after a read: invalidate this record.
                        record_fields.remove(rec_r);
                    } else if let Some(slots) = record_fields.get_mut(rec_r) {
                        if let Some(&idx) = const_u64.get(idx_r)
                            && let Ok(slot_idx) = usize::try_from(idx)
                            && let Some(slot) = slots.get_mut(slot_idx)
                            && slot.is_none()
                        {
                            *slot = Some(*val_r);
                        } else {
                            // Overwrite or dynamic index: conservatively drop.
                            record_fields.remove(rec_r);
                        }
                    }
                }
                (RuntimeOp::RecordGet, [rec_r, idx_r], Some(dst_r)) => {
                    record_read_seen.insert(*rec_r);
                    if let Some(slots) = record_fields.get(rec_r)
                        && let Some(&idx) = const_u64.get(idx_r)
                        && let Ok(slot_idx) = usize::try_from(idx)
                        && let Some(&Some(val_r)) = slots.get(slot_idx)
                        && let Some(&clos) = known_closures.get(&val_r)
                    {
                        known_closures.insert(dst_r, clos);
                    }
                }
                _ => {}
            }
        }

        // Propagate known closures across single-agreement Jump block parameters.
        let mut incoming: BTreeMap<BlockId, Vec<Vec<Register>>> = BTreeMap::new();
        for &bid in &order {
            if let Some(Terminator::Jump(target, args)) =
                func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref())
            {
                incoming.entry(*target).or_default().push(args.clone());
            }
        }
        for _ in 0..4 {
            let mut grew = false;
            for (&bid, edges) in &incoming {
                let Some(params) = func.blocks.get(bid.0).map(|b| b.params.clone()) else {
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
                        let Some(&cand) = known_closures.get(&arg) else {
                            ok = false;
                            break;
                        };
                        match agreed {
                            None => agreed = Some(cand),
                            Some(prev) if prev == cand => {}
                            Some(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok && let Some(clos) = agreed {
                        known_closures.insert(param, clos);
                        grew = true;
                    }
                }
            }
            if !grew {
                break;
            }
        }

        let immutable_env_tuples = tuple_slots
            .into_iter()
            .filter_map(|(reg, slots)| {
                slots
                    .into_iter()
                    .collect::<Option<Vec<Register>>>()
                    .map(|items| (reg, items))
            })
            .collect();

        Self {
            const_u64,
            is_unit,
            known_closures,
            array_items,
            immutable_env_tuples,
        }
    }

    pub(super) fn classify_env(&self, env_r: Register) -> HandlerEnv {
        if self.is_unit.contains(&env_r) {
            HandlerEnv::Unit
        } else {
            HandlerEnv::Reg(env_r)
        }
    }

    pub(super) fn env_dedup_key(&self, env_r: Register) -> EnvDedupKey {
        if let Some(elems) = self.immutable_env_tuples.get(&env_r) {
            EnvDedupKey::Tuple(elems.clone())
        } else {
            EnvDedupKey::Reg(env_r)
        }
    }
}

// ============================================================================
// Forward CFG handler-stack analysis
// ============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FrameKind {
    /// Known ops pushed at `push_block`.
    /// `Some(h)` => pure, known handler eligible for devirtualization.
    /// `None` => impure or unknown handler (shadows outer frames, cannot devirtualize).
    Known {
        push_block: BlockId,
        ops: BTreeMap<u64, Option<LocalHandler>>,
    },
    /// Opaque frame pushed at `push_block` (could shadow any op).
    Opaque { push_block: BlockId },
}

impl FrameKind {
    pub(super) fn push_block(&self) -> BlockId {
        match self {
            Self::Known { push_block, .. } | Self::Opaque { push_block } => *push_block,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum StackState {
    Bottom,
    Known(Vec<FrameKind>),
    Unknown,
}

impl StackState {
    fn join(&mut self, incoming: &Self) -> bool {
        match (&*self, incoming) {
            (_, Self::Bottom) | (Self::Unknown, _) => false,
            (Self::Bottom, _) => {
                *self = incoming.clone();
                true
            }
            (Self::Known(a), Self::Known(b)) if a == b => false,
            (Self::Known(_), _) => {
                *self = Self::Unknown;
                true
            }
        }
    }
}

pub(super) fn decode_pushed_frame(
    bid: BlockId,
    op: RuntimeOp,
    arguments: &[Register],
    known: &KnownValues,
    summary: &EffectSummary,
    nested_overrides: &HashMap<(BlockId, u64), LocalHandler>,
) -> FrameKind {
    match (op, arguments) {
        (RuntimeOp::HandlerPushFn, [key_r, clos_r]) => {
            if let Some(&op_id) = known.const_u64.get(key_r) {
                let entry = nested_overrides.get(&(bid, op_id)).cloned().or_else(|| {
                    known
                        .known_closures
                        .get(clos_r)
                        .filter(|(fid, _, _)| summary.is_pure_handler(*fid))
                        .map(|&(fn_id, arity, env_r)| LocalHandler {
                            fn_id,
                            arity,
                            env: known.classify_env(env_r),
                            extra_args: Vec::new(),
                            is_tail_ctl: false,
                        })
                });
                let mut ops = BTreeMap::new();
                ops.insert(op_id, entry);
                FrameKind::Known {
                    push_block: bid,
                    ops,
                }
            } else {
                FrameKind::Opaque { push_block: bid }
            }
        }
        (RuntimeOp::HandlerPushFnFrame, [entries_r]) => {
            let Some(items) = known.array_items.get(entries_r) else {
                return FrameKind::Opaque { push_block: bid };
            };
            if items.len() % 3 != 0 {
                return FrameKind::Opaque { push_block: bid };
            }
            let mut ops = BTreeMap::new();
            for chunk in items.chunks_exact(3) {
                let &[key_r, kind_r, clos_r] = chunk else {
                    return FrameKind::Opaque { push_block: bid };
                };
                let Some(&op_id) = known.const_u64.get(&key_r) else {
                    return FrameKind::Opaque { push_block: bid };
                };
                let is_tail_ctl = match known.const_u64.get(&kind_r).copied() {
                    Some(0) | None => false,
                    Some(4..=6) => true,
                    Some(_) => {
                        ops.insert(op_id, None);
                        continue;
                    }
                };
                let entry = nested_overrides.get(&(bid, op_id)).cloned().or_else(|| {
                    known
                        .known_closures
                        .get(&clos_r)
                        .filter(|(fid, _, _)| summary.is_pure_handler(*fid))
                        .map(|&(fn_id, arity, env_r)| LocalHandler {
                            fn_id,
                            arity,
                            env: known.classify_env(env_r),
                            extra_args: Vec::new(),
                            is_tail_ctl,
                        })
                });
                ops.insert(op_id, entry);
            }
            FrameKind::Known {
                push_block: bid,
                ops,
            }
        }
        _ => FrameKind::Opaque { push_block: bid },
    }
}

pub(super) fn analyze_stack_states(
    func: &Function,
    known: &KnownValues,
    summary: &EffectSummary,
    nested_overrides: &HashMap<(BlockId, u64), LocalHandler>,
) -> Vec<StackState> {
    let n = func.blocks.len();
    let mut in_states = vec![StackState::Bottom; n];
    if n == 0 {
        return in_states;
    }
    if let Some(entry_state) = in_states.first_mut() {
        *entry_state = StackState::Known(Vec::new());
    }

    let mut worklist = VecDeque::new();
    worklist.push_back(BlockId(0));

    while let Some(bid) = worklist.pop_front() {
        let state = in_states.get(bid.0).cloned().unwrap_or(StackState::Bottom);
        if state == StackState::Bottom {
            continue;
        }
        let Some(term) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref()) else {
            continue;
        };

        let mut push_edge = |target: BlockId, edge_state: &StackState| {
            if let Some(slot) = in_states.get_mut(target.0)
                && slot.join(edge_state)
            {
                worklist.push_back(target);
            }
        };

        match term {
            Terminator::Unreachable | Terminator::Return(_) => {}
            Terminator::Jump(target, _) => push_edge(*target, &state),
            Terminator::Branch { yes, no, .. } => {
                push_edge(*yes, &state);
                push_edge(*no, &state);
            }
            Terminator::Invoke {
                target,
                arguments,
                normal,
                unwind,
                ..
            } => {
                // On unwind, a push has not taken effect; all other ops preserve stack state.
                // Skip dead unwind edges of `nounwind` runtime calls (e.g. `lrt_handler_pop`
                // on unwind pads where `normal == unwind == next`).
                let may_unwind = !matches!(target, Target::Runtime(op) if op.is_nounwind());
                if may_unwind {
                    push_edge(*unwind, &state);
                }
                let normal_state = match target {
                    Target::Runtime(
                        op @ (RuntimeOp::HandlerPushFn | RuntimeOp::HandlerPushFnFrame),
                    ) => match &state {
                        StackState::Known(stack) => {
                            let mut next = stack.clone();
                            next.push(decode_pushed_frame(
                                bid,
                                *op,
                                arguments,
                                known,
                                summary,
                                nested_overrides,
                            ));
                            StackState::Known(next)
                        }
                        other => other.clone(),
                    },
                    Target::Runtime(RuntimeOp::HandlerPop) => match &state {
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
                push_edge(*normal, &normal_state);
            }
        }
    }

    in_states
}

pub(super) fn active_handlers_at(
    state: &StackState,
    entry_frame: &BTreeMap<u64, LocalHandler>,
) -> BTreeMap<u64, LocalHandler> {
    let StackState::Known(stack) = state else {
        return BTreeMap::new();
    };
    let mut active = entry_frame.clone();
    for frame in stack {
        match frame {
            FrameKind::Opaque { .. } => active.clear(),
            FrameKind::Known { ops, .. } => {
                for (&op_id, maybe_h) in ops {
                    match maybe_h {
                        Some(h) => {
                            active.insert(op_id, h.clone());
                        }
                        None => {
                            active.remove(&op_id);
                        }
                    }
                }
            }
        }
    }
    active
}
