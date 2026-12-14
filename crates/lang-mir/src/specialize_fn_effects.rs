use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use super::{
    Block, BlockId, Function, FunctionId, Instruction, MirTy, Program, Register, Target,
    Terminator, inline::clone_function,
};

const MAX_SPECS_PER_FN: usize = 4;
const MAX_HANDLED_OPS: usize = 32;
const MAX_DIRECT_ENV_PARAMS: usize = 4;
const MIN_ADDED_BLOCKS_BUDGET: usize = 4096;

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

    let mut dirty = ctx.dirty;
    if !dirty.is_empty() {
        super::opt::optimize_functions(program, &dirty);
    }

    let post_summary = EffectSummary::compute(program);
    elide_dead_frames(program, &post_summary, &mut dirty);

    dirty
}

// ============================================================================
// Whole-program effect summary
// ============================================================================

struct EffectSummary {
    /// Transitive set of constant `op_id`s invoked via direct `fn` handler dispatch.
    direct_fn_ops: Vec<BTreeSet<u64>>,
    /// True if function (transitively) reads or mutates `handler_stack`, invokes `ctl`,
    /// uses `lrt_recover`, or performs an indirect call.
    /// Condition H1 holds iff `!touches_handler_stack[h_fn]`.
    touches_handler_stack: Vec<bool>,
    /// True if function (transitively) performs unknown/dynamic calls that could observe
    /// an active `fn` handler frame (`Target::Indirect`, `ctl`, `lrt_recover`, or non-const
    /// direct op key).
    has_unknown_fn_ops: Vec<bool>,
}

impl EffectSummary {
    fn compute(program: &Program) -> Self {
        let n = program.functions.len();
        let mut direct_fn_ops = vec![BTreeSet::new(); n];
        let mut touches_handler_stack = vec![false; n];
        let mut has_unknown_fn_ops = vec![false; n];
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
                        "lrt_call_fn_handler0"
                        | "lrt_call_fn_handler1"
                        | "lrt_call_fn_handler2"
                        | "lrt_handler_enter_fn",
                    ) => {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                        if let Some(key_r) = arguments.first()
                            && let Some(&op_id) = const_u64.get(key_r)
                        {
                            if let Some(ops) = direct_fn_ops.get_mut(idx) {
                                ops.insert(op_id);
                            }
                        } else if let Some(slot) = has_unknown_fn_ops.get_mut(idx) {
                            *slot = true;
                        }
                    }
                    Target::Runtime(
                        "lrt_handler_push_fn"
                        | "lrt_handler_push_fn_frame"
                        | "lrt_handler_pop"
                        | "lrt_handler_leave_fn",
                    ) => {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                    }
                    Target::Runtime(
                        "lrt_with_ctl" | "lrt_with_ctl_fast" | "lrt_perform_ctl"
                        | "lrt_perform_ctl0" | "lrt_perform_ctl1" | "lrt_perform_ctl2"
                        | "lrt_recover",
                    )
                    | Target::Indirect { .. } => {
                        if let Some(slot) = touches_handler_stack.get_mut(idx) {
                            *slot = true;
                        }
                        if let Some(slot) = has_unknown_fn_ops.get_mut(idx) {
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
                    Target::Runtime(_) | Target::Draft(_) => {}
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

        Self {
            direct_fn_ops,
            touches_handler_stack,
            has_unknown_fn_ops,
        }
    }

    fn is_pure_handler(&self, fid: FunctionId) -> bool {
        self.touches_handler_stack
            .get(fid.0)
            .is_some_and(|&touches| !touches)
    }
}

fn collect_const_u64(func: &Function) -> HashMap<Register, u64> {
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

// ============================================================================
// Intra-function value, closure, record, and tuple tracking
// ============================================================================

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum HandlerEnv {
    Unit,
    Reg(Register),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct LocalHandler {
    fn_id: FunctionId,
    arity: usize,
    env: HandlerEnv,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum EnvDedupKey {
    Tuple(Vec<Register>),
    Reg(Register),
}

struct KnownValues {
    const_u64: HashMap<Register, u64>,
    is_unit: HashSet<Register>,
    known_closures: HashMap<Register, (FunctionId, usize, Register)>,
    array_items: HashMap<Register, Vec<Register>>,
    /// Immutable closure-environment tuples (`lrt_tuple1..4` or `lrt_tuple_new` + `lrt_store` only).
    immutable_env_tuples: HashMap<Register, Vec<Register>>,
}

impl KnownValues {
    fn analyze(func: &Function) -> Self {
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
                inst.visit_reads(|r| {
                    rec_bad_use.insert(r);
                    tuple_bad_use.insert(r);
                    array_bad_use.insert(r);
                });
            }
            if let Some(term) = &block.terminator {
                match term {
                    Terminator::Invoke {
                        target: Target::Runtime(sym),
                        arguments,
                        ..
                    } => match (*sym, arguments.as_slice()) {
                        ("lrt_record_get", [rec, _idx]) => {
                            // Reading a record field is fine for `rec`.
                            let _ = rec;
                        }
                        ("lrt_record_set", [rec, idx_r, val_r]) => {
                            let slot = const_u64.get(idx_r).and_then(|&v| usize::try_from(v).ok());
                            rec_set_blocks
                                .entry(*rec)
                                .or_default()
                                .push((bid, slot, *val_r));
                            rec_bad_use.insert(*val_r);
                            tuple_bad_use.insert(*rec);
                            array_bad_use.insert(*rec);
                        }
                        ("lrt_append", [col, item]) => {
                            // Appending to an array during construction is fine for `col`,
                            // while `item` escapes into `col`.
                            rec_bad_use.insert(*col);
                            rec_bad_use.insert(*item);
                            tuple_bad_use.insert(*col);
                            tuple_bad_use.insert(*item);
                            array_bad_use.insert(*item);
                        }
                        ("lrt_store", [col, idx_r, item]) => {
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
                        ("lrt_closure", [addr_r, arity_r, env_r]) => {
                            rec_bad_use.insert(*addr_r);
                            rec_bad_use.insert(*arity_r);
                            rec_bad_use.insert(*env_r);
                            // Passing `env_r` to `lrt_closure` does NOT mutate `env_r`!
                            array_bad_use.insert(*env_r);
                        }
                        ("lrt_handler_push_fn_frame", [entries_r]) => {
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
            let Some(Terminator::Invoke {
                target: Target::Runtime(sym),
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
            match (*sym, arguments.as_slice(), res) {
                ("lrt_closure", [addr_r, arity_r, env_r], Some(clos_r)) => {
                    tuple_frozen.insert(*env_r);
                    if let (Some(&fid), Some(&arity)) =
                        (fn_addrs.get(addr_r), const_u64.get(arity_r))
                        && let Ok(arity_usize) = usize::try_from(arity)
                    {
                        known_closures.insert(clos_r, (fid, arity_usize, *env_r));
                    }
                }
                ("lrt_tuple1", [v0], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    tuple_slots.insert(tup_r, vec![Some(*v0)]);
                }
                ("lrt_tuple2", [v0, v1], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    tuple_slots.insert(tup_r, vec![Some(*v0), Some(*v1)]);
                }
                ("lrt_tuple3", [v0, v1, v2], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    tuple_slots.insert(tup_r, vec![Some(*v0), Some(*v1), Some(*v2)]);
                }
                ("lrt_tuple4", [v0, v1, v2, v3], Some(tup_r))
                    if !tuple_bad_use.contains(&tup_r) =>
                {
                    tuple_slots.insert(tup_r, vec![Some(*v0), Some(*v1), Some(*v2), Some(*v3)]);
                }
                ("lrt_tuple_new", [len_r], Some(tup_r)) if !tuple_bad_use.contains(&tup_r) => {
                    if let Some(&len) = const_u64.get(len_r)
                        && let Ok(len_usize) = usize::try_from(len)
                        && len_usize <= 64
                    {
                        tuple_slots.insert(tup_r, vec![None; len_usize]);
                    }
                }
                ("lrt_store", [col_r, idx_r, item_r], _) => {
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
                ("lrt_array", [], Some(arr_r)) if !array_bad_use.contains(&arr_r) => {
                    array_items.insert(arr_r, Vec::new());
                }
                ("lrt_append", [col_r, item_r], _) => {
                    if let Some(items) = array_items.get_mut(col_r) {
                        items.push(*item_r);
                    }
                }
                ("lrt_record1", [_shape, v0], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0)]);
                }
                ("lrt_record2", [_shape, v0, v1], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0), Some(*v1)]);
                }
                ("lrt_record3", [_shape, v0, v1, v2], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0), Some(*v1), Some(*v2)]);
                }
                ("lrt_record4", [_shape, v0, v1, v2, v3], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) && !rec_set_blocks.contains_key(&rec_r) =>
                {
                    record_fields.insert(rec_r, vec![Some(*v0), Some(*v1), Some(*v2), Some(*v3)]);
                }
                ("lrt_record_new", [_shape, len_r], Some(rec_r))
                    if !rec_bad_use.contains(&rec_r) =>
                {
                    if let Some(&len) = const_u64.get(len_r)
                        && let Ok(len_usize) = usize::try_from(len)
                        && len_usize <= 64
                    {
                        record_fields.insert(rec_r, vec![None; len_usize]);
                    }
                }
                ("lrt_record_set", [rec_r, idx_r, val_r], _) => {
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
                ("lrt_record_get", [rec_r, idx_r], Some(dst_r)) => {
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

    fn classify_env(&self, env_r: Register) -> HandlerEnv {
        if self.is_unit.contains(&env_r) {
            HandlerEnv::Unit
        } else {
            HandlerEnv::Reg(env_r)
        }
    }

    fn env_dedup_key(&self, env_r: Register) -> EnvDedupKey {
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
enum FrameKind {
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
    fn push_block(&self) -> BlockId {
        match self {
            Self::Known { push_block, .. } | Self::Opaque { push_block } => *push_block,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum StackState {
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

fn decode_pushed_frame(
    bid: BlockId,
    sym: &str,
    arguments: &[Register],
    known: &KnownValues,
    summary: &EffectSummary,
) -> FrameKind {
    match (sym, arguments) {
        ("lrt_handler_push_fn", [key_r, clos_r]) => {
            if let Some(&op_id) = known.const_u64.get(key_r) {
                let entry = known
                    .known_closures
                    .get(clos_r)
                    .filter(|(fid, _, _)| summary.is_pure_handler(*fid))
                    .map(|&(fn_id, arity, env_r)| LocalHandler {
                        fn_id,
                        arity,
                        env: known.classify_env(env_r),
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
        ("lrt_handler_push_fn_frame", [entries_r]) => {
            let Some(items) = known.array_items.get(entries_r) else {
                return FrameKind::Opaque { push_block: bid };
            };
            if items.len() % 3 != 0 {
                return FrameKind::Opaque { push_block: bid };
            }
            let mut ops = BTreeMap::new();
            for chunk in items.chunks_exact(3) {
                let &[key_r, _is_ctl_r, clos_r] = chunk else {
                    return FrameKind::Opaque { push_block: bid };
                };
                let Some(&op_id) = known.const_u64.get(&key_r) else {
                    return FrameKind::Opaque { push_block: bid };
                };
                let entry = known
                    .known_closures
                    .get(&clos_r)
                    .filter(|(fid, _, _)| summary.is_pure_handler(*fid))
                    .map(|&(fn_id, arity, env_r)| LocalHandler {
                        fn_id,
                        arity,
                        env: known.classify_env(env_r),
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

fn analyze_stack_states(
    func: &Function,
    known: &KnownValues,
    summary: &EffectSummary,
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
                let may_unwind = !matches!(
                    target,
                    Target::Runtime(sym) if super::opt::runtime_is_nounwind(sym)
                );
                if may_unwind {
                    push_edge(*unwind, &state);
                }
                let normal_state = match target {
                    Target::Runtime(
                        sym @ ("lrt_handler_push_fn" | "lrt_handler_push_fn_frame"),
                    ) => match &state {
                        StackState::Known(stack) => {
                            let mut next = stack.clone();
                            next.push(decode_pushed_frame(bid, sym, arguments, known, summary));
                            StackState::Known(next)
                        }
                        other => other.clone(),
                    },
                    Target::Runtime("lrt_handler_pop") => match &state {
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

fn active_handlers_at(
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
                for (&op_id, &maybe_h) in ops {
                    match maybe_h {
                        Some(h) => {
                            active.insert(op_id, h);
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

// ============================================================================
// Level 1: Direct devirtualization + evidence-passing specialization
// ============================================================================

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct SpecKey {
    callee: FunctionId,
    /// Sorted `(op_id, handler_fn_id, handler_arity, env_slot)`.
    ops: Vec<(u64, FunctionId, usize, Option<usize>)>,
    num_env_slots: usize,
}

impl SpecKey {
    /// Deterministic FNV-1a 64-bit hash (stable across processes and CGUs).
    fn stable_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            for byte in v.to_le_bytes() {
                h ^= u64::from(byte);
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        mix(self.callee.0 as u64);
        mix(self.num_env_slots as u64);
        mix(self.ops.len() as u64);
        for &(op_id, fid, arity, slot) in &self.ops {
            mix(op_id);
            mix(fid.0 as u64);
            mix(arity as u64);
            mix(slot.map_or(u64::MAX, |s| s as u64));
        }
        h
    }
}

struct SpecContext<'a> {
    summary: &'a EffectSummary,
    orig_count: usize,
    memo: HashMap<SpecKey, FunctionId>,
    specs_per_fn: HashMap<FunctionId, usize>,
    used_symbols: HashSet<String>,
    added_blocks: usize,
    max_added_blocks: usize,
    worklist: VecDeque<(FunctionId, BTreeMap<u64, LocalHandler>)>,
    /// Cached `record_shapes` index for evidence records of a given slot count.
    ev_shapes: HashMap<usize, u32>,
    dirty: BTreeSet<FunctionId>,
}

impl<'a> SpecContext<'a> {
    fn new(program: &Program, summary: &'a EffectSummary) -> Self {
        let orig_blocks: usize = program.functions.iter().map(|f| f.blocks.len()).sum();
        let used_symbols = program.functions.iter().map(|f| f.symbol.clone()).collect();
        Self {
            summary,
            orig_count: program.functions.len(),
            memo: HashMap::new(),
            specs_per_fn: HashMap::new(),
            used_symbols,
            added_blocks: 0,
            max_added_blocks: (orig_blocks * 2).max(MIN_ADDED_BLOCKS_BUDGET),
            worklist: VecDeque::new(),
            ev_shapes: HashMap::new(),
            dirty: BTreeSet::new(),
        }
    }

    fn ev_record_shape(&mut self, program: &mut Program, count: usize) -> u32 {
        if let Some(&id) = self.ev_shapes.get(&count) {
            return id;
        }
        let shape: Vec<(String, bool)> = (0..count).map(|i| (format!("ev{i}"), false)).collect();
        let id = u32::try_from(program.record_shapes.len()).unwrap_or(u32::MAX);
        program.record_shapes.push(shape);
        self.ev_shapes.insert(count, id);
        id
    }

    fn rewrite_function(
        &mut self,
        program: &mut Program,
        fid: FunctionId,
        entry_frame: &BTreeMap<u64, LocalHandler>,
    ) {
        let Some(func) = program.functions.get(fid.0) else {
            return;
        };
        let known = KnownValues::analyze(func);
        let in_states = analyze_stack_states(func, &known, self.summary);
        let order = func.rpo();
        let pred_counts = compute_pred_counts(func, &order);

        // Collect all planned rewrites before mutating `program.functions[fid]`.
        let mut arity02_rewrites: Vec<(BlockId, LocalHandler, Vec<Register>)> = Vec::new();
        let mut arity3p_rewrites: Vec<Arity3PlusRewrite> = Vec::new();
        let mut callee_rewrites: Vec<CalleeSpecRewrite> = Vec::new();

        for &bid in &order {
            let Some(state) = in_states.get(bid.0) else {
                continue;
            };
            let active = active_handlers_at(state, entry_frame);
            if active.is_empty() {
                continue;
            }
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            let Some(Terminator::Invoke {
                target,
                arguments,
                normal,
                unwind,
                cleanup,
                keep_result,
            }) = &block.terminator
            else {
                continue;
            };

            match target {
                Target::Runtime(
                    "lrt_call_fn_handler0" | "lrt_call_fn_handler1" | "lrt_call_fn_handler2",
                ) => {
                    if let Some((key_r, call_args)) = arguments.split_first()
                        && let Some(&op_id) = known.const_u64.get(key_r)
                        && let Some(&h) = active.get(&op_id)
                        && h.arity == call_args.len()
                    {
                        arity02_rewrites.push((bid, h, call_args.to_vec()));
                    }
                }
                Target::Runtime("lrt_handler_enter_fn") => {
                    if let Some(rw) = match_arity3_plus_chain(
                        func,
                        bid,
                        arguments,
                        *normal,
                        &known,
                        &active,
                        &pred_counts,
                    ) {
                        arity3p_rewrites.push(rw);
                    }
                }
                Target::Function(callee_id)
                | Target::FunctionWithEnv {
                    function: callee_id,
                    ..
                } => {
                    // Only specialize original functions (never specialize entry or already-cloned fns).
                    if callee_id.0 >= self.orig_count || *callee_id == program.entry {
                        continue;
                    }
                    let Some(callee_ops) = self.summary.direct_fn_ops.get(callee_id.0) else {
                        continue;
                    };
                    if callee_ops.is_empty() {
                        continue;
                    }
                    let relevant: Vec<(u64, LocalHandler)> = active
                        .iter()
                        .filter(|(op_id, _)| callee_ops.contains(op_id))
                        .map(|(&op_id, &h)| (op_id, h))
                        .collect();
                    if relevant.is_empty() || relevant.len() > MAX_HANDLED_OPS {
                        continue;
                    }
                    // Deduplicate environments for the relevant handlers.
                    let mut dedup_slots: HashMap<EnvDedupKey, usize> = HashMap::new();
                    let mut slot_regs: Vec<Register> = Vec::new();
                    let mut key_ops = Vec::with_capacity(relevant.len());
                    for (op_id, h) in relevant {
                        let slot = match h.env {
                            HandlerEnv::Unit => None,
                            HandlerEnv::Reg(r) => {
                                let dk = known.env_dedup_key(r);
                                let idx = if let Some(&existing) = dedup_slots.get(&dk) {
                                    existing
                                } else {
                                    let idx = slot_regs.len();
                                    slot_regs.push(r);
                                    dedup_slots.insert(dk, idx);
                                    idx
                                };
                                Some(idx)
                            }
                        };
                        key_ops.push((op_id, h.fn_id, h.arity, slot));
                    }
                    let spec_key = SpecKey {
                        callee: *callee_id,
                        ops: key_ops,
                        num_env_slots: slot_regs.len(),
                    };
                    callee_rewrites.push(CalleeSpecRewrite {
                        call_block: bid,
                        spec_key,
                        slot_regs,
                        orig_target: target.clone(),
                        orig_args: arguments.clone(),
                        normal: *normal,
                        unwind: *unwind,
                        cleanup: *cleanup,
                        keep_result: *keep_result,
                    });
                }
                _ => {}
            }
        }

        // Apply intra-procedural rewrites directly on `program.functions[fid]`.
        if let Some(func) = program.functions.get_mut(fid.0) {
            for (bid, h, call_args) in arity02_rewrites {
                if let Some(Terminator::Invoke {
                    target, arguments, ..
                }) = func
                    .blocks
                    .get_mut(bid.0)
                    .and_then(|b| b.terminator.as_mut())
                {
                    *target = match h.env {
                        HandlerEnv::Unit => Target::Function(h.fn_id),
                        HandlerEnv::Reg(env_r) => Target::FunctionWithEnv {
                            function: h.fn_id,
                            environment: env_r,
                        },
                    };
                    *arguments = call_args;
                    self.dirty.insert(fid);
                }
            }
            for rw in arity3p_rewrites {
                if let Some(b0) = func.blocks.get_mut(rw.enter_block.0)
                    && let Some(Terminator::Invoke {
                        target,
                        arguments,
                        normal,
                        keep_result,
                        ..
                    }) = b0.terminator.as_mut()
                {
                    *target = match rw.handler.env {
                        HandlerEnv::Unit => Target::Function(rw.handler.fn_id),
                        HandlerEnv::Reg(env_r) => Target::FunctionWithEnv {
                            function: rw.handler.fn_id,
                            environment: env_r,
                        },
                    };
                    *arguments = rw.call_args;
                    *normal = rw.leave_block;
                    *keep_result = rw.keep_result;
                }
                rewrite_to_unit_jump(func, rw.leave_block, rw.after_leave, rw.leave_keep_result);
                self.dirty.insert(fid);
            }
        }

        // Resolve/create specialized callees and rewrite inter-procedural callsites.
        for rw in callee_rewrites {
            let Some(spec_id) = self.get_or_create_spec(program, &rw.spec_key) else {
                continue;
            };
            let new_target = match rw.orig_target {
                Target::Function(_) => Target::Function(spec_id),
                Target::FunctionWithEnv { environment, .. } => Target::FunctionWithEnv {
                    function: spec_id,
                    environment,
                },
                _ => continue,
            };
            if rw.slot_regs.len() <= MAX_DIRECT_ENV_PARAMS {
                if let Some(Terminator::Invoke {
                    target, arguments, ..
                }) = program
                    .functions
                    .get_mut(fid.0)
                    .and_then(|f| f.blocks.get_mut(rw.call_block.0))
                    .and_then(|b| b.terminator.as_mut())
                {
                    *target = new_target;
                    arguments.extend_from_slice(&rw.slot_regs);
                    self.dirty.insert(fid);
                }
            } else {
                let shape_id = self.ev_record_shape(program, rw.slot_regs.len());
                if let Some(func) = program.functions.get_mut(fid.0) {
                    emit_packed_ev_call(
                        func,
                        rw.call_block,
                        shape_id,
                        &rw.slot_regs,
                        new_target,
                        rw.orig_args,
                        rw.normal,
                        rw.unwind,
                        rw.cleanup,
                        rw.keep_result,
                    );
                    self.dirty.insert(fid);
                }
            }
        }
    }

    fn get_or_create_spec(&mut self, program: &mut Program, key: &SpecKey) -> Option<FunctionId> {
        if let Some(&existing) = self.memo.get(key) {
            return Some(existing);
        }
        let existing_count = self.specs_per_fn.get(&key.callee).copied().unwrap_or(0);
        if existing_count >= MAX_SPECS_PER_FN {
            return None;
        }
        let orig = program.functions.get(key.callee.0)?;
        let extra_blocks = if key.num_env_slots > MAX_DIRECT_ENV_PARAMS {
            key.num_env_slots + 3
        } else {
            0
        };
        if self.added_blocks + orig.blocks.len() + extra_blocks > self.max_added_blocks {
            return None;
        }

        let mut spec = clone_function(orig);
        let base_hash = key.stable_hash();
        let mut sym = format!("{}__effspec_{base_hash:016x}", orig.symbol);
        let mut salt = 1u64;
        while !self.used_symbols.insert(sym.clone()) {
            sym = format!("{}__effspec_{base_hash:016x}_{salt}", orig.symbol);
            salt += 1;
        }
        spec.symbol = sym;
        spec.name = format!("{}[effspec]", orig.name);

        let entry_frame = wire_spec_entry_evidence(&mut spec, key);

        let spec_id = FunctionId(program.functions.len());
        self.added_blocks += spec.blocks.len();
        *self.specs_per_fn.entry(key.callee).or_insert(0) += 1;
        self.memo.insert(key.clone(), spec_id);
        program.functions.push(spec);
        self.worklist.push_back((spec_id, entry_frame));
        Some(spec_id)
    }
}

struct Arity3PlusRewrite {
    enter_block: BlockId,
    leave_block: BlockId,
    after_leave: BlockId,
    leave_keep_result: bool,
    handler: LocalHandler,
    call_args: Vec<Register>,
    keep_result: bool,
}

struct CalleeSpecRewrite {
    call_block: BlockId,
    spec_key: SpecKey,
    slot_regs: Vec<Register>,
    orig_target: Target,
    orig_args: Vec<Register>,
    normal: BlockId,
    unwind: BlockId,
    cleanup: bool,
    keep_result: bool,
}

fn compute_pred_counts(func: &Function, order: &[BlockId]) -> HashMap<BlockId, usize> {
    let mut counts = HashMap::new();
    for &bid in order {
        if let Some(term) = func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref()) {
            for succ in term.successors() {
                *counts.entry(succ).or_insert(0) += 1;
            }
        }
    }
    counts
}

fn block_only_pure_consts(block: &Block) -> bool {
    block.instructions.iter().all(|(_, inst)| {
        matches!(
            inst,
            Instruction::RawU64(_)
                | Instruction::ConstSmallInt(_)
                | Instruction::Handle(_)
                | Instruction::FunctionAddress(_)
        )
    })
}

fn match_arity3_plus_chain(
    func: &Function,
    b0_id: BlockId,
    b0_args: &[Register],
    b1_id: BlockId,
    known: &KnownValues,
    active: &BTreeMap<u64, LocalHandler>,
    pred_counts: &HashMap<BlockId, usize>,
) -> Option<Arity3PlusRewrite> {
    let [key_r] = b0_args else {
        return None;
    };
    let &op_id = known.const_u64.get(key_r)?;
    let &handler = active.get(&op_id)?;

    // B1: lrt_closure_address(handler_r, arity_r) -> B2
    if pred_counts.get(&b1_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b1 = func.blocks.get(b1_id.0)?;
    if !block_only_pure_consts(b1) {
        return None;
    }
    let &[handler_r] = b1.params.as_slice() else {
        return None;
    };
    let Some(Terminator::Invoke {
        target: Target::Runtime("lrt_closure_address"),
        arguments: b1_args,
        normal: b2_id,
        keep_result: true,
        ..
    }) = &b1.terminator
    else {
        return None;
    };
    if b1_args.first() != Some(&handler_r) {
        return None;
    }

    // B2: lrt_closure_environment(handler_r) -> B3
    if pred_counts.get(b2_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b2 = func.blocks.get(b2_id.0)?;
    if !block_only_pure_consts(b2) {
        return None;
    }
    let &[addr_r] = b2.params.as_slice() else {
        return None;
    };
    let Some(Terminator::Invoke {
        target: Target::Runtime("lrt_closure_environment"),
        arguments: b2_args,
        normal: b3_id,
        keep_result: true,
        ..
    }) = &b2.terminator
    else {
        return None;
    };
    if b2_args.as_slice() != [handler_r] {
        return None;
    }

    // B3: Target::Indirect { address: addr_r, environment: env_r }(call_args...) -> B4
    if pred_counts.get(b3_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b3 = func.blocks.get(b3_id.0)?;
    if !block_only_pure_consts(b3) {
        return None;
    }
    let &[env_r] = b3.params.as_slice() else {
        return None;
    };
    let Some(Terminator::Invoke {
        target: Target::Indirect {
            address,
            environment,
        },
        arguments: call_args,
        normal: b4_id,
        keep_result,
        ..
    }) = &b3.terminator
    else {
        return None;
    };
    if *address != addr_r || *environment != env_r || call_args.len() != handler.arity {
        return None;
    }

    // Ensure none of `call_args` are defined inside B1..B3.
    let mut mid_defs = HashSet::new();
    for b in [b1, b2, b3] {
        mid_defs.extend(b.params.iter().copied());
        mid_defs.extend(b.instructions.iter().map(|(r, _)| *r));
    }
    if call_args.iter().any(|r| mid_defs.contains(r)) {
        return None;
    }

    // B4: lrt_handler_leave_fn() -> B5 (no other instructions, single predecessor)
    if pred_counts.get(b4_id).copied().unwrap_or(0) != 1 {
        return None;
    }
    let b4 = func.blocks.get(b4_id.0)?;
    if !b4.instructions.is_empty() {
        return None;
    }
    let Some(Terminator::Invoke {
        target: Target::Runtime("lrt_handler_leave_fn"),
        arguments: b4_args,
        normal: b5_id,
        keep_result: leave_keep_result,
        ..
    }) = &b4.terminator
    else {
        return None;
    };
    if !b4_args.is_empty() {
        return None;
    }
    let b5 = func.blocks.get(b5_id.0)?;
    if b5.params.len() != usize::from(*leave_keep_result) {
        return None;
    }

    Some(Arity3PlusRewrite {
        enter_block: b0_id,
        leave_block: *b4_id,
        after_leave: *b5_id,
        leave_keep_result: *leave_keep_result,
        handler,
        call_args: call_args.clone(),
        keep_result: *keep_result,
    })
}

fn alloc_reg(func: &mut Function, ty: MirTy) -> Register {
    let r = Register(func.registers);
    func.registers += 1;
    func.reg_types.push(ty);
    r
}

fn rewrite_to_unit_jump(
    func: &mut Function,
    block_id: BlockId,
    normal: BlockId,
    keep_result: bool,
) {
    let args = if keep_result {
        let unit = alloc_reg(func, MirTy::Unit);
        if let Some(block) = func.blocks.get_mut(block_id.0) {
            block.instructions.push((unit, Instruction::Handle(0)));
        }
        vec![unit]
    } else {
        Vec::new()
    };
    if let Some(block) = func.blocks.get_mut(block_id.0) {
        block.terminator = Some(Terminator::Jump(normal, args));
    }
}

fn push_block(func: &mut Function, block: Block) -> BlockId {
    let id = BlockId(func.blocks.len());
    func.blocks.push(block);
    id
}

fn wire_spec_entry_evidence(spec: &mut Function, key: &SpecKey) -> BTreeMap<u64, LocalHandler> {
    let mut entry_frame = BTreeMap::new();
    if key.num_env_slots <= MAX_DIRECT_ENV_PARAMS {
        let mut slot_regs = Vec::with_capacity(key.num_env_slots);
        for _ in 0..key.num_env_slots {
            let ev_param = alloc_reg(spec, MirTy::Any);
            spec.arity += 1;
            if let Some(entry) = spec.blocks.first_mut() {
                entry.params.push(ev_param);
            }
            slot_regs.push(ev_param);
        }
        for &(op_id, fn_id, arity, slot) in &key.ops {
            let env = match slot.and_then(|idx| slot_regs.get(idx).copied()) {
                Some(reg) => HandlerEnv::Reg(reg),
                None => HandlerEnv::Unit,
            };
            entry_frame.insert(op_id, LocalHandler { fn_id, arity, env });
        }
        return entry_frame;
    }
    let count = key.num_env_slots;
    {
        // Move original BlockId(0) to a fresh `body_block`, redirecting any internal
        // back-edges targeting BlockId(0) to `body_block`, and install a prelude in
        // BlockId(0) that unpacks `ev_param` via `lrt_record_get`.
        let orig_entry_params = spec
            .blocks
            .first()
            .map(|b| b.params.clone())
            .unwrap_or_default();
        let orig_entry_insts = spec
            .blocks
            .first_mut()
            .map(|b| std::mem::take(&mut b.instructions))
            .unwrap_or_default();
        let orig_entry_term = spec.blocks.first_mut().and_then(|b| b.terminator.take());

        let body_block = push_block(
            spec,
            Block {
                params: orig_entry_params.clone(),
                instructions: orig_entry_insts,
                terminator: orig_entry_term,
            },
        );
        // Redirect any existing branch/jump/invoke targeting BlockId(0) to `body_block`.
        for b in spec.blocks.iter_mut().skip(1) {
            if let Some(term) = b.terminator.as_mut() {
                remap_block_target(term, BlockId(0), body_block);
            }
        }

        let fresh_params: Vec<Register> = orig_entry_params
            .iter()
            .map(|r| {
                let ty = spec.reg_types.get(r.0).copied().unwrap_or(MirTy::Any);
                alloc_reg(spec, ty)
            })
            .collect();
        let ev_param = alloc_reg(spec, MirTy::Obj);
        spec.arity += 1;

        let unw_block = push_block(
            spec,
            Block {
                params: Vec::new(),
                instructions: Vec::new(),
                terminator: Some(Terminator::Unreachable),
            },
        );

        if let Some(entry) = spec.blocks.first_mut() {
            let mut params = fresh_params.clone();
            params.push(ev_param);
            entry.params = params;
        }

        let mut cur_block = BlockId(0);
        let mut slot_regs = Vec::with_capacity(count);
        for slot_idx in 0..count {
            let idx_reg = alloc_reg(spec, MirTy::RawU64);
            let val_reg = alloc_reg(spec, MirTy::Any);
            let next_block = push_block(
                spec,
                Block {
                    params: vec![val_reg],
                    instructions: Vec::new(),
                    terminator: None,
                },
            );
            if let Some(b) = spec.blocks.get_mut(cur_block.0) {
                b.instructions
                    .push((idx_reg, Instruction::RawU64(slot_idx as u64)));
                b.terminator = Some(Terminator::Invoke {
                    target: Target::Runtime("lrt_record_get"),
                    arguments: vec![ev_param, idx_reg],
                    normal: next_block,
                    unwind: unw_block,
                    cleanup: false,
                    keep_result: true,
                });
            }
            slot_regs.push(val_reg);
            cur_block = next_block;
        }
        if let Some(b) = spec.blocks.get_mut(cur_block.0) {
            b.terminator = Some(Terminator::Jump(body_block, fresh_params));
        }

        for &(op_id, fn_id, arity, slot) in &key.ops {
            let env = match slot.and_then(|idx| slot_regs.get(idx).copied()) {
                Some(reg) => HandlerEnv::Reg(reg),
                None => HandlerEnv::Unit,
            };
            entry_frame.insert(op_id, LocalHandler { fn_id, arity, env });
        }
    }
    entry_frame
}

fn remap_block_target(term: &mut Terminator, from: BlockId, to: BlockId) {
    match term {
        Terminator::Unreachable | Terminator::Return(_) => {}
        Terminator::Jump(t, _) => {
            if *t == from {
                *t = to;
            }
        }
        Terminator::Branch { yes, no, .. } => {
            if *yes == from {
                *yes = to;
            }
            if *no == from {
                *no = to;
            }
        }
        Terminator::Invoke { normal, unwind, .. } => {
            if *normal == from {
                *normal = to;
            }
            if *unwind == from {
                *unwind = to;
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_packed_ev_call(
    func: &mut Function,
    call_block: BlockId,
    shape_id: u32,
    slot_regs: &[Register],
    new_target: Target,
    mut orig_args: Vec<Register>,
    normal: BlockId,
    unwind: BlockId,
    cleanup: bool,
    keep_result: bool,
) {
    let shape_reg = alloc_reg(func, MirTy::RawU64);
    let rec_reg = alloc_reg(func, MirTy::Obj);

    let (ev_rec, invoke_block) = if slot_regs.len() <= 4 {
        let sym = match slot_regs.len() {
            2 => "lrt_record2",
            3 => "lrt_record3",
            _ => "lrt_record4",
        };
        let next_block = push_block(
            func,
            Block {
                params: vec![rec_reg],
                instructions: Vec::new(),
                terminator: None,
            },
        );
        let mut rec_args = Vec::with_capacity(slot_regs.len() + 1);
        rec_args.push(shape_reg);
        rec_args.extend_from_slice(slot_regs);
        if let Some(b) = func.blocks.get_mut(call_block.0) {
            b.instructions
                .push((shape_reg, Instruction::RawU64(u64::from(shape_id))));
            b.terminator = Some(Terminator::Invoke {
                target: Target::Runtime(sym),
                arguments: rec_args,
                normal: next_block,
                unwind,
                cleanup,
                keep_result: true,
            });
        }
        (rec_reg, next_block)
    } else {
        let len_reg = alloc_reg(func, MirTy::RawU64);
        let after_new = push_block(
            func,
            Block {
                params: vec![rec_reg],
                instructions: Vec::new(),
                terminator: None,
            },
        );
        if let Some(b) = func.blocks.get_mut(call_block.0) {
            b.instructions
                .push((shape_reg, Instruction::RawU64(u64::from(shape_id))));
            b.instructions
                .push((len_reg, Instruction::RawU64(slot_regs.len() as u64)));
            b.terminator = Some(Terminator::Invoke {
                target: Target::Runtime("lrt_record_new"),
                arguments: vec![shape_reg, len_reg],
                normal: after_new,
                unwind,
                cleanup,
                keep_result: true,
            });
        }
        let mut cur = after_new;
        for (i, &val_r) in slot_regs.iter().enumerate() {
            let idx_reg = alloc_reg(func, MirTy::RawU64);
            let next = push_block(
                func,
                Block {
                    params: Vec::new(),
                    instructions: Vec::new(),
                    terminator: None,
                },
            );
            if let Some(b) = func.blocks.get_mut(cur.0) {
                b.instructions
                    .push((idx_reg, Instruction::RawU64(i as u64)));
                b.terminator = Some(Terminator::Invoke {
                    target: Target::Runtime("lrt_record_set"),
                    arguments: vec![rec_reg, idx_reg, val_r],
                    normal: next,
                    unwind,
                    cleanup,
                    keep_result: false,
                });
            }
            cur = next;
        }
        (rec_reg, cur)
    };

    orig_args.push(ev_rec);
    if let Some(b) = func.blocks.get_mut(invoke_block.0) {
        b.terminator = Some(Terminator::Invoke {
            target: new_target,
            arguments: orig_args,
            normal,
            unwind,
            cleanup,
            keep_result,
        });
    }
}

// ============================================================================
// Level 2: Non-escaping handler frame push/pop elision
// ============================================================================

fn elide_dead_frames(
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
    let in_states = analyze_stack_states(func, &known, summary);
    let order = func.rpo();

    // Collect candidate push blocks (known non-empty frame pushes).
    let mut push_candidates: Vec<(BlockId, BTreeSet<u64>, BlockId, bool)> = Vec::new();
    for &bid in &order {
        let Some(StackState::Known(_)) = in_states.get(bid.0) else {
            continue;
        };
        let Some(Terminator::Invoke {
            target: Target::Runtime(sym @ ("lrt_handler_push_fn" | "lrt_handler_push_fn_frame")),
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
            decode_pushed_frame(bid, sym, arguments, &known, summary)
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
                let may_unwind = !matches!(
                    target,
                    Target::Runtime(sym) if super::opt::runtime_is_nounwind(sym)
                );
                if may_unwind {
                    incoming_states
                        .entry(*unwind)
                        .or_default()
                        .push(state.clone());
                }
                let normal_state = match target {
                    Target::Runtime(
                        sym @ ("lrt_handler_push_fn" | "lrt_handler_push_fn_frame"),
                    ) => match state {
                        StackState::Known(stack) => {
                            let mut next = stack.clone();
                            next.push(decode_pushed_frame(bid, sym, arguments, &known, summary));
                            StackState::Known(next)
                        }
                        other => other.clone(),
                    },
                    Target::Runtime("lrt_handler_pop") => match state {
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
                        Target::Runtime("lrt_handler_pop") => {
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
                            "lrt_call_fn_handler0"
                            | "lrt_call_fn_handler1"
                            | "lrt_call_fn_handler2"
                            | "lrt_handler_enter_fn"
                            | "lrt_with_ctl"
                            | "lrt_with_ctl_fast"
                            | "lrt_perform_ctl"
                            | "lrt_perform_ctl0"
                            | "lrt_perform_ctl1"
                            | "lrt_perform_ctl2"
                            | "lrt_recover",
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
                        Target::Runtime(sym) => {
                            queue.push_back(*normal);
                            if !super::opt::runtime_is_nounwind(sym) {
                                queue.push_back(*unwind);
                            }
                        }
                        Target::Draft(_) => {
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
    let mut array_appends: HashMap<Register, Vec<(BlockId, BlockId, bool)>> = HashMap::new();
    let mut bad_uses: HashSet<Register> = HashSet::new();

    for &bid in &order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (_, inst) in &block.instructions {
            inst.visit_reads(|r| {
                bad_uses.insert(r);
            });
        }
        let Some(term) = &block.terminator else {
            continue;
        };
        match term {
            Terminator::Invoke {
                target: Target::Runtime("lrt_array"),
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
                target: Target::Runtime("lrt_append"),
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
}
