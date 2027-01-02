use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{
    BlockId, Function, FunctionId, Instruction, MirTy, Program, Register, RuntimeOp, Target,
    Terminator,
};

const MAX_PASSES: usize = 8;

pub(super) fn promote_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    // Phase 1 (All 4 backends): interprocedural read-only aggregate param scalarization,
    // targeted non-escaping mut/ref helper mini-inlining, and intra-procedural SROA.
    for _ in 0..2 {
        let mut round_changed = false;
        let s_dirty = super::stack_promote_interproc::scalarize_readonly_aggregate_params(program);
        if !s_dirty.is_empty() {
            dirty.extend(&s_dirty);
            round_changed = true;
        }
        let i_dirty = super::stack_promote_interproc::inline_nonescaping_aggregate_helpers(program);
        if !i_dirty.is_empty() {
            dirty.extend(&i_dirty);
            round_changed = true;
        }
        let shapes = program.record_shapes.clone();
        for (idx, function) in program.functions.iter_mut().enumerate() {
            if promote_function(function, &shapes) {
                dirty.insert(FunctionId(idx));
                round_changed = true;
            }
        }
        if !round_changed {
            break;
        }
    }
    // Phase 2 (Native + C11 only): promote remaining non-escaping, non-cyclic, scalar-only
    // (`ptr_mask == 0`) local aggregates to `StackCompositeInit`.
    if !program.target.is_js() && !program.target.is_py() {
        let c_dirty =
            super::stack_promote_interproc::promote_nonescaping_scalar_composites(program);
        dirty.extend(c_dirty);
    }
    dirty
}

fn promote_function(function: &mut Function, shapes: &[Vec<(String, bool)>]) -> bool {
    let mut any_changed = false;
    for _ in 0..MAX_PASSES {
        let promoted = promote_pass(function, shapes);
        let simplified = simplify_stack_slots(function);
        let coalesced = coalesce_blocks(function);
        let cleaned = super::opt::eliminate_dead_instructions(function);
        if !promoted && !simplified && !coalesced && !cleaned {
            break;
        }
        any_changed = true;
    }
    if any_changed {
        compact_stack_slots(function);
    }
    any_changed
}

#[derive(Clone, Debug)]
enum AllocKind {
    Record {
        len: usize,
        slot_types: Vec<MirTy>,
        init: Vec<Register>,
    },
    Tuple {
        len: usize,
        init: Vec<Register>,
    },
    Array,
    Tag {
        tag: u64,
        len: usize,
        init: Vec<Register>,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Origin {
    None,
    Single(usize),
    Many,
}

impl Origin {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, value) | (value, Self::None) => value,
            (Self::Single(a), Self::Single(b)) if a == b => Self::Single(a),
            _ => Self::Many,
        }
    }
}

struct Candidate {
    alloc_block: BlockId,
    alloc_inst_idx: usize,
    def_block: BlockId,
    alloc_reg: Register,
    kind: AllocKind,
    valid: bool,
    uses: Vec<CandidateUse>,
}

enum CandidateUse {
    Append {
        block: BlockId,
        value: Register,
        normal: BlockId,
        keep_result: bool,
    },
    InstIndexLoad {
        block: BlockId,
        inst_idx: usize,
        index: usize,
    },
    InstIndexStore {
        block: BlockId,
        inst_idx: usize,
        index: usize,
        value: Register,
    },
    IndexLoad {
        block: BlockId,
        index: usize,
        normal: BlockId,
        keep_result: bool,
    },
    IndexStore {
        block: BlockId,
        index: usize,
        value: Register,
        normal: BlockId,
        keep_result: bool,
    },
    Len {
        block: BlockId,
        normal: BlockId,
        keep_result: bool,
    },
    IsTag {
        block: BlockId,
        inst_idx: usize,
        matches: bool,
    },
    EqConstFalse {
        block: BlockId,
        inst_idx: usize,
    },
}

struct Cfg {
    order: Vec<BlockId>,
    pos: HashMap<BlockId, usize>,
    preds: Vec<Vec<usize>>,
    succs: Vec<Vec<usize>>,
    dom: Vec<Vec<u64>>,
}

impl Cfg {
    fn build(function: &Function) -> Self {
        let order = function.rpo();
        let n = order.len();
        let pos: HashMap<_, _> = order.iter().enumerate().map(|(i, &b)| (b, i)).collect();
        let mut preds = vec![Vec::new(); n];
        let mut succs = vec![Vec::new(); n];
        for (i, &block_id) in order.iter().enumerate() {
            if let Some(block) = function.blocks.get(block_id.0)
                && let Some(term) = &block.terminator
            {
                for succ in term.successors() {
                    if let Some(&j) = pos.get(&succ)
                        && !succs.get(i).is_some_and(|list| list.contains(&j))
                    {
                        if let Some(list) = succs.get_mut(i) {
                            list.push(j);
                        }
                        if let Some(list) = preds.get_mut(j) {
                            list.push(i);
                        }
                    }
                }
            }
        }
        let words = n.div_ceil(64).max(1);
        let mut dom = vec![vec![u64::MAX; words]; n];
        if let Some(entry_dom) = dom.first_mut() {
            entry_dom.fill(0);
            set_bit(entry_dom, 0);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for i in 1..n {
                let Some(pred_list) = preds.get(i) else {
                    continue;
                };
                if pred_list.is_empty() {
                    continue;
                }
                let mut next = vec![u64::MAX; words];
                for &p in pred_list {
                    if let Some(p_dom) = dom.get(p) {
                        for (dst, &src) in next.iter_mut().zip(p_dom) {
                            *dst &= src;
                        }
                    }
                }
                set_bit(&mut next, i);
                if dom.get(i) != Some(&next) {
                    if let Some(slot) = dom.get_mut(i) {
                        *slot = next;
                    }
                    changed = true;
                }
            }
        }
        Self {
            order,
            pos,
            preds,
            succs,
            dom,
        }
    }

    fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        let (Some(&pa), Some(&pb)) = (self.pos.get(&a), self.pos.get(&b)) else {
            return false;
        };
        self.dom.get(pb).is_some_and(|bits| has_bit(bits, pa))
    }

    fn can_reach(&self, from: BlockId, to: BlockId) -> bool {
        let (Some(&pf), Some(&pt)) = (self.pos.get(&from), self.pos.get(&to)) else {
            return false;
        };
        if pf == pt {
            return true;
        }
        let words = self.order.len().div_ceil(64).max(1);
        let mut seen = vec![0_u64; words];
        let mut work = vec![pf];
        set_bit(&mut seen, pf);
        while let Some(node) = work.pop() {
            if let Some(list) = self.succs.get(node) {
                for &next in list {
                    if next == pt {
                        return true;
                    }
                    if !has_bit(&seen, next) {
                        set_bit(&mut seen, next);
                        work.push(next);
                    }
                }
            }
        }
        false
    }

    fn single_pred(&self, block: BlockId, expected: BlockId) -> bool {
        let (Some(&pb), Some(&pe)) = (self.pos.get(&block), self.pos.get(&expected)) else {
            return false;
        };
        self.preds
            .get(pb)
            .is_some_and(|list| list.as_slice() == [pe])
    }

    fn can_reach_avoiding(&self, start: BlockId, target: BlockId, forbidden: BlockId) -> bool {
        let (Some(&ps), Some(&pt), Some(&pf)) = (
            self.pos.get(&start),
            self.pos.get(&target),
            self.pos.get(&forbidden),
        ) else {
            return false;
        };
        if ps == pf {
            return false;
        }
        let words = self.order.len().div_ceil(64).max(1);
        let mut seen = vec![0_u64; words];
        let mut work = vec![ps];
        set_bit(&mut seen, ps);
        while let Some(node) = work.pop() {
            if node == pt {
                return true;
            }
            if let Some(list) = self.succs.get(node) {
                for &next in list {
                    if next != pf && !has_bit(&seen, next) {
                        set_bit(&mut seen, next);
                        work.push(next);
                    }
                }
            }
        }
        false
    }
}

fn set_bit(words: &mut [u64], index: usize) {
    if let Some(word) = words.get_mut(index / 64) {
        *word |= 1_u64 << (index % 64);
    }
}

fn has_bit(words: &[u64], index: usize) -> bool {
    words
        .get(index / 64)
        .is_some_and(|word| (*word & (1_u64 << (index % 64))) != 0)
}

struct TupleCopy {
    block: BlockId,
    instruction: usize,
    source: Register,
    buffer: Register,
    result: Register,
    len: usize,
}

impl TupleCopy {
    /// All result uses must be constant projections in a single chain. No
    /// intervening calls, writes or joins may change which value is read.
    fn immediate_loads(
        &self,
        function: &Function,
        cfg: &Cfg,
        constants: &HashMap<Register, usize>,
        reads: &[usize],
    ) -> Option<Vec<BlockId>> {
        let uses = *reads.get(self.result.0)?;
        if uses == 0 || reads.get(self.buffer.0) != Some(&1) {
            return None;
        }
        let mut loads = Vec::new();
        let mut id = self.block;
        let mut start = self.instruction + 1;
        while loads.len() < uses {
            let block = function.blocks.get(id.0)?;
            if !block.instructions.iter().skip(start).all(|(_, inst)| {
                matches!(
                    inst,
                    Instruction::ConstSmallInt(_) | Instruction::RefineSmallInt(_)
                )
            }) {
                return None;
            }
            let Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::Load),
                arguments,
                normal,
                cleanup: false,
                ..
            } = block.terminator.as_ref()?
            else {
                return None;
            };
            let [base, item] = arguments.as_slice() else {
                return None;
            };
            if *base != self.result
                || *constants.get(item)? >= self.len
                || !cfg.single_pred(*normal, id)
            {
                return None;
            }
            loads.push(id);
            id = *normal;
            start = 0;
        }
        Some(loads)
    }
}

/// Inlining a flat tuple function leaves a copy into the caller's private
/// return buffer. Forward immediate loads to the original tuple so normal
/// scalar replacement can remove it, without changing the callable ABI.
fn forward_tuple_returns(
    function: &mut Function,
    cfg: &Cfg,
    constants: &HashMap<Register, usize>,
    copies: Vec<TupleCopy>,
) -> bool {
    if copies.is_empty() {
        return false;
    }

    let mut reads = vec![0usize; function.registers];
    let mut count = |reg: Register| {
        if let Some(uses) = reads.get_mut(reg.0) {
            *uses += 1;
        }
    };
    for &id in &cfg.order {
        if let Some(block) = function.blocks.get(id.0) {
            for (_, inst) in &block.instructions {
                inst.visit_reads(&mut count);
            }
            if let Some(term) = &block.terminator {
                term.visit_reads(&mut count);
            }
        }
    }

    let mut changed = false;
    for copy in copies {
        let Some(loads) = copy.immediate_loads(function, cfg, constants, &reads) else {
            continue;
        };
        for id in loads {
            if let Some(Terminator::Invoke { arguments, .. }) = function
                .blocks
                .get_mut(id.0)
                .and_then(|b| b.terminator.as_mut())
                && let Some(receiver) = arguments.first_mut()
            {
                *receiver = copy.source;
            }
        }
        // Keep instruction indices stable through this pass. Dead-code
        // elimination drops the unused marker and its return buffer.
        if let Some((_, inst)) = function
            .blocks
            .get_mut(copy.block.0)
            .and_then(|b| b.instructions.get_mut(copy.instruction))
        {
            *inst = Instruction::Handle(0);
            changed = true;
        }
    }
    changed
}

fn promote_pass(function: &mut Function, shapes: &[Vec<(String, bool)>]) -> bool {
    let has_promotable_ctor = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|(_, inst)| {
            matches!(
                inst,
                Instruction::StackCompositeInit { .. }
                    | Instruction::RuntimeCall {
                        op: RuntimeOp::Record0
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
                            | RuntimeOp::ArrayNew
                            | RuntimeOp::Tag1
                            | RuntimeOp::Tag2
                            | RuntimeOp::Tag3
                            | RuntimeOp::Tag4
                            | RuntimeOp::TagNNew,
                        ..
                    }
            )
        })
    });
    if !has_promotable_ctor {
        return false;
    }
    let cfg = Cfg::build(function);
    let mut const_int = HashMap::new();
    let mut const_u64 = HashMap::new();
    let mut bitcast_f64_src = HashMap::new();
    let mut flat_tuples = HashMap::new();
    let mut scratch = BTreeSet::new();
    let mut copies = Vec::new();
    for &block_id in &cfg.order {
        let Some(block) = function.blocks.get(block_id.0) else {
            continue;
        };
        for (index, (reg, inst)) in block.instructions.iter().enumerate() {
            match inst {
                Instruction::Integer(bytes) => {
                    if let Ok(text) = std::str::from_utf8(bytes)
                        && let Ok(value) = text.parse::<usize>()
                    {
                        const_int.insert(*reg, value);
                    }
                }
                Instruction::ConstSmallInt(n) => {
                    if let Ok(value) = usize::try_from(*n) {
                        const_int.insert(*reg, value);
                    }
                }
                Instruction::RawU64(n) => {
                    const_u64.insert(*reg, *n);
                }
                Instruction::BitcastF64ToU64(src) => {
                    bitcast_f64_src.insert(*reg, *src);
                }
                Instruction::StackCompositeInit {
                    kind: crate::StackCompositeKind::Tuple,
                    len,
                    ptr_mask: 0,
                    ..
                } => {
                    flat_tuples.insert(*reg, *len);
                }
                Instruction::StackSretBuf(_) => {
                    scratch.insert(*reg);
                }
                Instruction::RuntimeCall {
                    op: RuntimeOp::SretCopy,
                    arguments,
                } => {
                    if let [buffer, source] = arguments.as_slice()
                        && scratch.contains(buffer)
                        && let Some(&len) = flat_tuples.get(source)
                    {
                        copies.push(TupleCopy {
                            block: block_id,
                            instruction: index,
                            source: *source,
                            buffer: *buffer,
                            result: *reg,
                            len,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    let forwarded = forward_tuple_returns(function, &cfg, &const_int, copies);
    let mut candidates = Vec::new();
    let mut alloc_reg_to_candidate = HashMap::new();
    let resolve_record = |shape_reg: &Register, raw_inits: &[Register]| -> Option<AllocKind> {
        let id = usize::try_from(*const_u64.get(shape_reg)?).ok()?;
        let fields = shapes.get(id)?;
        let slot_types: Vec<MirTy> = fields
            .iter()
            .map(|(_, is_f64)| if *is_f64 { MirTy::RawF64 } else { MirTy::Any })
            .collect();
        let mut init = Vec::with_capacity(raw_inits.len());
        for (&val, &ty) in raw_inits.iter().zip(&slot_types) {
            if ty == MirTy::RawF64 {
                init.push(*bitcast_f64_src.get(&val)?);
            } else {
                init.push(val);
            }
        }
        Some(AllocKind::Record {
            len: fields.len(),
            slot_types,
            init,
        })
    };
    for &block_id in &cfg.order {
        let Some(block) = function.blocks.get(block_id.0) else {
            continue;
        };
        for (inst_idx, &(alloc_reg, ref inst)) in block.instructions.iter().enumerate() {
            let kind = if let Instruction::StackCompositeInit { kind, len, aux, .. } = inst {
                match kind {
                    crate::StackCompositeKind::Record => {
                        let Some(fields) = shapes.get(*aux as usize) else {
                            continue;
                        };
                        if fields.len() != *len {
                            continue;
                        }
                        let slot_types: Vec<MirTy> = fields
                            .iter()
                            .map(|(_, is_f64)| if *is_f64 { MirTy::RawF64 } else { MirTy::Any })
                            .collect();
                        AllocKind::Record {
                            len: *len,
                            slot_types,
                            init: Vec::new(),
                        }
                    }
                    crate::StackCompositeKind::Tuple
                    | crate::StackCompositeKind::ScopedEnvironment(_) => AllocKind::Tuple {
                        len: *len,
                        init: Vec::new(),
                    },
                    crate::StackCompositeKind::Tag => AllocKind::Tag {
                        tag: u64::from(*aux),
                        len: *len,
                        init: Vec::new(),
                    },
                }
            } else if let Instruction::RuntimeCall { op, arguments } = inst {
                match (*op, arguments.as_slice()) {
                    (RuntimeOp::Record0, [shape_reg]) => {
                        let Some(k) = resolve_record(shape_reg, &[]) else {
                            continue;
                        };
                        k
                    }
                    (RuntimeOp::Record1, [shape_reg, v0]) => {
                        let Some(k) = resolve_record(shape_reg, &[*v0]) else {
                            continue;
                        };
                        k
                    }
                    (RuntimeOp::Record2, [shape_reg, v0, v1]) => {
                        let Some(k) = resolve_record(shape_reg, &[*v0, *v1]) else {
                            continue;
                        };
                        k
                    }
                    (RuntimeOp::Record3, [shape_reg, v0, v1, v2]) => {
                        let Some(k) = resolve_record(shape_reg, &[*v0, *v1, *v2]) else {
                            continue;
                        };
                        k
                    }
                    (RuntimeOp::Record4, [shape_reg, v0, v1, v2, v3]) => {
                        let Some(k) = resolve_record(shape_reg, &[*v0, *v1, *v2, *v3]) else {
                            continue;
                        };
                        k
                    }
                    (RuntimeOp::RecordNew, [shape_reg, len_reg]) => {
                        let Some(&len) = const_u64.get(len_reg) else {
                            continue;
                        };
                        let Ok(len) = usize::try_from(len) else {
                            continue;
                        };
                        let Some(k) = resolve_record(shape_reg, &[]) else {
                            continue;
                        };
                        if matches!(&k, AllocKind::Record { len: slen, .. } if *slen == len) {
                            k
                        } else {
                            continue;
                        }
                    }
                    (RuntimeOp::Tuple1, [v0]) => AllocKind::Tuple {
                        len: 1,
                        init: vec![*v0],
                    },
                    (RuntimeOp::Tuple2, [v0, v1]) => AllocKind::Tuple {
                        len: 2,
                        init: vec![*v0, *v1],
                    },
                    (RuntimeOp::Tuple3, [v0, v1, v2]) => AllocKind::Tuple {
                        len: 3,
                        init: vec![*v0, *v1, *v2],
                    },
                    (RuntimeOp::Tuple4, [v0, v1, v2, v3]) => AllocKind::Tuple {
                        len: 4,
                        init: vec![*v0, *v1, *v2, *v3],
                    },
                    (RuntimeOp::TupleNew, [len_reg]) => {
                        let Some(&len) = const_u64.get(len_reg) else {
                            continue;
                        };
                        let Ok(len) = usize::try_from(len) else {
                            continue;
                        };
                        AllocKind::Tuple {
                            len,
                            init: Vec::new(),
                        }
                    }
                    (RuntimeOp::ArrayNew, []) => AllocKind::Array,
                    (RuntimeOp::Tag1, [id_reg, v0]) => {
                        let Some(&tag) = const_u64.get(id_reg) else {
                            continue;
                        };
                        AllocKind::Tag {
                            tag,
                            len: 1,
                            init: vec![*v0],
                        }
                    }
                    (RuntimeOp::Tag2, [id_reg, v0, v1]) => {
                        let Some(&tag) = const_u64.get(id_reg) else {
                            continue;
                        };
                        AllocKind::Tag {
                            tag,
                            len: 2,
                            init: vec![*v0, *v1],
                        }
                    }
                    (RuntimeOp::Tag3, [id_reg, v0, v1, v2]) => {
                        let Some(&tag) = const_u64.get(id_reg) else {
                            continue;
                        };
                        AllocKind::Tag {
                            tag,
                            len: 3,
                            init: vec![*v0, *v1, *v2],
                        }
                    }
                    (RuntimeOp::Tag4, [id_reg, v0, v1, v2, v3]) => {
                        let Some(&tag) = const_u64.get(id_reg) else {
                            continue;
                        };
                        AllocKind::Tag {
                            tag,
                            len: 4,
                            init: vec![*v0, *v1, *v2, *v3],
                        }
                    }
                    (RuntimeOp::TagNNew, [id_reg, len_reg]) => {
                        let (Some(&tag), Some(&len)) =
                            (const_u64.get(id_reg), const_u64.get(len_reg))
                        else {
                            continue;
                        };
                        let Ok(len) = usize::try_from(len) else {
                            continue;
                        };
                        AllocKind::Tag {
                            tag,
                            len,
                            init: Vec::new(),
                        }
                    }
                    _ => continue,
                }
            } else {
                continue;
            };
            let id = candidates.len();
            alloc_reg_to_candidate.insert(alloc_reg, id);
            candidates.push(Candidate {
                alloc_block: block_id,
                alloc_inst_idx: inst_idx,
                def_block: block_id,
                alloc_reg,
                kind,
                valid: true,
                uses: Vec::new(),
            });
        }
    }
    if candidates.is_empty() {
        return false;
    }

    let mut origins = vec![Origin::None; function.registers];
    if let Some(entry) = function.blocks.first() {
        for &param in &entry.params {
            if let Some(slot) = origins.get_mut(param.0) {
                *slot = Origin::Many;
            }
        }
    }
    for &block_id in &cfg.order {
        let Some(block) = function.blocks.get(block_id.0) else {
            continue;
        };
        for &(reg, _) in &block.instructions {
            if let Some(slot) = origins.get_mut(reg.0) {
                *slot = match alloc_reg_to_candidate.get(&reg) {
                    Some(&id) => Origin::Single(id),
                    None => Origin::Many,
                };
            }
        }
        if let Some(Terminator::Invoke {
            normal,
            keep_result: true,
            ..
        }) = &block.terminator
            && let Some(normal_block) = function.blocks.get(normal.0)
            && let Some(&res) = normal_block.params.first()
            && let Some(slot) = origins.get_mut(res.0)
        {
            *slot = Origin::Many;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for &block_id in &cfg.order {
            let Some(block) = function.blocks.get(block_id.0) else {
                continue;
            };
            if let Some(Terminator::Jump(target, args)) = &block.terminator
                && let Some(target_block) = function.blocks.get(target.0)
            {
                for (&arg, &param) in args.iter().zip(&target_block.params) {
                    let arg_origin = origins.get(arg.0).copied().unwrap_or(Origin::Many);
                    let current = origins.get(param.0).copied().unwrap_or(Origin::None);
                    let joined = current.join(arg_origin);
                    if joined != current {
                        if let Some(slot) = origins.get_mut(param.0) {
                            *slot = joined;
                        }
                        changed = true;
                    }
                }
            }
        }
    }

    let origin_of = |reg: Register| origins.get(reg.0).copied().unwrap_or(Origin::Many);
    let invalidate = |candidates: &mut [Candidate], reg: Register| {
        if let Origin::Single(id) = origin_of(reg)
            && let Some(cand) = candidates.get_mut(id)
        {
            cand.valid = false;
        }
    };

    for &block_id in &cfg.order {
        let Some(block) = function.blocks.get(block_id.0) else {
            continue;
        };
        for (inst_idx, (_, inst)) in block.instructions.iter().enumerate() {
            if let Instruction::EqConst { value, constant } = inst
                && (*constant == 0 || (*constant & 0b111) != 0)
                && let Origin::Single(id) = origin_of(*value)
                && let Some(cand) = candidates.get_mut(id)
            {
                if cfg.dominates(cand.def_block, block_id) {
                    cand.uses.push(CandidateUse::EqConstFalse {
                        block: block_id,
                        inst_idx,
                    });
                } else {
                    cand.valid = false;
                }
                continue;
            }
            if let Instruction::RuntimeCall {
                op: RuntimeOp::IsTagId,
                arguments,
            } = inst
                && let [obj, expected_reg] = arguments.as_slice()
            {
                invalidate(&mut candidates, *expected_reg);
                if let Origin::Single(id) = origin_of(*obj)
                    && let Some(cand) = candidates.get_mut(id)
                {
                    if let AllocKind::Tag { tag, .. } = &cand.kind
                        && let Some(expected) = const_u64.get(expected_reg)
                        && cfg.dominates(cand.def_block, block_id)
                    {
                        cand.uses.push(CandidateUse::IsTag {
                            block: block_id,
                            inst_idx,
                            matches: expected == tag,
                        });
                    } else {
                        cand.valid = false;
                    }
                }
                continue;
            }
            if let Instruction::RuntimeCall {
                op: RuntimeOp::ArrayGetProved,
                arguments,
            } = inst
                && let [arr, idx_reg] = arguments.as_slice()
            {
                invalidate(&mut candidates, *idx_reg);
                if let Origin::Single(id) = origin_of(*arr)
                    && let Some(cand) = candidates.get_mut(id)
                {
                    if matches!(cand.kind, AllocKind::Array)
                        && let Some(&index) = const_int.get(idx_reg)
                        && cfg.dominates(cand.def_block, block_id)
                    {
                        cand.uses.push(CandidateUse::InstIndexLoad {
                            block: block_id,
                            inst_idx,
                            index,
                        });
                    } else {
                        cand.valid = false;
                    }
                }
                continue;
            }
            if let Instruction::RuntimeCall {
                op: RuntimeOp::ArraySetProved,
                arguments,
            } = inst
                && let [arr, idx_reg, val_reg] = arguments.as_slice()
            {
                invalidate(&mut candidates, *idx_reg);
                invalidate(&mut candidates, *val_reg);
                if let Origin::Single(id) = origin_of(*arr)
                    && let Some(cand) = candidates.get_mut(id)
                {
                    if matches!(cand.kind, AllocKind::Array)
                        && let Some(&index) = const_int.get(idx_reg)
                        && cfg.dominates(cand.def_block, block_id)
                    {
                        cand.uses.push(CandidateUse::InstIndexStore {
                            block: block_id,
                            inst_idx,
                            index,
                            value: *val_reg,
                        });
                    } else {
                        cand.valid = false;
                    }
                }
                continue;
            }
            inst.visit_reads(|reg| invalidate(&mut candidates, reg));
        }
        match &block.terminator {
            Some(Terminator::Return(reg)) => invalidate(&mut candidates, *reg),
            Some(Terminator::Branch { condition, .. }) => invalidate(&mut candidates, *condition),
            Some(Terminator::Jump(target, args)) => {
                if let Some(target_block) = function.blocks.get(target.0) {
                    for (&arg, &param) in args.iter().zip(&target_block.params) {
                        if let Origin::Single(id) = origin_of(arg) {
                            let ok = origin_of(param) == Origin::Single(id)
                                && candidates.get(id).is_some_and(|cand| {
                                    cand.def_block != *target
                                        && (cfg.dominates(cand.def_block, *target)
                                            || !cfg.can_reach(*target, cand.def_block))
                                });
                            if !ok && let Some(cand) = candidates.get_mut(id) {
                                cand.valid = false;
                            }
                        }
                    }
                }
            }
            Some(Terminator::Invoke {
                target,
                arguments,
                normal,
                cleanup,
                keep_result,
                ..
            }) => {
                match target {
                    Target::FunctionWithEnv { environment, .. } => {
                        invalidate(&mut candidates, *environment);
                    }
                    Target::Indirect {
                        address,
                        environment,
                    } => {
                        invalidate(&mut candidates, *address);
                        invalidate(&mut candidates, *environment);
                    }
                    _ => {}
                }
                for &arg in arguments.iter().skip(1) {
                    invalidate(&mut candidates, arg);
                }
                if let Some(&arg0) = arguments.first()
                    && let Origin::Single(id) = origin_of(arg0)
                    && let Some(cand) = candidates.get_mut(id)
                {
                    if *cleanup
                        || !cfg.dominates(cand.def_block, block_id)
                        || !cfg.single_pred(*normal, block_id)
                    {
                        cand.valid = false;
                        continue;
                    }
                    let Target::Runtime(op) = target else {
                        cand.valid = false;
                        continue;
                    };
                    let parsed = match (&cand.kind, *op, arguments.as_slice()) {
                        (
                            AllocKind::Record {
                                len, slot_types, ..
                            },
                            RuntimeOp::RecordSet | RuntimeOp::RecordSetF64,
                            [_, idx_reg, val_reg],
                        ) => const_u64
                            .get(idx_reg)
                            .and_then(|&n| usize::try_from(n).ok())
                            .filter(|&idx| {
                                idx < *len
                                    && (slot_types.get(idx) == Some(&MirTy::RawF64))
                                        == (*op == RuntimeOp::RecordSetF64)
                            })
                            .map(|index| CandidateUse::IndexStore {
                                block: block_id,
                                index,
                                value: *val_reg,
                                normal: *normal,
                                keep_result: *keep_result,
                            }),
                        (
                            AllocKind::Record {
                                len, slot_types, ..
                            },
                            RuntimeOp::RecordGet | RuntimeOp::RecordGetF64,
                            [_, idx_reg],
                        ) => const_u64
                            .get(idx_reg)
                            .and_then(|&n| usize::try_from(n).ok())
                            .filter(|&idx| {
                                idx < *len
                                    && (slot_types.get(idx) == Some(&MirTy::RawF64))
                                        == (*op == RuntimeOp::RecordGetF64)
                            })
                            .map(|index| CandidateUse::IndexLoad {
                                block: block_id,
                                index,
                                normal: *normal,
                                keep_result: *keep_result,
                            }),
                        (AllocKind::Array, RuntimeOp::Append, [_, val_reg]) => {
                            Some(CandidateUse::Append {
                                block: block_id,
                                value: *val_reg,
                                normal: *normal,
                                keep_result: *keep_result,
                            })
                        }
                        (
                            AllocKind::Tuple { len, .. } | AllocKind::Tag { len, .. },
                            RuntimeOp::Load | RuntimeOp::ArrayGet,
                            [_, idx_reg],
                        ) => const_int
                            .get(idx_reg)
                            .copied()
                            .filter(|&idx| idx < *len)
                            .map(|index| CandidateUse::IndexLoad {
                                block: block_id,
                                index,
                                normal: *normal,
                                keep_result: *keep_result,
                            }),
                        (
                            AllocKind::Tuple { len, .. } | AllocKind::Tag { len, .. },
                            RuntimeOp::Store | RuntimeOp::ArraySet,
                            [_, idx_reg, val_reg],
                        ) => const_int
                            .get(idx_reg)
                            .copied()
                            .filter(|&idx| idx < *len)
                            .map(|index| CandidateUse::IndexStore {
                                block: block_id,
                                index,
                                value: *val_reg,
                                normal: *normal,
                                keep_result: *keep_result,
                            }),
                        (AllocKind::Array, RuntimeOp::Load | RuntimeOp::ArrayGet, [_, idx_reg]) => {
                            const_int
                                .get(idx_reg)
                                .map(|&index| CandidateUse::IndexLoad {
                                    block: block_id,
                                    index,
                                    normal: *normal,
                                    keep_result: *keep_result,
                                })
                        }
                        (
                            AllocKind::Array,
                            RuntimeOp::Store | RuntimeOp::ArraySet,
                            [_, idx_reg, val_reg],
                        ) => const_int
                            .get(idx_reg)
                            .map(|&index| CandidateUse::IndexStore {
                                block: block_id,
                                index,
                                value: *val_reg,
                                normal: *normal,
                                keep_result: *keep_result,
                            }),
                        (AllocKind::Tuple { .. } | AllocKind::Array, RuntimeOp::Len, [_]) => {
                            Some(CandidateUse::Len {
                                block: block_id,
                                normal: *normal,
                                keep_result: *keep_result,
                            })
                        }
                        _ => None,
                    };
                    if let Some(item) = parsed {
                        cand.uses.push(item);
                    } else {
                        cand.valid = false;
                    }
                }
            }
            Some(Terminator::Unreachable) | None => {}
        }
    }

    let mut promoted_any = forwarded;
    let mut alloc_splices: HashMap<BlockId, BTreeMap<usize, Vec<(Register, Instruction)>>> =
        HashMap::new();
    for cand in candidates {
        if !cand.valid {
            continue;
        }
        match &cand.kind {
            AllocKind::Record {
                len,
                slot_types,
                init,
            } => {
                let len = *len;
                let slot_types = slot_types.clone();
                let init = init.clone();
                if init.len() != len && !validate_record(&cfg, &cand) {
                    continue;
                }
                let base = function.stack_slots.len();
                function.stack_slots.extend_from_slice(&slot_types);
                let splice = build_allocation_splice(function, cand.alloc_reg, base, &init);
                alloc_splices
                    .entry(cand.alloc_block)
                    .or_default()
                    .insert(cand.alloc_inst_idx, splice);
                for item in cand.uses {
                    match item {
                        CandidateUse::IndexStore {
                            block,
                            index,
                            value,
                            normal,
                            keep_result,
                        } => {
                            rewrite_store(
                                function,
                                block,
                                base + index,
                                value,
                                normal,
                                keep_result,
                            );
                        }
                        CandidateUse::IndexLoad {
                            block,
                            index,
                            normal,
                            keep_result,
                        } => {
                            let ty = slot_types.get(index).copied().unwrap_or(MirTy::Any);
                            rewrite_load(function, block, base + index, ty, normal, keep_result);
                        }
                        CandidateUse::EqConstFalse { block, inst_idx } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::Handle(2);
                            }
                        }
                        CandidateUse::Append { .. }
                        | CandidateUse::InstIndexLoad { .. }
                        | CandidateUse::InstIndexStore { .. }
                        | CandidateUse::Len { .. }
                        | CandidateUse::IsTag { .. } => {}
                    }
                }
                promoted_any = true;
            }
            AllocKind::Tuple { len, init } | AllocKind::Tag { len, init, .. } => {
                let len = *len;
                let init = init.clone();
                if init.len() != len && !validate_record(&cfg, &cand) {
                    continue;
                }
                let base = function.stack_slots.len();
                function
                    .stack_slots
                    .extend(std::iter::repeat_n(MirTy::Any, len));
                let splice = build_allocation_splice(function, cand.alloc_reg, base, &init);
                alloc_splices
                    .entry(cand.alloc_block)
                    .or_default()
                    .insert(cand.alloc_inst_idx, splice);
                for item in cand.uses {
                    match item {
                        CandidateUse::IndexStore {
                            block,
                            index,
                            value,
                            normal,
                            keep_result,
                        } => {
                            rewrite_store(
                                function,
                                block,
                                base + index,
                                value,
                                normal,
                                keep_result,
                            );
                        }
                        CandidateUse::IndexLoad {
                            block,
                            index,
                            normal,
                            keep_result,
                        } => {
                            rewrite_load(
                                function,
                                block,
                                base + index,
                                MirTy::Any,
                                normal,
                                keep_result,
                            );
                        }
                        CandidateUse::Len {
                            block,
                            normal,
                            keep_result,
                        } => {
                            let len_inst = i64::try_from(len)
                                .ok()
                                .filter(|&n| (-(1i64 << 62)..(1i64 << 62)).contains(&n))
                                .map_or_else(
                                    || Instruction::Integer(len.to_string().into_bytes().into()),
                                    Instruction::ConstSmallInt,
                                );
                            rewrite_const(function, block, len_inst, normal, keep_result);
                        }
                        CandidateUse::IsTag {
                            block,
                            inst_idx,
                            matches,
                        } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::Handle(if matches { 6 } else { 2 });
                            }
                        }
                        CandidateUse::EqConstFalse { block, inst_idx } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::Handle(2);
                            }
                        }
                        CandidateUse::Append { .. }
                        | CandidateUse::InstIndexLoad { .. }
                        | CandidateUse::InstIndexStore { .. } => {}
                    }
                }
                promoted_any = true;
            }
            AllocKind::Array => {
                let Some(appends) = validate_sequence(&cfg, &cand, 0) else {
                    continue;
                };
                let count = appends.len();
                let base = function.stack_slots.len();
                function
                    .stack_slots
                    .extend(std::iter::repeat_n(MirTy::Any, count));
                let splice = build_allocation_splice(function, cand.alloc_reg, base, &[]);
                alloc_splices
                    .entry(cand.alloc_block)
                    .or_default()
                    .insert(cand.alloc_inst_idx, splice);
                for (index, &(block, value, normal, keep_result)) in appends.iter().enumerate() {
                    rewrite_store(function, block, base + index, value, normal, keep_result);
                }
                for item in cand.uses {
                    match item {
                        CandidateUse::Append { .. } => {}
                        CandidateUse::IndexLoad {
                            block,
                            index,
                            normal,
                            keep_result,
                        } => {
                            rewrite_load(
                                function,
                                block,
                                base + index,
                                MirTy::Any,
                                normal,
                                keep_result,
                            );
                        }
                        CandidateUse::IndexStore {
                            block,
                            index,
                            value,
                            normal,
                            keep_result,
                        } => {
                            rewrite_store(
                                function,
                                block,
                                base + index,
                                value,
                                normal,
                                keep_result,
                            );
                        }
                        CandidateUse::Len {
                            block,
                            normal,
                            keep_result,
                        } => {
                            let len_inst = i64::try_from(count)
                                .ok()
                                .filter(|&n| (-(1i64 << 62)..(1i64 << 62)).contains(&n))
                                .map_or_else(
                                    || Instruction::Integer(count.to_string().into_bytes().into()),
                                    Instruction::ConstSmallInt,
                                );
                            rewrite_const(function, block, len_inst, normal, keep_result);
                        }
                        CandidateUse::IsTag {
                            block,
                            inst_idx,
                            matches,
                        } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::Handle(if matches { 6 } else { 2 });
                            }
                        }
                        CandidateUse::EqConstFalse { block, inst_idx } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::Handle(2);
                            }
                        }
                        CandidateUse::InstIndexLoad {
                            block,
                            inst_idx,
                            index,
                        } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::StackLoad(base + index);
                            }
                        }
                        CandidateUse::InstIndexStore {
                            block,
                            inst_idx,
                            index,
                            value,
                        } => {
                            if let Some(b) = function.blocks.get_mut(block.0)
                                && let Some((_, inst)) = b.instructions.get_mut(inst_idx)
                            {
                                *inst = Instruction::StackStore {
                                    slot: base + index,
                                    value,
                                };
                            }
                        }
                    }
                }
                promoted_any = true;
            }
        }
    }
    for (block_id, mut splices) in alloc_splices {
        if let Some(block) = function.blocks.get_mut(block_id.0) {
            let old = std::mem::take(&mut block.instructions);
            let mut next = Vec::with_capacity(old.len() + splices.len() * 4);
            for (idx, item) in old.into_iter().enumerate() {
                if let Some(replacement) = splices.remove(&idx) {
                    next.extend(replacement);
                } else {
                    next.push(item);
                }
            }
            block.instructions = next;
        }
    }
    promoted_any
}

fn validate_record(cfg: &Cfg, cand: &Candidate) -> bool {
    let mut stores: BTreeMap<usize, Vec<BlockId>> = BTreeMap::new();
    for item in &cand.uses {
        if let CandidateUse::IndexStore { index, normal, .. } = item {
            stores.entry(*index).or_default().push(*normal);
        }
    }
    for item in &cand.uses {
        if let CandidateUse::IndexLoad { block, index, .. } = item {
            let initialized = stores
                .get(index)
                .is_some_and(|normals| normals.iter().any(|&normal| cfg.dominates(normal, *block)));
            if !initialized {
                return false;
            }
        }
    }
    true
}

fn validate_sequence(
    cfg: &Cfg,
    cand: &Candidate,
    init_count: usize,
) -> Option<Vec<(BlockId, Register, BlockId, bool)>> {
    let mut appends = Vec::new();
    for item in &cand.uses {
        if let CandidateUse::Append {
            block,
            value,
            normal,
            keep_result,
        } = item
        {
            appends.push((*block, *value, *normal, *keep_result));
        }
    }
    // Order appends by dominance: earlier appends must dominate later ones.
    let mut ordered = Vec::with_capacity(appends.len());
    let mut remaining = appends;
    let mut frontier = cand.def_block;
    while !remaining.is_empty() {
        let next_pos = remaining.iter().position(|&(block, _, normal, _)| {
            cfg.dominates(frontier, block)
                && remaining
                    .iter()
                    .all(|&(other, _, _, _)| other == block || cfg.dominates(normal, other))
        })?;
        let item = remaining.swap_remove(next_pos);
        if cfg.can_reach_avoiding(item.2, item.0, cand.def_block) {
            return None;
        }
        frontier = item.2;
        ordered.push(item);
    }
    let init_end = frontier;
    let count = init_count + ordered.len();
    for item in &cand.uses {
        match item {
            CandidateUse::Append { .. } => {}
            CandidateUse::IndexLoad { block, index, .. }
            | CandidateUse::IndexStore { block, index, .. }
            | CandidateUse::InstIndexLoad { block, index, .. }
            | CandidateUse::InstIndexStore { block, index, .. } => {
                if *index >= count || !cfg.dominates(init_end, *block) {
                    return None;
                }
            }
            CandidateUse::Len { block, .. }
            | CandidateUse::IsTag { block, .. }
            | CandidateUse::EqConstFalse { block, .. } => {
                if !cfg.dominates(init_end, *block) {
                    return None;
                }
            }
        }
    }
    Some(ordered)
}

fn alloc_reg(function: &mut Function) -> Register {
    let id = Register(function.registers);
    function.registers += 1;
    function.reg_types.push(super::MirTy::Any);
    id
}

fn build_allocation_splice(
    function: &mut Function,
    dest_reg: Register,
    base_slot: usize,
    init_values: &[Register],
) -> Vec<(Register, Instruction)> {
    let mut out = Vec::with_capacity(1 + init_values.len());
    out.push((dest_reg, Instruction::Handle(0)));
    for (offset, &value) in init_values.iter().enumerate() {
        let store_dst = alloc_reg(function);
        out.push((
            store_dst,
            Instruction::StackStore {
                slot: base_slot + offset,
                value,
            },
        ));
    }
    out
}

fn rewrite_store(
    function: &mut Function,
    block_id: BlockId,
    slot: usize,
    value: Register,
    normal: BlockId,
    keep_result: bool,
) {
    let result = alloc_reg(function);
    if let Some(block) = function.blocks.get_mut(block_id.0) {
        block
            .instructions
            .push((result, Instruction::StackStore { slot, value }));
        let args = if keep_result {
            vec![result]
        } else {
            Vec::new()
        };
        block.terminator = Some(Terminator::Jump(normal, args));
    }
}

fn alloc_reg_ty(function: &mut Function, ty: MirTy) -> Register {
    let reg = Register(function.registers);
    function.registers += 1;
    function.reg_types.push(ty);
    reg
}

fn rewrite_load(
    function: &mut Function,
    block_id: BlockId,
    slot: usize,
    slot_ty: MirTy,
    normal: BlockId,
    keep_result: bool,
) {
    let result = alloc_reg_ty(function, slot_ty);
    if let Some(block) = function.blocks.get_mut(block_id.0) {
        block
            .instructions
            .push((result, Instruction::StackLoad(slot)));
        let args = if keep_result {
            vec![result]
        } else {
            Vec::new()
        };
        block.terminator = Some(Terminator::Jump(normal, args));
    }
}

fn rewrite_const(
    function: &mut Function,
    block_id: BlockId,
    instruction: Instruction,
    normal: BlockId,
    keep_result: bool,
) {
    let result = alloc_reg(function);
    if let Some(block) = function.blocks.get_mut(block_id.0) {
        block.instructions.push((result, instruction));
        let args = if keep_result {
            vec![result]
        } else {
            Vec::new()
        };
        block.terminator = Some(Terminator::Jump(normal, args));
    }
}

fn simplify_stack_slots(function: &mut Function) -> bool {
    let slot_count = function.stack_slots.len();
    if slot_count == 0 {
        return false;
    }
    let cfg = Cfg::build(function);
    let mut stores: Vec<Vec<(BlockId, usize, Register)>> = vec![Vec::new(); slot_count];
    let mut loads: Vec<Vec<(BlockId, usize, Register)>> = vec![Vec::new(); slot_count];
    for &block_id in &cfg.order {
        let Some(block) = function.blocks.get(block_id.0) else {
            continue;
        };
        for (index, &(reg, ref inst)) in block.instructions.iter().enumerate() {
            match inst {
                Instruction::StackStore { slot, value } => {
                    if let Some(list) = stores.get_mut(*slot) {
                        list.push((block_id, index, *value));
                    }
                }
                Instruction::StackLoad(slot) => {
                    if let Some(list) = loads.get_mut(*slot) {
                        list.push((block_id, index, reg));
                    }
                }
                _ => {}
            }
        }
    }

    let mut replacements = HashMap::new();
    let mut dead_slots = BTreeSet::new();
    let mut refined_any = false;
    for slot in 0..slot_count {
        let slot_loads = loads.get(slot).map_or(&[][..], Vec::as_slice);
        let slot_stores = stores.get(slot).map_or(&[][..], Vec::as_slice);
        if !slot_stores.is_empty()
            && function.stack_slots.get(slot) == Some(&MirTy::Any)
            && slot_stores
                .iter()
                .all(|&(_, _, v)| function.reg_types.get(v.0) == Some(&MirTy::SmallInt))
        {
            if let Some(st) = function.stack_slots.get_mut(slot) {
                *st = MirTy::SmallInt;
            }
            for &(_, _, lr) in slot_loads {
                if let Some(rt) = function.reg_types.get_mut(lr.0)
                    && matches!(*rt, MirTy::Any | MirTy::Int)
                {
                    *rt = MirTy::SmallInt;
                    refined_any = true;
                }
            }
        }
        if slot_loads.is_empty() {
            if !slot_stores.is_empty() {
                dead_slots.insert(slot);
            }
            continue;
        }
        if let &[(store_block, store_idx, value)] = slot_stores {
            let all_dominated = slot_loads.iter().all(|&(load_block, load_idx, _)| {
                (store_block == load_block && store_idx < load_idx)
                    || (store_block != load_block && cfg.dominates(store_block, load_block))
            });
            if all_dominated {
                for &(_, _, reg) in slot_loads {
                    replacements.insert(reg, value);
                }
                dead_slots.insert(slot);
            }
        }
    }
    if replacements.is_empty() && dead_slots.is_empty() {
        return refined_any;
    }
    if !replacements.is_empty() {
        substitute_registers(function, &replacements);
    }
    for block in &mut function.blocks {
        block.instructions.retain(|(reg, inst)| {
            if replacements.contains_key(reg) {
                return false;
            }
            match inst {
                Instruction::StackStore { slot, .. } | Instruction::StackLoad(slot) => {
                    !dead_slots.contains(slot)
                }
                _ => true,
            }
        });
    }
    true
}

fn coalesce_blocks(function: &mut Function) -> bool {
    let n = function.blocks.len();
    if n <= 1 {
        return false;
    }
    // Compute reachability and predecessor counts once in O(B + E).
    let mut reachable = vec![false; n];
    let mut pred_count = vec![0usize; n];
    let mut stack = vec![BlockId(0)];
    if let Some(slot) = reachable.first_mut() {
        *slot = true;
    }
    while let Some(id) = stack.pop() {
        let Some(block) = function.blocks.get(id.0) else {
            continue;
        };
        let Some(term) = &block.terminator else {
            continue;
        };
        let succs: Vec<BlockId> = match term {
            Terminator::Unreachable | Terminator::Return(_) => Vec::new(),
            Terminator::Jump(target, _) => vec![*target],
            Terminator::Branch { yes, no, .. } => vec![*yes, *no],
            Terminator::Invoke { normal, unwind, .. } => {
                if normal == unwind {
                    vec![*normal]
                } else {
                    vec![*normal, *unwind]
                }
            }
        };
        for succ in succs {
            if let Some(count) = pred_count.get_mut(succ.0) {
                *count += 1;
            }
            if let Some(seen) = reachable.get_mut(succ.0)
                && !*seen
            {
                *seen = true;
                stack.push(succ);
            }
        }
    }

    let mut merged = vec![false; n];
    let mut subst: HashMap<Register, Register> = HashMap::new();
    let mut changed_any = false;

    for idx in 0..n {
        if !reachable.get(idx).copied().unwrap_or(false)
            || merged.get(idx).copied().unwrap_or(false)
        {
            continue;
        }
        while let Some(Terminator::Jump(target, args)) = function
            .blocks
            .get(idx)
            .and_then(|block| block.terminator.as_ref())
        {
            let (target, args) = (*target, args.clone());
            if target.0 == 0
                || target.0 == idx
                || target.0 >= n
                || merged.get(target.0).copied().unwrap_or(false)
                || pred_count.get(target.0).copied().unwrap_or(0) != 1
            {
                break;
            }
            let same_arity = function
                .blocks
                .get(target.0)
                .is_some_and(|tb| tb.params.len() == args.len());
            if !same_arity {
                break;
            }
            let (params, mut instructions, terminator) = {
                let Some(target_block) = function.blocks.get_mut(target.0) else {
                    break;
                };
                (
                    std::mem::take(&mut target_block.params),
                    std::mem::take(&mut target_block.instructions),
                    target_block.terminator.take(),
                )
            };
            if let Some(from_block) = function.blocks.get_mut(idx) {
                from_block.instructions.append(&mut instructions);
                from_block.terminator = terminator;
            }
            for (param, arg) in params.into_iter().zip(args) {
                let resolved = resolve_reg(&subst, arg);
                subst.insert(param, resolved);
            }
            if let Some(slot) = merged.get_mut(target.0) {
                *slot = true;
            }
            changed_any = true;
        }
    }

    if !subst.is_empty() {
        substitute_registers(function, &subst);
    }
    changed_any
}

fn compact_stack_slots(function: &mut Function) {
    if function.stack_slots.is_empty() {
        return;
    }
    let order = function.rpo();
    let mut remap = BTreeMap::new();
    let mut new_slots = Vec::new();
    for &block_id in &order {
        let Some(block) = function.blocks.get_mut(block_id.0) else {
            continue;
        };
        for (_, inst) in &mut block.instructions {
            match inst {
                Instruction::StackLoad(slot) | Instruction::StackStore { slot, .. } => {
                    let old = *slot;
                    let mapped = *remap.entry(old).or_insert_with(|| {
                        let next = new_slots.len();
                        let ty = function.stack_slots.get(old).copied().unwrap_or(MirTy::Any);
                        new_slots.push(ty);
                        next
                    });
                    *slot = mapped;
                }
                _ => {}
            }
        }
    }
    function.stack_slots = new_slots;
}

fn resolve_reg(map: &HashMap<Register, Register>, mut reg: Register) -> Register {
    while let Some(&next) = map.get(&reg) {
        if next == reg {
            break;
        }
        reg = next;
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
