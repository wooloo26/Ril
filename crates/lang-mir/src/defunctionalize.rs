//! Flow-sensitive closure defunctionalization and unified `pending_sret_bytes` upgrade pass.
//!
//! For closures (and read-only flat tuples or records holding them) created inside `@no(gc)` /
//! `--no gc` / `--target c` functions whose reaching closure-site sets at every call site
//! are finite, closed, and non-cyclic:
//! 1. Zero-capture creation sites (`env == Handle(0)`) are lowered into immediate unit tags
//!    `Instruction::Handle((tag_id << 3) | 4)` occupying 0 stack bytes (matching `layout.rs`'s
//!    `ImmediateScalar` classification of `&no(up)` callables).
//! 2. Capturing creation sites `RuntimeOp::Closure(FunctionAddress(target), arity, env)` are
//!    lowered into a flat stack tagged union `StackCompositeInit { kind: Tag, len: 1, aux: tag_id, ptr_mask: 1 }`
//!    with slot `0` holding `env` (so `lrt_sret_copy` deep-copies both tag and flat env tuple).
//! 3. Each indirect invocation (`ClosureAddress` + `ClosureEnvironment` + `Target::Indirect`) is
//!    lowered into direct `Target::FunctionWithEnv` (for 1-site) or a static `IsTagId` dispatch
//!    chain (for multi-site factories such as `pick(flag)`), loading slot `0` only on capturing
//!    arms and passing `Handle(0)` on zero-capture arms.
//! 4. Functions returning defunctionalized closures, read-only closure records, or `@no(gc)`
//!    closures/`where fn`s returning flat composites via `pending_sret_bytes` are upgraded
//!    uniformly with an exact-sized hidden `sret` buffer parameter and caller-side `StackSretBuf`.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use crate::{
    Block, BlockId, Function, FunctionId, Instruction, MirTy, Program, Register, RuntimeOp,
    StackCompositeKind, Target, Terminator,
};

#[derive(Clone, Debug)]
struct ClosureSite {
    creator_fn: FunctionId,
    block: BlockId,
    inst_idx: usize,
    dst_reg: Register,
    target_fn: FunctionId,
    arity: usize,
    env_reg: Register,
    env_is_ptr: bool,
}

#[derive(Clone, Debug)]
struct AggregateSite {
    creator_fn: FunctionId,
    dst_reg: Register,
    len: usize,
    ptr_mask: u64,
    managed: bool,
}

#[derive(Clone, Default)]
struct RegFlow {
    sites: BTreeSet<usize>,
    rec_sites: BTreeSet<usize>,
    unknown: bool,
}

impl RegFlow {
    fn merge_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        if other.unknown && !self.unknown {
            self.unknown = true;
            changed = true;
        }
        for &s in &other.sites {
            if self.sites.insert(s) {
                changed = true;
            }
        }
        for &r in &other.rec_sites {
            if self.rec_sites.insert(r) {
                changed = true;
            }
        }
        changed
    }

    fn is_closed_known_closures(&self) -> bool {
        !self.unknown && !self.sites.is_empty()
    }
}

fn flow_of(reg_flow: &[Vec<RegFlow>], fidx: usize, reg: Register) -> Option<&RegFlow> {
    reg_flow.get(fidx).and_then(|v| v.get(reg.0))
}

fn clone_flow(reg_flow: &[Vec<RegFlow>], fidx: usize, reg: Register) -> RegFlow {
    flow_of(reg_flow, fidx, reg).cloned().unwrap_or_default()
}

fn merge_reg_flow(
    reg_flow: &mut [Vec<RegFlow>],
    fidx: usize,
    reg: Register,
    src: &RegFlow,
) -> bool {
    reg_flow
        .get_mut(fidx)
        .and_then(|v| v.get_mut(reg.0))
        .is_some_and(|dst| dst.merge_from(src))
}

fn mark_reg_unknown(reg_flow: &mut [Vec<RegFlow>], fidx: usize, reg: Register) -> bool {
    if let Some(dst) = reg_flow.get_mut(fidx).and_then(|v| v.get_mut(reg.0))
        && !dst.unknown
    {
        dst.unknown = true;
        return true;
    }
    false
}

/// Computes blocks reachable from `BlockId(0)` following ONLY normal control-flow edges
/// (ignoring `Terminator::Invoke::unwind` panic pads, whose dummy `Return(Handle(0))`
/// must not pollute return value flow).
fn normal_reachable_blocks(func: &Function) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    if !func.blocks.is_empty() {
        visited.insert(BlockId(0));
        queue.push_back(BlockId(0));
    }
    while let Some(bid) = queue.pop_front() {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        let Some(term) = &block.terminator else {
            continue;
        };
        match term {
            Terminator::Jump(next, _) => {
                if visited.insert(*next) {
                    queue.push_back(*next);
                }
            }
            Terminator::Branch { yes, no, .. } => {
                if visited.insert(*yes) {
                    queue.push_back(*yes);
                }
                if visited.insert(*no) {
                    queue.push_back(*no);
                }
            }
            Terminator::Invoke { normal, .. } => {
                if visited.insert(*normal) {
                    queue.push_back(*normal);
                }
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }
    visited
}

fn find_or_create_fail_block(func: &mut Function) -> BlockId {
    for (idx, block) in func.blocks.iter().enumerate() {
        if block.params.is_empty()
            && block.instructions.len() == 1
            && matches!(
                block.instructions.first(),
                Some((_, Instruction::Handle(0)))
            )
            && matches!(block.terminator, Some(Terminator::Return(r)) if block.instructions.first().is_some_and(|(dr, _)| *dr == r))
        {
            return BlockId(idx);
        }
    }
    let reg = alloc_reg(func, MirTy::Unit);
    let bid = BlockId(func.blocks.len());
    func.blocks.push(Block {
        params: Vec::new(),
        instructions: vec![(reg, Instruction::Handle(0))],
        terminator: Some(Terminator::Return(reg)),
        source_loc: None,
    });
    bid
}

fn alloc_reg(func: &mut Function, ty: MirTy) -> Register {
    let reg = Register(func.registers);
    func.registers += 1;
    func.reg_types.push(ty);
    reg
}

const fn round_up_8(n: u32) -> u32 {
    (n + 7) & !7
}

/// Managed callers can pass an immutable group to a strict function. Its
/// compact constructors carry the slots in the instruction itself.
fn managed_fields(inst: &Instruction) -> Option<&[Register]> {
    let Instruction::RuntimeCall { op, arguments } = inst else {
        return None;
    };
    match op {
        RuntimeOp::Tuple1 | RuntimeOp::Tuple2 | RuntimeOp::Tuple3 | RuntimeOp::Tuple4 => {
            Some(arguments)
        }
        RuntimeOp::Record1 | RuntimeOp::Record2 | RuntimeOp::Record3 | RuntimeOp::Record4 => {
            arguments.get(1..)
        }
        RuntimeOp::TupleNew | RuntimeOp::RecordNew => Some(&[]),
        _ => None,
    }
}

fn collect_sites(program: &Program) -> (Vec<ClosureSite>, Vec<AggregateSite>) {
    let mut sites = Vec::new();
    let mixed = !program.no.is_nogc()
        && program.functions.iter().any(|func| {
            func.mem_policy.is_strict()
                && func.blocks.iter().any(|b| {
                    matches!(
                        b.terminator,
                        Some(Terminator::Invoke {
                            target: Target::Indirect { .. },
                            ..
                        })
                    )
                })
        });
    let mut rec_sites = Vec::new();
    for (fidx, func) in program.functions.iter().enumerate() {
        let mut fn_addrs: HashMap<Register, FunctionId> = HashMap::new();
        let mut raw_u64: HashMap<Register, u64> = HashMap::new();
        let mut unit_regs: BTreeSet<Register> = BTreeSet::new();

        for block in &func.blocks {
            for (reg, inst) in &block.instructions {
                match inst {
                    Instruction::FunctionAddress(fid) => {
                        fn_addrs.insert(*reg, *fid);
                    }
                    Instruction::RawU64(v) => {
                        raw_u64.insert(*reg, *v);
                    }
                    Instruction::Handle(0) => {
                        unit_regs.insert(*reg);
                    }
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Record | StackCompositeKind::Tuple,
                        len,
                        ptr_mask,
                        ..
                    } if *len <= 64 => {
                        rec_sites.push(AggregateSite {
                            creator_fn: FunctionId(fidx),
                            dst_reg: *reg,
                            len: *len,
                            ptr_mask: *ptr_mask,
                            managed: false,
                        });
                    }
                    inst if mixed && let Some(fields) = managed_fields(inst) => {
                        rec_sites.push(AggregateSite {
                            creator_fn: FunctionId(fidx),
                            dst_reg: *reg,
                            len: fields.len(),
                            ptr_mask: 0,
                            managed: true,
                        });
                    }
                    _ => {}
                }
            }
        }

        for (bidx, block) in func.blocks.iter().enumerate() {
            for (inst_idx, (dst_reg, inst)) in block.instructions.iter().enumerate() {
                if let Instruction::RuntimeCall {
                    op: RuntimeOp::Closure,
                    arguments,
                } = inst
                    && let [addr_reg, arity_reg, env_reg] = arguments.as_slice()
                    && let Some(&target_fn) = fn_addrs.get(addr_reg)
                    && let Some(&arity_u64) = raw_u64.get(arity_reg)
                    && let Ok(arity) = usize::try_from(arity_u64)
                {
                    let env_is_ptr = !unit_regs.contains(env_reg);
                    sites.push(ClosureSite {
                        creator_fn: FunctionId(fidx),
                        block: BlockId(bidx),
                        inst_idx,
                        dst_reg: *dst_reg,
                        target_fn,
                        arity,
                        env_reg: *env_reg,
                        env_is_ptr,
                    });
                }
            }
        }
    }
    (sites, rec_sites)
}

struct IndirectSite {
    addr_block: BlockId,
    addr_normal: BlockId,
    env_block: BlockId,
    env_normal: BlockId,
    call_block: BlockId,
    cls_reg: Register,
    env_reg: Register,
}

struct StandaloneAddrSite {
    addr_block: BlockId,
    addr_normal: BlockId,
    cls_reg: Register,
}

fn find_indirect_sites(func: &Function) -> (Vec<IndirectSite>, Vec<StandaloneAddrSite>) {
    let mut addr_defs: HashMap<Register, (BlockId, Register, BlockId)> = HashMap::new();
    let mut env_defs: HashMap<Register, (BlockId, Register, BlockId)> = HashMap::new();
    for (bidx, block) in func.blocks.iter().enumerate() {
        let Some(Terminator::Invoke {
            target: Target::Runtime(op),
            arguments,
            normal,
            keep_result: true,
            ..
        }) = &block.terminator
        else {
            continue;
        };
        let Some(res_reg) = func
            .blocks
            .get(normal.0)
            .and_then(|nb| nb.params.first().copied())
        else {
            continue;
        };
        match (op, arguments.as_slice()) {
            (RuntimeOp::ClosureAddress, [cls_reg, _arity]) => {
                addr_defs.insert(res_reg, (BlockId(bidx), *cls_reg, *normal));
            }
            (RuntimeOp::ClosureEnvironment, [cls_reg]) => {
                env_defs.insert(res_reg, (BlockId(bidx), *cls_reg, *normal));
            }
            _ => {}
        }
    }

    let mut out = Vec::new();
    let mut used_addr_blocks = BTreeSet::new();
    for (bidx, block) in func.blocks.iter().enumerate() {
        let Some(Terminator::Invoke {
            target:
                Target::Indirect {
                    address,
                    environment,
                },
            ..
        }) = &block.terminator
        else {
            continue;
        };
        if let (Some(&(addr_block, cls_a, addr_normal)), Some(&(env_block, cls_e, env_normal))) =
            (addr_defs.get(address), env_defs.get(environment))
            && cls_a == cls_e
        {
            used_addr_blocks.insert(addr_block);
            out.push(IndirectSite {
                addr_block,
                addr_normal,
                env_block,
                env_normal,
                call_block: BlockId(bidx),
                cls_reg: cls_a,
                env_reg: *environment,
            });
        }
    }
    let standalone = addr_defs
        .into_values()
        .filter(|(addr_block, _, _)| !used_addr_blocks.contains(addr_block))
        .map(|(addr_block, cls_reg, addr_normal)| StandaloneAddrSite {
            addr_block,
            addr_normal,
            cls_reg,
        })
        .collect();
    (out, standalone)
}

/// Computes exact transitive stack byte upper bounds for every defunctionalized closure site
/// and read-only closure record site (eliminating hardcoded `+ 512` guesses).
#[allow(clippy::too_many_arguments)]
fn compute_exact_bytes(
    program: &Program,
    sites: &[ClosureSite],
    rec_sites: &[AggregateSite],
    defunc_sites: &BTreeSet<usize>,
    defunc_recs: &BTreeSet<usize>,
    reg_flow: &[Vec<RegFlow>],
    const_ints: &[HashMap<Register, usize>],
    const_u64s: &[HashMap<Register, u64>],
) -> (Vec<u32>, Vec<u32>) {
    const FALLBACK_UNKNOWN_STACK_BYTES: u32 = 512;

    let fn_count = program.functions.len();
    let mut site_bytes: Vec<u32> = sites
        .iter()
        .map(|s| if s.env_is_ptr { 32 } else { 0 })
        .collect();
    let mut rec_bytes: Vec<u32> = rec_sites
        .iter()
        .map(|r| {
            if r.managed {
                return 0;
            }
            let hdr = if r.ptr_mask != 0 { 32u32 } else { 24u32 };
            round_up_8(hdr.saturating_add((r.len as u32).saturating_mul(8)))
        })
        .collect();

    // Per-function composite metadata: dst -> (kind, len, ptr_mask) and written child regs by slot.
    let mut fn_composites: Vec<HashMap<Register, (StackCompositeKind, usize, u64)>> =
        Vec::with_capacity(fn_count);
    let mut fn_slot_writes: Vec<HashMap<(Register, usize), Vec<Register>>> =
        Vec::with_capacity(fn_count);
    let mut fn_base_reg_bytes: Vec<Vec<Option<u32>>> = Vec::with_capacity(fn_count);

    for (fidx, func) in program.functions.iter().enumerate() {
        let mut composites = HashMap::new();
        let mut slot_writes: HashMap<(Register, usize), Vec<Register>> = HashMap::new();
        let mut base_bytes = vec![None; func.registers];

        for block in &func.blocks {
            for (dst, inst) in &block.instructions {
                match inst {
                    Instruction::StackSretBuf(b) => {
                        if let Some(slot) = base_bytes.get_mut(dst.0) {
                            *slot = Some(*b);
                        }
                    }
                    Instruction::BoxF64(_) => {
                        if let Some(slot) = base_bytes.get_mut(dst.0) {
                            *slot = Some(24);
                        }
                    }
                    Instruction::StackCompositeInit {
                        kind,
                        len,
                        ptr_mask,
                        ..
                    } => {
                        composites.insert(*dst, (*kind, *len, *ptr_mask));
                    }
                    Instruction::Handle(_)
                    | Instruction::ConstSmallInt(_)
                    | Instruction::ConstU64(_)
                    | Instruction::ConstI64(_)
                    | Instruction::BoxU64(_)
                    | Instruction::BoxI64(_)
                    | Instruction::BoxF32(_)
                    | Instruction::FloatConst(_)
                    | Instruction::F32Const(_)
                    | Instruction::RawU64(_)
                    | Instruction::FunctionAddress(_)
                    | Instruction::Text(_)
                    | Instruction::Bytes(_) => {
                        if let Some(slot) = base_bytes.get_mut(dst.0) {
                            *slot = Some(0);
                        }
                    }
                    _ => {}
                }
            }
            if let Some(Terminator::Invoke {
                target,
                arguments,
                normal,
                keep_result,
                ..
            }) = &block.terminator
            {
                match target {
                    Target::Function(callee)
                    | Target::FunctionWithEnv {
                        function: callee, ..
                    } => {
                        if *keep_result
                            && let Some(res_reg) = func
                                .blocks
                                .get(normal.0)
                                .and_then(|b| b.params.first().copied())
                            && let Some(cf) = program.functions.get(callee.0)
                        {
                            let b = cf.sret_bytes.max(cf.pending_sret_bytes);
                            if b > 0
                                && let Some(slot) = base_bytes.get_mut(res_reg.0)
                            {
                                *slot = Some(b);
                            }
                        }
                    }
                    Target::Runtime(RuntimeOp::Store) => {
                        if let [obj, idx_reg, val_reg] = arguments.as_slice()
                            && let Some(&slot) = const_ints.get(fidx).and_then(|m| m.get(idx_reg))
                        {
                            slot_writes.entry((*obj, slot)).or_default().push(*val_reg);
                        }
                    }
                    Target::Runtime(RuntimeOp::RecordSet) => {
                        if let [obj, idx_reg, val_reg] = arguments.as_slice()
                            && let Some(&slot_u64) =
                                const_u64s.get(fidx).and_then(|m| m.get(idx_reg))
                            && let Ok(slot) = usize::try_from(slot_u64)
                        {
                            slot_writes.entry((*obj, slot)).or_default().push(*val_reg);
                        }
                    }
                    _ => {}
                }
            }
        }
        fn_composites.push(composites);
        fn_slot_writes.push(slot_writes);
        fn_base_reg_bytes.push(base_bytes);
    }

    // Iterate to exact fixed point across nested composites, closure envs, and closure records.
    for _ in 0..16 {
        let mut changed = false;

        let mut reg_exact = fn_base_reg_bytes.clone();
        for fidx in 0..fn_count {
            let Some(func) = program.functions.get(fidx) else {
                continue;
            };
            // Seed registers whose flow is known closures or known closure records.
            for r in 0..func.registers {
                let reg = Register(r);
                if let Some(rf) = flow_of(reg_flow, fidx, reg)
                    && !rf.unknown
                {
                    let mut flow_max = 0u32;
                    let mut any = false;
                    if !rf.sites.is_empty() && rf.sites.iter().all(|s| defunc_sites.contains(s)) {
                        for &s in &rf.sites {
                            if let Some(&b) = site_bytes.get(s) {
                                flow_max = flow_max.max(b);
                                any = true;
                            }
                        }
                    }
                    if !rf.rec_sites.is_empty()
                        && rf.rec_sites.iter().all(|r| defunc_recs.contains(r))
                    {
                        for &rs in &rf.rec_sites {
                            if let Some(&b) = rec_bytes.get(rs) {
                                flow_max = flow_max.max(b);
                                any = true;
                            }
                        }
                    }
                    if any && let Some(slot) = reg_exact.get_mut(fidx).and_then(|v| v.get_mut(r)) {
                        *slot = Some(slot.unwrap_or(0).max(flow_max));
                    }
                }
            }

            // Compute exact sizes of local StackCompositeInit nodes bottom-up within this function.
            let Some(composites) = fn_composites.get(fidx) else {
                continue;
            };
            let Some(slot_writes) = fn_slot_writes.get(fidx) else {
                continue;
            };
            for _ in 0..8 {
                let mut local_changed = false;
                for (&dst, &(kind, len, ptr_mask)) in composites {
                    let hdr: u32 = match kind {
                        StackCompositeKind::Tag if len == 1 => {
                            if ptr_mask != 0 {
                                32
                            } else {
                                24
                            }
                        }
                        StackCompositeKind::Tag if len == 2 => {
                            if ptr_mask != 0 {
                                40
                            } else {
                                32
                            }
                        }
                        _ => {
                            let h = if ptr_mask != 0 { 32u32 } else { 24u32 };
                            h.saturating_add((len as u32).saturating_mul(8))
                        }
                    };
                    let mut child_sum = 0u32;
                    if ptr_mask != 0 {
                        for slot in 0..len.min(64) {
                            if ((ptr_mask >> slot) & 1) == 0 {
                                continue;
                            }
                            let mut slot_max = 0u32;
                            if let Some(vals) = slot_writes.get(&(dst, slot)) {
                                for &val_reg in vals {
                                    let b = reg_exact
                                        .get(fidx)
                                        .and_then(|v| v.get(val_reg.0))
                                        .copied()
                                        .flatten()
                                        .unwrap_or_else(|| {
                                            match func.reg_types.get(val_reg.0).copied() {
                                                Some(
                                                    MirTy::Unit
                                                    | MirTy::Bool
                                                    | MirTy::SmallInt
                                                    | MirTy::F32
                                                    | MirTy::RawF32
                                                    | MirTy::RawF64
                                                    | MirTy::RawU64
                                                    | MirTy::IntU64
                                                    | MirTy::IntI64
                                                    | MirTy::RawFnPtr
                                                    | MirTy::Never,
                                                ) => 0,
                                                _ => FALLBACK_UNKNOWN_STACK_BYTES,
                                            }
                                        });
                                    slot_max = slot_max.max(b);
                                }
                            } else {
                                slot_max = FALLBACK_UNKNOWN_STACK_BYTES;
                            }
                            child_sum = child_sum.saturating_add(slot_max);
                        }
                    }
                    let total = round_up_8(hdr.saturating_add(child_sum));
                    if let Some(cell) = reg_exact.get_mut(fidx).and_then(|v| v.get_mut(dst.0))
                        && *cell != Some(total)
                    {
                        *cell = Some(total);
                        local_changed = true;
                    }
                }
                if !local_changed {
                    break;
                }
            }
        }

        for (sidx, site) in sites.iter().enumerate() {
            if !defunc_sites.contains(&sidx) {
                continue;
            }
            let exact = if !site.env_is_ptr
                || program
                    .functions
                    .get(site.creator_fn.0)
                    .is_some_and(|func| !func.mem_policy.is_strict())
            {
                0
            } else {
                let env_b = reg_exact
                    .get(site.creator_fn.0)
                    .and_then(|v| v.get(site.env_reg.0))
                    .copied()
                    .flatten()
                    .unwrap_or(FALLBACK_UNKNOWN_STACK_BYTES);
                round_up_8(32u32.saturating_add(env_b))
            };
            if let Some(slot) = site_bytes.get_mut(sidx)
                && *slot != exact
            {
                *slot = exact;
                changed = true;
            }
        }

        for (ridx, rec) in rec_sites.iter().enumerate() {
            if !defunc_recs.contains(&ridx) {
                continue;
            }
            if let Some(exact) = reg_exact
                .get(rec.creator_fn.0)
                .and_then(|v| v.get(rec.dst_reg.0))
                .copied()
                .flatten()
                && let Some(slot) = rec_bytes.get_mut(ridx)
                && *slot != exact
            {
                *slot = exact;
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }

    (site_bytes, rec_bytes)
}

/// Flow-sensitively defunctionalizes closed finite non-cyclic `@no(gc)` closures (and read-only
/// records containing them) into immediate unit tags / stack tagged unions + static `IsTagId`
/// dispatch chains.
pub(crate) fn defunctionalize_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let (sites, mut rec_sites) = collect_sites(program);
    if sites.is_empty() {
        return BTreeSet::new();
    }

    let fn_count = program.functions.len();
    let normal_reach: Vec<BTreeSet<BlockId>> = program
        .functions
        .iter()
        .map(normal_reachable_blocks)
        .collect();

    // A scoped environment is passed directly to its thunk by the runtime.
    // Unlike a closure it has no creation site or heap representation, but
    // its slots carry ordinary callable values through the same flow graph.
    #[derive(Clone, Copy, Eq, PartialEq, Hash)]
    enum Environment {
        Closure(usize),
        Fork(FunctionId),
    }
    let mut env_tuple_sites: HashMap<(FunctionId, Register), Vec<Environment>> = HashMap::new();
    let mut env_targets: HashMap<FunctionId, Vec<Environment>> = HashMap::new();
    for (sidx, site) in sites.iter().enumerate() {
        let env = Environment::Closure(sidx);
        env_targets.entry(site.target_fn).or_default().push(env);
        if site.env_is_ptr {
            env_tuple_sites
                .entry((site.creator_fn, site.env_reg))
                .or_default()
                .push(env);
        }
    }
    for (creator, function) in program.functions.iter().enumerate() {
        for block in &function.blocks {
            for (reg, inst) in &block.instructions {
                if let Instruction::StackCompositeInit {
                    kind: StackCompositeKind::ScopedEnvironment(target),
                    ..
                } = inst
                {
                    let env = Environment::Fork(*target);
                    env_tuple_sites
                        .entry((FunctionId(creator), *reg))
                        .or_default()
                        .push(env);
                    env_targets.entry(*target).or_insert_with(|| vec![env]);
                }
            }
        }
    }

    // Ordinary closure environments also have a tuple layout. Their
    // slots already have their own flow through the environment edges.
    rec_sites.retain(|site| !env_tuple_sites.contains_key(&(site.creator_fn, site.dst_reg)));
    let mut rec_by_def: HashMap<(usize, Register), usize> = HashMap::new();
    for (ridx, rsite) in rec_sites.iter().enumerate() {
        rec_by_def.insert((rsite.creator_fn.0, rsite.dst_reg), ridx);
    }

    let const_ints: Vec<HashMap<Register, usize>> = program
        .functions
        .iter()
        .map(|f| {
            let mut m = HashMap::new();
            for block in &f.blocks {
                for (r, inst) in &block.instructions {
                    match inst {
                        Instruction::ConstSmallInt(n) => {
                            if let Ok(u) = usize::try_from(*n) {
                                m.insert(*r, u);
                            }
                        }
                        Instruction::Integer(b) => {
                            if let Ok(s) = std::str::from_utf8(b)
                                && let Ok(u) = s.parse::<usize>()
                            {
                                m.insert(*r, u);
                            }
                        }
                        _ => {}
                    }
                }
            }
            m
        })
        .collect();

    let const_u64s: Vec<HashMap<Register, u64>> = program
        .functions
        .iter()
        .map(|f| {
            let mut m = HashMap::new();
            for block in &f.blocks {
                for (r, inst) in &block.instructions {
                    if let Instruction::RawU64(v) = inst {
                        m.insert(*r, *v);
                    }
                }
            }
            m
        })
        .collect();

    let env_inst_regs: Vec<BTreeSet<Register>> = program
        .functions
        .iter()
        .map(|f| {
            let mut s = BTreeSet::new();
            for block in &f.blocks {
                for (r, inst) in &block.instructions {
                    if matches!(inst, Instruction::Environment) {
                        s.insert(*r);
                    }
                }
            }
            s
        })
        .collect();

    let slot_index = |fidx: usize, op: RuntimeOp, key: &Register| match op {
        RuntimeOp::Store | RuntimeOp::Load => const_ints.get(fidx)?.get(key).copied(),
        RuntimeOp::RecordSet | RuntimeOp::RecordGet => {
            usize::try_from(*const_u64s.get(fidx)?.get(key)?).ok()
        }
        _ => None,
    };

    // Only follow aggregate fields initialized at most once at a constant
    // position in the creating function. Aliased writes disqualify a site.
    let mut rec_init_slot_counts: HashMap<(usize, usize), usize> = HashMap::new();
    for (index, site) in rec_sites
        .iter()
        .enumerate()
        .filter(|(_, site)| site.managed)
    {
        for slot in 0..site.len {
            rec_init_slot_counts.insert((index, slot), 1);
        }
    }
    let mut bad_recs: BTreeSet<usize> = BTreeSet::new();
    for (fidx, func) in program.functions.iter().enumerate() {
        for block in &func.blocks {
            if let Some(Terminator::Invoke {
                target: Target::Runtime(op @ (RuntimeOp::RecordSet | RuntimeOp::Store)),
                arguments,
                ..
            }) = &block.terminator
                && let [obj, idx_reg, _] = arguments.as_slice()
                && let Some(&ridx) = rec_by_def.get(&(fidx, *obj))
            {
                if let Some(slot) = slot_index(fidx, *op, idx_reg) {
                    let c = rec_init_slot_counts.entry((ridx, slot)).or_insert(0);
                    *c += 1;
                    if *c > 1 {
                        bad_recs.insert(ridx);
                    }
                } else {
                    bad_recs.insert(ridx);
                }
            }
        }
    }

    let (indirect_sites, standalone_addr_sites): (Vec<_>, Vec<_>) =
        program.functions.iter().map(find_indirect_sites).unzip();

    let mut reg_flow: Vec<Vec<RegFlow>> = program
        .functions
        .iter()
        .map(|f| vec![RegFlow::default(); f.registers])
        .collect();
    let mut ret_flow: Vec<RegFlow> = vec![RegFlow::default(); fn_count];
    let mut env_slot_flow: HashMap<(Environment, usize), RegFlow> = HashMap::new();
    let mut rec_slot_flow: HashMap<(usize, usize), RegFlow> = HashMap::new();

    let mut site_by_def: HashMap<(usize, Register), usize> = HashMap::new();
    for (sidx, site) in sites.iter().enumerate() {
        site_by_def.insert((site.creator_fn.0, site.dst_reg), sidx);
        if let Some(rf) = reg_flow
            .get_mut(site.creator_fn.0)
            .and_then(|v| v.get_mut(site.dst_reg.0))
        {
            rf.sites.insert(sidx);
        }
    }
    for (ridx, rsite) in rec_sites.iter().enumerate() {
        if let Some(rf) = reg_flow
            .get_mut(rsite.creator_fn.0)
            .and_then(|v| v.get_mut(rsite.dst_reg.0))
        {
            rf.rec_sites.insert(ridx);
        }
    }

    let mut external_roots: BTreeSet<usize> = BTreeSet::new();
    external_roots.insert(program.entry.0);
    for exp in &program.exports {
        external_roots.insert(exp.function.0);
    }
    for &root in &external_roots {
        if let Some(func) = program.functions.get(root)
            && let Some(entry) = func.blocks.first()
        {
            for &p in &entry.params {
                mark_reg_unknown(&mut reg_flow, root, p);
            }
        }
    }

    for (fidx, func) in program.functions.iter().enumerate() {
        for block in &func.blocks {
            for (dst, inst) in &block.instructions {
                if site_by_def.contains_key(&(fidx, *dst)) || rec_by_def.contains_key(&(fidx, *dst))
                {
                    continue;
                }
                if matches!(
                    inst,
                    Instruction::RuntimeCall {
                        op: RuntimeOp::SretCopy,
                        ..
                    }
                ) {
                    continue;
                }
                mark_reg_unknown(&mut reg_flow, fidx, *dst);
            }
        }
    }

    // Fixed-point propagation across closures and read-only closure records.
    let mut changed = true;
    while changed {
        changed = false;
        for fidx in 0..fn_count {
            let Some(func) = program.functions.get(fidx) else {
                continue;
            };
            for block in &func.blocks {
                for (dst, inst) in &block.instructions {
                    if let Some(fields) = managed_fields(inst)
                        && let Some(&ridx) = rec_by_def.get(&(fidx, *dst))
                    {
                        for (slot, &item) in fields.iter().enumerate() {
                            let value = clone_flow(&reg_flow, fidx, item);
                            changed |= rec_slot_flow
                                .entry((ridx, slot))
                                .or_default()
                                .merge_from(&value);
                        }
                    }
                    if let Instruction::RuntimeCall {
                        op: RuntimeOp::SretCopy,
                        arguments,
                    } = inst
                        && let [_, src] = arguments.as_slice()
                    {
                        let src_flow = clone_flow(&reg_flow, fidx, *src);
                        if merge_reg_flow(&mut reg_flow, fidx, *dst, &src_flow) {
                            changed = true;
                        }
                    }
                }
            }

            for (bidx, block) in func.blocks.iter().enumerate() {
                let bid = BlockId(bidx);
                let Some(term) = &block.terminator else {
                    continue;
                };
                match term {
                    Terminator::Jump(target, args) => {
                        if let Some(tb) = func.blocks.get(target.0) {
                            for (&arg, &param) in args.iter().zip(&tb.params) {
                                let af = clone_flow(&reg_flow, fidx, arg);
                                if merge_reg_flow(&mut reg_flow, fidx, param, &af) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    Terminator::Return(ret_reg) => {
                        if normal_reach.get(fidx).is_some_and(|s| s.contains(&bid)) {
                            let rf = clone_flow(&reg_flow, fidx, *ret_reg);
                            if ret_flow.get_mut(fidx).is_some_and(|d| d.merge_from(&rf)) {
                                changed = true;
                            }
                        }
                    }
                    Terminator::Invoke {
                        target,
                        arguments,
                        normal,
                        keep_result,
                        ..
                    } => {
                        let res_param = if *keep_result {
                            func.blocks
                                .get(normal.0)
                                .and_then(|nb| nb.params.first().copied())
                        } else {
                            None
                        };
                        match target {
                            Target::Function(callee)
                            | Target::FunctionWithEnv {
                                function: callee, ..
                            } => {
                                if let Some(cf) = program.functions.get(callee.0)
                                    && let Some(centry) = cf.blocks.first()
                                {
                                    for (i, &arg) in arguments.iter().enumerate() {
                                        if let Some(&cparam) = centry.params.get(i) {
                                            let af = clone_flow(&reg_flow, fidx, arg);
                                            if merge_reg_flow(&mut reg_flow, callee.0, cparam, &af)
                                            {
                                                changed = true;
                                            }
                                        }
                                    }
                                }
                                if let Some(rp) = res_param
                                    && let Some(rf) = ret_flow.get(callee.0)
                                    && merge_reg_flow(&mut reg_flow, fidx, rp, rf)
                                {
                                    changed = true;
                                }
                            }
                            Target::Indirect { .. } => {
                                if let Some(isite) = indirect_sites
                                    .get(fidx)
                                    .and_then(|list| list.iter().find(|s| s.call_block == bid))
                                {
                                    let cls_flow = clone_flow(&reg_flow, fidx, isite.cls_reg);
                                    if cls_flow.unknown {
                                        if let Some(rp) = res_param
                                            && mark_reg_unknown(&mut reg_flow, fidx, rp)
                                        {
                                            changed = true;
                                        }
                                    } else {
                                        for &sidx in &cls_flow.sites {
                                            let Some(site) = sites.get(sidx) else {
                                                continue;
                                            };
                                            let callee = site.target_fn;
                                            if let Some(cf) = program.functions.get(callee.0)
                                                && let Some(centry) = cf.blocks.first()
                                            {
                                                for (i, &arg) in arguments.iter().enumerate() {
                                                    if let Some(&cparam) = centry.params.get(i) {
                                                        let af = clone_flow(&reg_flow, fidx, arg);
                                                        if merge_reg_flow(
                                                            &mut reg_flow,
                                                            callee.0,
                                                            cparam,
                                                            &af,
                                                        ) {
                                                            changed = true;
                                                        }
                                                    }
                                                }
                                            }
                                            if let Some(rp) = res_param
                                                && let Some(rf) = ret_flow.get(callee.0)
                                                && merge_reg_flow(&mut reg_flow, fidx, rp, rf)
                                            {
                                                changed = true;
                                            }
                                        }
                                    }
                                } else if let Some(rp) = res_param
                                    && mark_reg_unknown(&mut reg_flow, fidx, rp)
                                {
                                    changed = true;
                                }
                            }
                            Target::Runtime(op @ (RuntimeOp::Store | RuntimeOp::RecordSet)) => {
                                if let [obj, idx_reg, val_reg] = arguments.as_slice()
                                    && let Some(slot) = slot_index(fidx, *op, idx_reg)
                                {
                                    let value = clone_flow(&reg_flow, fidx, *val_reg);
                                    if let Some(targets) =
                                        env_tuple_sites.get(&(FunctionId(fidx), *obj))
                                    {
                                        for &target in targets {
                                            changed |= env_slot_flow
                                                .entry((target, slot))
                                                .or_default()
                                                .merge_from(&value);
                                        }
                                    } else if let Some(&ridx) = rec_by_def.get(&(fidx, *obj)) {
                                        changed |= rec_slot_flow
                                            .entry((ridx, slot))
                                            .or_default()
                                            .merge_from(&value);
                                    }
                                }
                                if let Some(rp) = res_param {
                                    changed |= mark_reg_unknown(&mut reg_flow, fidx, rp);
                                }
                            }
                            Target::Runtime(op @ (RuntimeOp::Load | RuntimeOp::RecordGet)) => {
                                if let Some(rp) = res_param {
                                    if let [obj, idx_reg] = arguments.as_slice()
                                        && let Some(slot) = slot_index(fidx, *op, idx_reg)
                                    {
                                        if env_inst_regs.get(fidx).is_some_and(|s| s.contains(obj))
                                            && let Some(targets) =
                                                env_targets.get(&FunctionId(fidx))
                                        {
                                            for &target in targets {
                                                if let Some(sf) = env_slot_flow.get(&(target, slot))
                                                {
                                                    changed |=
                                                        merge_reg_flow(&mut reg_flow, fidx, rp, sf);
                                                }
                                            }
                                        } else {
                                            let obj_flow = clone_flow(&reg_flow, fidx, *obj);
                                            if obj_flow.unknown || !obj_flow.sites.is_empty() {
                                                changed |=
                                                    mark_reg_unknown(&mut reg_flow, fidx, rp);
                                            }
                                            // An empty flow is bottom until the caller has
                                            // supplied this parameter in the fixed point.
                                            for ridx in obj_flow.rec_sites {
                                                if let Some(sf) = rec_slot_flow.get(&(ridx, slot)) {
                                                    changed |=
                                                        merge_reg_flow(&mut reg_flow, fidx, rp, sf);
                                                } else if !rec_init_slot_counts
                                                    .contains_key(&(ridx, slot))
                                                {
                                                    changed |=
                                                        mark_reg_unknown(&mut reg_flow, fidx, rp);
                                                }
                                            }
                                        }
                                    } else {
                                        changed |= mark_reg_unknown(&mut reg_flow, fidx, rp);
                                    }
                                }
                            }
                            Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {
                                if let Some(rp) = res_param
                                    && mark_reg_unknown(&mut reg_flow, fidx, rp)
                                {
                                    changed = true;
                                }
                            }
                        }
                    }
                    Terminator::Branch { .. } | Terminator::Unreachable => {}
                }
            }
        }
    }

    let mut bad_sites: BTreeSet<usize> = BTreeSet::new();
    let mut strict_uses = BTreeSet::new();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); sites.len()];

    let link_set = |set: &BTreeSet<usize>, adj: &mut [BTreeSet<usize>]| {
        if let Some(&first) = set.first() {
            for &other in set.iter().skip(1) {
                if let Some(a) = adj.get_mut(first) {
                    a.insert(other);
                }
                if let Some(b) = adj.get_mut(other) {
                    b.insert(first);
                }
            }
        }
    };

    let mark_reg_bad =
        |bad_s: &mut BTreeSet<usize>, bad_r: &mut BTreeSet<usize>, fidx: usize, reg: Register| {
            if let Some(rf) = flow_of(&reg_flow, fidx, reg) {
                bad_s.extend(&rf.sites);
                bad_r.extend(&rf.rec_sites);
            }
        };

    for fidx in 0..fn_count {
        let Some(func) = program.functions.get(fidx) else {
            continue;
        };
        if let Some(rfs) = reg_flow.get(fidx) {
            for rf in rfs {
                if !rf.sites.is_empty() {
                    link_set(&rf.sites, &mut adj);
                }
            }
        }
        if let Some(rf) = ret_flow.get(fidx) {
            if !rf.sites.is_empty() {
                link_set(&rf.sites, &mut adj);
                if rf.unknown || external_roots.contains(&fidx) {
                    bad_sites.extend(&rf.sites);
                }
            }
            if !rf.rec_sites.is_empty() && (rf.unknown || external_roots.contains(&fidx)) {
                bad_recs.extend(&rf.rec_sites);
            }
        }

        for block in &func.blocks {
            for (dst, inst) in &block.instructions {
                if rec_by_def.contains_key(&(fidx, *dst)) && managed_fields(inst).is_some() {
                    continue;
                }
                if matches!(
                    inst,
                    Instruction::RuntimeCall {
                        op: RuntimeOp::SretCopy,
                        ..
                    }
                ) {
                    continue;
                }
                inst.visit_reads(|r| mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, r));
            }
            if let Some(term) = &block.terminator {
                match term {
                    Terminator::Jump(_, _) | Terminator::Return(_) | Terminator::Unreachable => {}
                    Terminator::Branch { condition, .. } => {
                        mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *condition);
                    }
                    Terminator::Invoke {
                        target, arguments, ..
                    } => match target {
                        Target::Function(_) | Target::FunctionWithEnv { .. } => {
                            if let Target::FunctionWithEnv { environment, .. } = target {
                                mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *environment);
                            }
                        }
                        Target::Indirect {
                            address,
                            environment,
                        } => {
                            let matched = indirect_sites
                                .get(fidx)
                                .and_then(|list| list.iter().find(|s| s.env_reg == *environment));
                            if let Some(isite) = matched {
                                if let Some(cf) = flow_of(&reg_flow, fidx, isite.cls_reg) {
                                    if cf.unknown {
                                        bad_sites.extend(&cf.sites);
                                    }
                                    if func.mem_policy.is_strict() {
                                        strict_uses.extend(cf.sites.iter().copied());
                                    }
                                    for &sidx in &cf.sites {
                                        if sites
                                            .get(sidx)
                                            .is_some_and(|s| s.arity != arguments.len())
                                        {
                                            bad_sites.insert(sidx);
                                        }
                                    }
                                }
                            } else {
                                mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *address);
                                mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *environment);
                                for &arg in arguments {
                                    mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, arg);
                                }
                            }
                        }
                        Target::Runtime(RuntimeOp::ClosureAddress) => {
                            if let [cls_reg, _] = arguments.as_slice()
                                && let Some(cf) = flow_of(&reg_flow, fidx, *cls_reg)
                                && cf.unknown
                            {
                                bad_sites.extend(&cf.sites);
                            }
                        }
                        Target::Runtime(RuntimeOp::ClosureEnvironment) => {
                            if let [cls_reg] = arguments.as_slice()
                                && let Some(cf) = flow_of(&reg_flow, fidx, *cls_reg)
                                && cf.unknown
                            {
                                bad_sites.extend(&cf.sites);
                            }
                        }
                        Target::Runtime(op @ (RuntimeOp::Store | RuntimeOp::RecordSet)) => {
                            if let [obj, idx_reg, val_reg] = arguments.as_slice() {
                                mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *idx_reg);
                                let constructor = slot_index(fidx, *op, idx_reg).is_some()
                                    && (env_tuple_sites.contains_key(&(FunctionId(fidx), *obj))
                                        || rec_by_def
                                            .get(&(fidx, *obj))
                                            .is_some_and(|ridx| !bad_recs.contains(ridx)));
                                if !constructor {
                                    mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *obj);
                                    mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *val_reg);
                                }
                            }
                        }
                        Target::Runtime(op @ (RuntimeOp::Load | RuntimeOp::RecordGet)) => {
                            if let [obj, idx_reg] = arguments.as_slice() {
                                mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *idx_reg);
                                let ok_get = slot_index(fidx, *op, idx_reg).is_some()
                                    && flow_of(&reg_flow, fidx, *obj)
                                        .is_some_and(|rf| !rf.unknown && rf.sites.is_empty());
                                if !ok_get {
                                    mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, *obj);
                                }
                            }
                        }
                        Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {
                            for &arg in arguments {
                                mark_reg_bad(&mut bad_sites, &mut bad_recs, fidx, arg);
                            }
                        }
                    },
                }
            }
        }
    }

    // Propagate `bad_recs` downwards into any nested `rec_sites` and `sites` stored inside them.
    let mut rec_work: VecDeque<usize> = bad_recs.iter().copied().collect();
    while let Some(ridx) = rec_work.pop_front() {
        for (&(r, _slot), rf) in &rec_slot_flow {
            if r == ridx {
                bad_sites.extend(&rf.sites);
                for &child_r in &rf.rec_sites {
                    if bad_recs.insert(child_r) {
                        rec_work.push_back(child_r);
                    }
                }
            }
        }
    }

    // Reject capture / record-field cycles across combined ClosureSite + AggregateSite graph.
    let total_nodes = sites.len() + rec_sites.len();
    let mut graph_edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); total_nodes];
    for (&(env, _slot), rf) in &env_slot_flow {
        if let Environment::Closure(sidx) = env
            && let Some(edges) = graph_edges.get_mut(sidx)
        {
            edges.extend(&rf.sites);
            for &r in &rf.rec_sites {
                edges.insert(sites.len() + r);
            }
        }
    }
    for (&(ridx, _slot), rf) in &rec_slot_flow {
        if let Some(edges) = graph_edges.get_mut(sites.len() + ridx) {
            edges.extend(&rf.sites);
            for &r in &rf.rec_sites {
                edges.insert(sites.len() + r);
            }
        }
    }
    for start in 0..total_nodes {
        let mut seen = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if let Some(edges) = graph_edges.get(cur) {
                for &next in edges {
                    if next == start {
                        if start < sites.len() {
                            bad_sites.insert(start);
                        } else {
                            bad_recs.insert(start - sites.len());
                        }
                    } else if seen.insert(next) {
                        stack.push(next);
                    }
                }
            }
        }
    }

    // Re-propagate any newly discovered cyclic `bad_recs` into `bad_sites`.
    let mut rec_work2: VecDeque<usize> = bad_recs.iter().copied().collect();
    while let Some(ridx) = rec_work2.pop_front() {
        for (&(r, _slot), rf) in &rec_slot_flow {
            if r == ridx {
                bad_sites.extend(&rf.sites);
                for &child_r in &rf.rec_sites {
                    if bad_recs.insert(child_r) {
                        rec_work2.push_back(child_r);
                    }
                }
            }
        }
    }

    let mut work: VecDeque<usize> = bad_sites.iter().copied().collect();
    while let Some(s) = work.pop_front() {
        if let Some(nbs) = adj.get(s) {
            for &nb in nbs {
                if bad_sites.insert(nb) {
                    work.push_back(nb);
                }
            }
        }
    }

    let mut defunc_sites: BTreeSet<usize> = BTreeSet::new();
    let mut visited_comp = vec![false; sites.len()];
    for start in 0..sites.len() {
        if visited_comp.get(start).copied().unwrap_or(true) {
            continue;
        }
        let mut comp = Vec::new();
        let mut q = VecDeque::new();
        if let Some(v) = visited_comp.get_mut(start) {
            *v = true;
        }
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            comp.push(u);
            if let Some(nbs) = adj.get(u) {
                for &v in nbs {
                    if !visited_comp.get(v).copied().unwrap_or(true) {
                        if let Some(slot) = visited_comp.get_mut(v) {
                            *slot = true;
                        }
                        q.push_back(v);
                    }
                }
            }
        }
        let any_bad = comp.iter().any(|s| bad_sites.contains(s));
        let wants_nogc = program.no.is_nogc()
            || comp.iter().any(|s| strict_uses.contains(s))
            || comp.iter().any(|&s| {
                sites.get(s).is_some_and(|site| {
                    program
                        .functions
                        .get(site.creator_fn.0)
                        .is_some_and(|f| f.mem_policy.is_strict())
                        || program
                            .functions
                            .get(site.target_fn.0)
                            .is_some_and(|f| f.mem_policy.is_strict())
                })
            });
        if !any_bad && wants_nogc {
            defunc_sites.extend(comp);
        }
    }

    if defunc_sites.is_empty() {
        return BTreeSet::new();
    }

    // Identify valid read-only closure records (transitively holding at least one defunc closure
    // and no bad/non-defunc closures).
    let mut defunc_recs: BTreeSet<usize> = BTreeSet::new();
    loop {
        let mut grew = false;
        for ridx in 0..rec_sites.len() {
            if bad_recs.contains(&ridx) || defunc_recs.contains(&ridx) {
                continue;
            }
            let mut has_defunc_field = false;
            let mut valid = true;
            for (&(r, _slot), rf) in &rec_slot_flow {
                if r != ridx {
                    continue;
                }
                if !rf.sites.is_empty() {
                    if rf.sites.iter().all(|s| defunc_sites.contains(s)) {
                        has_defunc_field = true;
                    } else {
                        valid = false;
                        break;
                    }
                }
                if !rf.rec_sites.is_empty() {
                    if rf.rec_sites.iter().all(|cr| defunc_recs.contains(cr)) {
                        has_defunc_field = true;
                    } else if rf.rec_sites.iter().any(|cr| bad_recs.contains(cr)) {
                        valid = false;
                        break;
                    }
                }
            }
            if valid && has_defunc_field {
                defunc_recs.insert(ridx);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }

    let (site_bytes, rec_bytes) = compute_exact_bytes(
        program,
        &sites,
        &rec_sites,
        &defunc_sites,
        &defunc_recs,
        &reg_flow,
        &const_ints,
        &const_u64s,
    );

    let mut site_tags: HashMap<usize, u32> = HashMap::new();
    for &sidx in &defunc_sites {
        let tag_id = u32::try_from(program.tag_names.len()).unwrap_or(u32::MAX);
        program.tag_names.push(format!("__defunc_site_{sidx}"));
        site_tags.insert(sidx, tag_id);
    }

    let mut dirty = BTreeSet::new();

    // Rewrite 1 (before block splits): indirect call sites -> direct / `IsTagId` dispatch,
    // emitting `Load(cls, 0)` ONLY for capturing sites and `Handle(0)` for zero-capture sites.
    for (fidx, isites) in indirect_sites.into_iter().enumerate() {
        for isite in isites {
            let Some(rf) = flow_of(&reg_flow, fidx, isite.cls_reg) else {
                continue;
            };
            if !rf.is_closed_known_closures() || !rf.sites.iter().all(|s| defunc_sites.contains(s))
            {
                continue;
            }
            let targets: Vec<(u32, FunctionId, bool)> = rf
                .sites
                .iter()
                .filter_map(|&sidx| {
                    let site = sites.get(sidx)?;
                    Some((*site_tags.get(&sidx)?, site.target_fn, site.env_is_ptr))
                })
                .collect();
            if targets.is_empty() {
                continue;
            }
            let Some(func) = program.functions.get_mut(fidx) else {
                continue;
            };

            let all_need_env = targets.iter().all(|&(_, _, env_is_ptr)| env_is_ptr);
            let none_need_env = targets.iter().all(|&(_, _, env_is_ptr)| !env_is_ptr);

            let unit_reg = alloc_reg(func, MirTy::Unit);
            if let Some(addr_blk) = func.blocks.get_mut(isite.addr_block.0) {
                addr_blk
                    .instructions
                    .push((unit_reg, Instruction::Handle(0)));
                addr_blk.terminator = Some(Terminator::Jump(isite.addr_normal, vec![unit_reg]));
            }

            if all_need_env {
                let zero_reg = alloc_reg(func, MirTy::SmallInt);
                if let Some(env_blk) = func.blocks.get_mut(isite.env_block.0) {
                    env_blk
                        .instructions
                        .push((zero_reg, Instruction::ConstSmallInt(0)));
                    if let Some(Terminator::Invoke {
                        target, arguments, ..
                    }) = &mut env_blk.terminator
                    {
                        *target = Target::Runtime(RuntimeOp::Load);
                        *arguments = vec![isite.cls_reg, zero_reg];
                    }
                }
            } else {
                let unit_env = alloc_reg(func, MirTy::Unit);
                if let Some(env_blk) = func.blocks.get_mut(isite.env_block.0) {
                    env_blk
                        .instructions
                        .push((unit_env, Instruction::Handle(0)));
                    env_blk.terminator = Some(Terminator::Jump(isite.env_normal, vec![unit_env]));
                }
            }

            let Some(Terminator::Invoke {
                arguments,
                normal,
                unwind,
                cleanup,
                keep_result,
                ..
            }) = func
                .blocks
                .get_mut(isite.call_block.0)
                .and_then(|b| b.terminator.take())
            else {
                continue;
            };

            let emit_arm_call = |func: &mut Function,
                                 blk_id: BlockId,
                                 target_fn: FunctionId,
                                 env_is_ptr: bool,
                                 args: Vec<Register>| {
                if all_need_env || !env_is_ptr {
                    if let Some(blk) = func.blocks.get_mut(blk_id.0) {
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::FunctionWithEnv {
                                function: target_fn,
                                environment: isite.env_reg,
                            },
                            arguments: args,
                            normal,
                            unwind,
                            cleanup,
                            keep_result,
                        });
                    }
                } else {
                    // Mixed dispatch: load env slot 0 only on this capturing arm.
                    let zero_reg = alloc_reg(func, MirTy::SmallInt);
                    let loaded_env = alloc_reg(func, MirTy::Any);
                    let call_arm_block = BlockId(func.blocks.len());
                    if let Some(blk) = func.blocks.get_mut(blk_id.0) {
                        blk.instructions
                            .push((zero_reg, Instruction::ConstSmallInt(0)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(RuntimeOp::Load),
                            arguments: vec![isite.cls_reg, zero_reg],
                            normal: call_arm_block,
                            unwind,
                            cleanup: false,
                            keep_result: true,
                        });
                    }
                    func.blocks.push(Block {
                        params: vec![loaded_env],
                        instructions: Vec::new(),
                        terminator: Some(Terminator::Invoke {
                            target: Target::FunctionWithEnv {
                                function: target_fn,
                                environment: loaded_env,
                            },
                            arguments: args,
                            normal,
                            unwind,
                            cleanup,
                            keep_result,
                        }),
                        source_loc: None,
                    });
                }
            };

            let _ = none_need_env;
            if let [(_, target_fn, env_is_ptr)] = targets.as_slice() {
                emit_arm_call(func, isite.call_block, *target_fn, *env_is_ptr, arguments);
            } else {
                let mut cur_block = isite.call_block;
                for (i, &(tag_id, target_fn, env_is_ptr)) in targets.iter().enumerate() {
                    let is_last = i + 1 == targets.len();
                    if is_last {
                        emit_arm_call(func, cur_block, target_fn, env_is_ptr, arguments.clone());
                    } else {
                        let tag_reg = alloc_reg(func, MirTy::RawU64);
                        let cond_reg = alloc_reg(func, MirTy::Bool);
                        let arm_block = BlockId(func.blocks.len());
                        let next_block = BlockId(func.blocks.len() + 1);
                        if let Some(blk) = func.blocks.get_mut(cur_block.0) {
                            blk.instructions
                                .push((tag_reg, Instruction::RawU64(u64::from(tag_id))));
                            blk.instructions.push((
                                cond_reg,
                                Instruction::RuntimeCall {
                                    op: RuntimeOp::IsTagId,
                                    arguments: vec![isite.cls_reg, tag_reg],
                                },
                            ));
                            blk.terminator = Some(Terminator::Branch {
                                condition: cond_reg,
                                yes: arm_block,
                                no: next_block,
                            });
                        }
                        func.blocks.push(Block {
                            params: Vec::new(),
                            instructions: Vec::new(),
                            terminator: None,
                            source_loc: None,
                        });
                        func.blocks.push(Block {
                            params: Vec::new(),
                            instructions: Vec::new(),
                            terminator: None,
                            source_loc: None,
                        });
                        emit_arm_call(func, arm_block, target_fn, env_is_ptr, arguments.clone());
                        cur_block = next_block;
                    }
                }
            }
            dirty.insert(FunctionId(fidx));
        }
    }

    // Rewrite 1b: standalone `ClosureAddress` sites (for example, `&no(up)` C FFI pointers)
    // -> static `FunctionAddress` or `IsTagId` dispatch returning `MirTy::RawFnPtr`.
    for (fidx, asites) in standalone_addr_sites.into_iter().enumerate() {
        for asite in asites {
            let Some(rf) = flow_of(&reg_flow, fidx, asite.cls_reg) else {
                continue;
            };
            if !rf.is_closed_known_closures() || !rf.sites.iter().all(|s| defunc_sites.contains(s))
            {
                continue;
            }
            let targets: Vec<(u32, FunctionId)> = rf
                .sites
                .iter()
                .filter_map(|&sidx| Some((*site_tags.get(&sidx)?, sites.get(sidx)?.target_fn)))
                .collect();
            if targets.is_empty() {
                continue;
            }
            let Some(func) = program.functions.get_mut(fidx) else {
                continue;
            };
            if let [(_, target_fn)] = targets.as_slice() {
                let addr_reg = alloc_reg(func, MirTy::RawFnPtr);
                if let Some(blk) = func.blocks.get_mut(asite.addr_block.0) {
                    blk.instructions
                        .push((addr_reg, Instruction::FunctionAddress(*target_fn)));
                    blk.terminator = Some(Terminator::Jump(asite.addr_normal, vec![addr_reg]));
                }
            } else {
                let mut cur_block = asite.addr_block;
                for (i, &(tag_id, target_fn)) in targets.iter().enumerate() {
                    let is_last = i + 1 == targets.len();
                    if is_last {
                        let addr_reg = alloc_reg(func, MirTy::RawFnPtr);
                        if let Some(blk) = func.blocks.get_mut(cur_block.0) {
                            blk.instructions
                                .push((addr_reg, Instruction::FunctionAddress(target_fn)));
                            blk.terminator =
                                Some(Terminator::Jump(asite.addr_normal, vec![addr_reg]));
                        }
                    } else {
                        let tag_reg = alloc_reg(func, MirTy::RawU64);
                        let cond_reg = alloc_reg(func, MirTy::Bool);
                        let addr_reg = alloc_reg(func, MirTy::RawFnPtr);
                        let arm_block = BlockId(func.blocks.len());
                        let next_block = BlockId(func.blocks.len() + 1);
                        if let Some(blk) = func.blocks.get_mut(cur_block.0) {
                            blk.instructions
                                .push((tag_reg, Instruction::RawU64(u64::from(tag_id))));
                            blk.instructions.push((
                                cond_reg,
                                Instruction::RuntimeCall {
                                    op: RuntimeOp::IsTagId,
                                    arguments: vec![asite.cls_reg, tag_reg],
                                },
                            ));
                            blk.terminator = Some(Terminator::Branch {
                                condition: cond_reg,
                                yes: arm_block,
                                no: next_block,
                            });
                        }
                        func.blocks.push(Block {
                            params: Vec::new(),
                            instructions: vec![(addr_reg, Instruction::FunctionAddress(target_fn))],
                            terminator: Some(Terminator::Jump(asite.addr_normal, vec![addr_reg])),
                            source_loc: None,
                        });
                        func.blocks.push(Block {
                            params: Vec::new(),
                            instructions: Vec::new(),
                            terminator: None,
                            source_loc: None,
                        });
                        cur_block = next_block;
                    }
                }
            }
            dirty.insert(FunctionId(fidx));
        }
    }

    // Rewrite 2: creation sites `RuntimeOp::Closure` -> immediate unit tag (zero-capture)
    // or `StackCompositeInit { Tag, len: 1, ptr_mask: 1 }` + `Store` (capturing).
    let mut sites_by_fn_block: BTreeMap<(usize, BlockId), Vec<usize>> = BTreeMap::new();
    for &sidx in &defunc_sites {
        if let Some(s) = sites.get(sidx) {
            sites_by_fn_block
                .entry((s.creator_fn.0, s.block))
                .or_default()
                .push(sidx);
        }
    }
    for ((fidx, bid), mut block_sites) in sites_by_fn_block {
        block_sites.sort_by(|a, b| {
            let ia = sites.get(*a).map_or(0, |s| s.inst_idx);
            let ib = sites.get(*b).map_or(0, |s| s.inst_idx);
            ib.cmp(&ia)
        });
        let Some(func) = program.functions.get_mut(fidx) else {
            continue;
        };
        let mut fail_block_cache: Option<BlockId> = None;
        for sidx in block_sites {
            let Some(site) = sites.get(sidx) else {
                continue;
            };
            let Some(&tag_id) = site_tags.get(&sidx) else {
                continue;
            };
            if !site.env_is_ptr {
                if let Some(blk) = func.blocks.get_mut(bid.0)
                    && let Some(slot) = blk.instructions.get_mut(site.inst_idx)
                {
                    *slot = (
                        site.dst_reg,
                        Instruction::Handle((u64::from(tag_id) << 3) | 4),
                    );
                }
                continue;
            }
            if !func.mem_policy.is_strict() {
                // A managed factory keeps a traced environment on the heap.
                // A strict consumer only reads its tag and payload.
                let tag = alloc_reg(func, MirTy::RawU64);
                if let Some(block) = func.blocks.get_mut(bid.0)
                    && let Some(slot) = block.instructions.get_mut(site.inst_idx)
                {
                    *slot = (
                        site.dst_reg,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::Tag1,
                            arguments: vec![tag, site.env_reg],
                        },
                    );
                    block
                        .instructions
                        .insert(site.inst_idx, (tag, Instruction::RawU64(u64::from(tag_id))));
                }
                continue;
            }
            let fail_block =
                *fail_block_cache.get_or_insert_with(|| find_or_create_fail_block(func));
            let zero_reg = alloc_reg(func, MirTy::SmallInt);
            let tail_block = BlockId(func.blocks.len());
            let Some(blk) = func.blocks.get_mut(bid.0) else {
                continue;
            };
            let Some(slot) = blk.instructions.get_mut(site.inst_idx) else {
                continue;
            };
            *slot = (
                site.dst_reg,
                Instruction::StackCompositeInit {
                    kind: StackCompositeKind::Tag,
                    len: 1,
                    aux: tag_id,
                    ptr_mask: 1,
                },
            );
            let tail_insts = blk.instructions.split_off(site.inst_idx + 1);
            let tail_term = blk.terminator.take();
            blk.instructions
                .push((zero_reg, Instruction::ConstSmallInt(0)));
            blk.terminator = Some(Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::Store),
                arguments: vec![site.dst_reg, zero_reg, site.env_reg],
                normal: tail_block,
                unwind: fail_block,
                cleanup: false,
                keep_result: false,
            });
            func.blocks.push(Block {
                params: Vec::new(),
                instructions: tail_insts,
                terminator: tail_term,
                source_loc: None,
            });
        }
        dirty.insert(FunctionId(fidx));
    }

    // Mark closure-returning and closure-record-returning functions with exact `pending_sret_bytes`.
    for (fidx, rf) in ret_flow.iter().enumerate() {
        if rf.unknown {
            continue;
        }
        let mut needed = 0u32;
        if !rf.sites.is_empty() && rf.sites.iter().all(|s| defunc_sites.contains(s)) {
            let max_cls = rf
                .sites
                .iter()
                .filter_map(|&sidx| site_bytes.get(sidx).copied())
                .max()
                .unwrap_or(0);
            needed = needed.max(max_cls);
        }
        if !rf.rec_sites.is_empty() && rf.rec_sites.iter().all(|r| defunc_recs.contains(r)) {
            let max_rec = rf
                .rec_sites
                .iter()
                .filter_map(|&ridx| rec_bytes.get(ridx).copied())
                .max()
                .unwrap_or(0);
            needed = needed.max(max_rec);
        }
        if needed > 0
            && let Some(func) = program.functions.get_mut(fidx)
            && func.sret_bytes == 0
        {
            func.pending_sret_bytes = func.pending_sret_bytes.max(needed);
            dirty.insert(FunctionId(fidx));
        }
    }

    dirty
}

/// An opaque managed closure has a fixed calling convention. Route its
/// indirect entry through a managed caller so normal direct-call lowering
/// can supply the strict body's stack buffer and promote the result. The
/// strict body itself must never allocate a managed object or return a
/// dangling pointer. Closed calls were already resolved above.
fn managed_callback_entry(target: FunctionId, body: &Function) -> Function {
    let params: Vec<_> = (0..body.arity).map(Register).collect();
    let env = Register(body.arity);
    let value = Register(body.arity + 1);
    let unit = Register(body.arity + 2);
    let mut reg_types = vec![MirTy::Any; body.arity + 2];
    reg_types.push(MirTy::Unit);
    let source_loc = body.source_loc;
    Function {
        name: format!("{}:managed_callback", body.name),
        symbol: format!("{}_managed_callback", body.symbol),
        source_loc,
        arity: body.arity,
        param_abi: vec![crate::ScalarAbi::Value; body.arity],
        wide_int_params: Vec::new(),
        ret_abi: crate::ScalarAbi::Value,
        registers: reg_types.len(),
        reg_types,
        reg_domains: Vec::new(),
        stack_slots: Vec::new(),
        inline_always: false,
        nounwind: false,
        sret_bytes: 0,
        pending_sret_bytes: 0,
        mem_policy: crate::MemPolicy::Managed,
        draft_root_shapes: Vec::new(),
        blocks: vec![
            Block {
                params: params.clone(),
                instructions: vec![(env, Instruction::Environment)],
                terminator: Some(Terminator::Invoke {
                    target: Target::FunctionWithEnv {
                        function: target,
                        environment: env,
                    },
                    arguments: params,
                    normal: BlockId(1),
                    unwind: BlockId(2),
                    cleanup: false,
                    keep_result: true,
                }),
                source_loc,
            },
            Block {
                params: vec![value],
                instructions: Vec::new(),
                terminator: Some(Terminator::Return(value)),
                source_loc,
            },
            Block {
                params: Vec::new(),
                instructions: vec![(unit, Instruction::Handle(0))],
                terminator: Some(Terminator::Return(unit)),
                source_loc,
            },
        ],
    }
}

fn adapt_escaping_callbacks(program: &mut Program) {
    if program.no.is_nogc()
        || program.target.is_c()
        || program.target.is_js()
        || program.target.is_py()
    {
        return;
    }
    let mut adapters = BTreeMap::new();
    let mut wrappers = Vec::new();
    let base = program.functions.len();
    let strict: BTreeSet<_> = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, body)| {
            body.mem_policy.is_strict()
                && body.sret_bytes == 0
                && (body.pending_sret_bytes > 0 || body.reg_types.contains(&MirTy::F64))
        })
        .map(|(i, _)| FunctionId(i))
        .collect();
    for func in &mut program.functions {
        if func.mem_policy.is_strict() {
            continue;
        }
        let addresses: BTreeSet<_> = func
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter_map(|(_, inst)| match inst {
                Instruction::RuntimeCall {
                    op: RuntimeOp::Closure,
                    arguments,
                } => arguments.first().copied(),
                _ => None,
            })
            .collect();
        if addresses.is_empty() {
            continue;
        }
        for block in &mut func.blocks {
            for (reg, inst) in &mut block.instructions {
                if let Instruction::FunctionAddress(fid) = inst
                    && addresses.contains(reg)
                    && strict.contains(fid)
                {
                    *fid = *adapters.entry(*fid).or_insert_with(|| {
                        wrappers.push(*fid);
                        FunctionId(base + wrappers.len() - 1)
                    });
                }
            }
        }
    }
    for target in wrappers {
        let body = program
            .functions
            .get(target.0)
            .unwrap_or_else(|| lang_source::ice!("missing strict callback body"));
        program.functions.push(managed_callback_entry(target, body));
    }
}

/// Upgrades every function with `sret_bytes == 0 && pending_sret_bytes > 0` whose call sites
/// are all direct (`Target::Function` / `Target::FunctionWithEnv`) to pass a hidden caller
/// `StackSretBuf` parameter and copy return values via `RuntimeOp::SretCopy`.
pub(crate) fn apply_pending_sret(program: &mut Program) -> BTreeSet<FunctionId> {
    adapt_escaping_callbacks(program);
    let mut addr_taken: BTreeSet<FunctionId> = BTreeSet::new();
    for func in &program.functions {
        for bid in func.rpo() {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                if let Instruction::FunctionAddress(fid) = inst {
                    addr_taken.insert(*fid);
                }
            }
        }
    }
    addr_taken.insert(program.entry);
    for exp in &program.exports {
        addr_taken.insert(exp.function);
    }

    let mut to_upgrade: BTreeMap<FunctionId, u32> = BTreeMap::new();
    for (fidx, func) in program.functions.iter().enumerate() {
        let fid = FunctionId(fidx);
        if func.sret_bytes == 0 && func.pending_sret_bytes > 0 && !addr_taken.contains(&fid) {
            to_upgrade.insert(fid, round_up_8(func.pending_sret_bytes));
        }
    }

    if to_upgrade.is_empty() {
        return BTreeSet::new();
    }

    let mut dirty = BTreeSet::new();

    for (&fid, &bytes) in &to_upgrade {
        let Some(func) = program.functions.get_mut(fid.0) else {
            continue;
        };
        let sret_reg = alloc_reg(func, MirTy::RawU64);
        func.sret_bytes = bytes;
        func.pending_sret_bytes = 0;
        func.arity += 1;
        func.param_abi.push(crate::ScalarAbi::Value);
        if let Some(entry) = func.blocks.first_mut() {
            entry.params.push(sret_reg);
        }
        let block_count = func.blocks.len();
        for bidx in 0..block_count {
            if let Some(Terminator::Return(ret_val)) =
                func.blocks.get(bidx).and_then(|b| b.terminator.as_ref())
            {
                let ret_val = *ret_val;
                let copied = alloc_reg(func, MirTy::Any);
                if let Some(blk) = func.blocks.get_mut(bidx) {
                    blk.instructions.push((
                        copied,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::SretCopy,
                            arguments: vec![sret_reg, ret_val],
                        },
                    ));
                    blk.terminator = Some(Terminator::Return(copied));
                }
            }
        }
        dirty.insert(fid);
    }

    let fn_count = program.functions.len();
    for fidx in 0..fn_count {
        let mut call_sites: Vec<(BlockId, u32)> = Vec::new();
        if let Some(caller) = program.functions.get(fidx) {
            for (bidx, block) in caller.blocks.iter().enumerate() {
                if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                    let callee = match target {
                        Target::Function(fid) | Target::FunctionWithEnv { function: fid, .. } => {
                            Some(*fid)
                        }
                        _ => None,
                    };
                    if let Some(fid) = callee
                        && let Some(&bytes) = to_upgrade.get(&fid)
                    {
                        call_sites.push((BlockId(bidx), bytes));
                    }
                }
            }
        }
        if call_sites.is_empty() {
            continue;
        }
        let Some(caller) = program.functions.get_mut(fidx) else {
            continue;
        };
        let (arena_depths, _) = crate::domains::compute_arena_depths(caller);
        let caller_needs_gc_clone = !caller.mem_policy.is_strict();
        for (bid, bytes) in call_sites {
            let buf_reg = alloc_reg(caller, MirTy::RawU64);
            if let Some(entry) = caller.blocks.first_mut() {
                entry
                    .instructions
                    .push((buf_reg, Instruction::StackSretBuf(bytes)));
            }
            let in_arena = arena_depths.get(&bid).copied().unwrap_or(0) > 0;
            let next_block_id = BlockId(caller.blocks.len());
            let mut bridge_info: Option<(BlockId, BlockId)> = None;
            if let Some(Terminator::Invoke {
                arguments,
                normal,
                unwind,
                keep_result,
                ..
            }) = caller
                .blocks
                .get_mut(bid.0)
                .and_then(|b| b.terminator.as_mut())
            {
                arguments.push(buf_reg);
                if caller_needs_gc_clone && !in_arena && *keep_result {
                    let old_normal = *normal;
                    let unwind_blk = *unwind;
                    *normal = next_block_id;
                    bridge_info = Some((old_normal, unwind_blk));
                }
            }
            if let Some((old_normal, unwind_blk)) = bridge_info {
                let raw_ret = alloc_reg(caller, MirTy::Any);
                let loc = caller.blocks.get(bid.0).and_then(|b| b.source_loc);
                caller.blocks.push(crate::Block {
                    params: vec![raw_ret],
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Invoke {
                        target: Target::Runtime(RuntimeOp::PromoteToGc),
                        arguments: vec![raw_ret],
                        normal: old_normal,
                        unwind: unwind_blk,
                        cleanup: false,
                        keep_result: true,
                    }),
                    source_loc: loc,
                });
            }
        }
        dirty.insert(FunctionId(fidx));
    }

    dirty
}
