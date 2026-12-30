//! Pure compile-time static `derive` optimization (zero runtime RC, zero implicit Drop):
//!
//! - **Tier 1 (Static Uniqueness In-Place Reuse)**: When `DraftBegin(base)` consumes a locally
//!   fresh, non-escaping aggregate that is strictly dead on ALL normal and unwind/defer paths
//!   after `DraftBegin`, and the `derive` body performs only root-level reads/writes without
//!   mutating any loaded child object or invoking `@ctl`, elides `DraftBegin`/`Read`/`Commit`/
//!   `Abort` completely and mutates `base` in place.
//! - **Tier 2 (Draft-Table Bypass)**: When `base` is still live (e.g. function parameter or
//!   observed after `derive` / inside `Panic::recover` / `defer`), the target is not C11 /
//!   strict flat, and the root is a closed `Record` or `Tuple` (`len <= 16`) with strictly
//!   root-level field/slot writes, replaces the runtime draft table with a direct shallow copy
//!   of the root (`RecordNew`/`Record1..4` + `RecordGet/Set`/`F64` or `Tuple*` + `Load`/`Store`),
//!   eliminating `BoxedObj::Draft` and `draft_nodes` completely while keeping `base` untouched
//!   on both normal completion and panic unwind.

use std::collections::{BTreeSet, HashMap, VecDeque};

use super::{
    Block, BlockId, DraftOp, DraftRootShape, Function, FunctionId, Instruction, MirTy, Program,
    Register, RuntimeOp, Target, Terminator,
};

const MAX_DERIVE_ROUNDS: usize = 8;
const MAX_SHALLOW_COPY_LEN: usize = 16;

pub(crate) fn optimize_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let mut dirty = BTreeSet::new();
    let allow_tier2_target = !program.target.is_c();
    let shapes = program.record_shapes.clone();
    for (idx, func) in program.functions.iter_mut().enumerate() {
        if optimize_function(func, &shapes, allow_tier2_target) {
            dirty.insert(FunctionId(idx));
        }
    }
    dirty
}

fn optimize_function(
    func: &mut Function,
    shapes: &[Vec<(String, bool)>],
    allow_tier2_target: bool,
) -> bool {
    let mut any_changed = false;
    for _ in 0..MAX_DERIVE_ROUNDS {
        if !optimize_one_draft(func, shapes, allow_tier2_target) {
            break;
        }
        any_changed = true;
    }
    any_changed
}

struct DraftSite {
    begin_block: BlockId,
    begin_normal: BlockId,
    begin_unwind: BlockId,
    base: Register,
    token: Register,
    read_block: BlockId,
    read_normal: BlockId,
    copy: Register,
    region_blocks: BTreeSet<BlockId>,
    commit_blocks: Vec<(BlockId, BlockId, bool)>,
    abort_blocks: Vec<(BlockId, BlockId, bool)>,
}

fn alloc_reg(func: &mut Function, ty: MirTy) -> Register {
    let r = Register(func.registers);
    func.registers += 1;
    func.reg_types.push(ty);
    r
}

fn collect_consts(func: &Function) -> (HashMap<Register, usize>, HashMap<Register, u64>) {
    let mut const_int = HashMap::new();
    let mut const_u64 = HashMap::new();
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
                _ => {}
            }
        }
    }
    (const_int, const_u64)
}

fn build_preds_and_succs(
    func: &Function,
    order: &[BlockId],
) -> (
    HashMap<BlockId, Vec<BlockId>>,
    HashMap<BlockId, Vec<BlockId>>,
) {
    let live: BTreeSet<BlockId> = order.iter().copied().collect();
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    let mut succs: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    for &bid in order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        if let Some(term) = &block.terminator {
            let mut list = Vec::new();
            for s in term.successors() {
                if live.contains(&s) && !list.contains(&s) {
                    list.push(s);
                    preds.entry(s).or_default().push(bid);
                }
            }
            succs.insert(bid, list);
        }
    }
    (preds, succs)
}

fn find_draft_sites(
    func: &Function,
    order: &[BlockId],
    preds: &HashMap<BlockId, Vec<BlockId>>,
) -> Vec<DraftSite> {
    let mut sites = Vec::new();
    for &bid in order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        let Some(Terminator::Invoke {
            target: Target::Draft(DraftOp::Begin),
            arguments,
            normal: begin_normal,
            unwind: begin_unwind,
            cleanup: false,
            keep_result: true,
        }) = &block.terminator
        else {
            continue;
        };
        let [base] = arguments.as_slice() else {
            continue;
        };
        let Some(&token) = func
            .blocks
            .get(begin_normal.0)
            .and_then(|b| b.params.first())
        else {
            continue;
        };
        // `begin_normal` must have `bid` as its sole predecessor so anything inserted
        // at `bid` strictly dominates `begin_normal` and the entire draft region.
        if preds.get(begin_normal).map(Vec::as_slice) != Some(&[bid]) {
            continue;
        }
        // Locate the single `DraftRead(token)` in `begin_normal` (or reachable directly).
        let Some(read_blk) = func.blocks.get(begin_normal.0) else {
            continue;
        };
        let Some(Terminator::Invoke {
            target: Target::Draft(DraftOp::Read),
            arguments: read_args,
            normal: read_normal,
            cleanup: false,
            keep_result: true,
            ..
        }) = &read_blk.terminator
        else {
            continue;
        };
        if read_args.as_slice() != [token] {
            continue;
        }
        let Some(&copy) = func
            .blocks
            .get(read_normal.0)
            .and_then(|b| b.params.first())
        else {
            continue;
        };
        let read_block = *begin_normal;

        // Verify all uses of `token` across the entire function are solely `DraftRead`,
        // `DraftCommit`, or `DraftAbort`.
        let mut token_valid = true;
        let mut commit_blocks = Vec::new();
        let mut abort_blocks = Vec::new();
        for &b in order {
            let Some(blk) = func.blocks.get(b.0) else {
                continue;
            };
            for (_, inst) in &blk.instructions {
                inst.visit_reads(|r| {
                    if r == token {
                        token_valid = false;
                    }
                });
            }
            if !token_valid {
                break;
            }
            if let Some(term) = &blk.terminator {
                match term {
                    Terminator::Invoke {
                        target: Target::Draft(DraftOp::Read),
                        arguments,
                        ..
                    } if b == read_block && arguments.as_slice() == [token] => {}
                    Terminator::Invoke {
                        target: Target::Draft(DraftOp::Commit),
                        arguments,
                        normal,
                        keep_result,
                        ..
                    } if arguments.as_slice() == [token] => {
                        commit_blocks.push((b, *normal, *keep_result));
                    }
                    Terminator::Invoke {
                        target: Target::Draft(DraftOp::Abort),
                        arguments,
                        normal,
                        keep_result,
                        ..
                    } if arguments.as_slice() == [token] => {
                        abort_blocks.push((b, *normal, *keep_result));
                    }
                    _ => {
                        term.visit_reads(|r| {
                            if r == token {
                                token_valid = false;
                            }
                        });
                    }
                }
            }
            if !token_valid {
                break;
            }
        }
        if !token_valid || commit_blocks.is_empty() {
            continue;
        }

        // Collect the draft region starting at `read_normal`, stopping at Commit/Abort blocks.
        let exit_set: BTreeSet<BlockId> = commit_blocks
            .iter()
            .chain(&abort_blocks)
            .map(|(b, _, _)| *b)
            .collect();
        let mut region_blocks = BTreeSet::new();
        let mut queue = VecDeque::new();
        region_blocks.insert(*read_normal);
        queue.push_back(*read_normal);
        let mut region_closed = true;
        while let Some(cur) = queue.pop_front() {
            if exit_set.contains(&cur) {
                continue;
            }
            let Some(blk) = func.blocks.get(cur.0) else {
                region_closed = false;
                break;
            };
            match &blk.terminator {
                Some(Terminator::Return(_)) | None => {
                    region_closed = false;
                    break;
                }
                Some(Terminator::Invoke {
                    target:
                        Target::Runtime(
                            RuntimeOp::PerformCtl
                            | RuntimeOp::PerformCtl0
                            | RuntimeOp::PerformCtl1
                            | RuntimeOp::PerformCtl2
                            | RuntimeOp::WithCtl
                            | RuntimeOp::WithCtlFast,
                        )
                        | Target::Draft(_),
                    ..
                }) => {
                    // Do not optimize drafts containing nested drafts or `@ctl` prompts.
                    region_closed = false;
                    break;
                }
                Some(term) => {
                    for succ in term.successors() {
                        if succ == bid || succ == read_block {
                            region_closed = false;
                            break;
                        }
                        if region_blocks.insert(succ) {
                            queue.push_back(succ);
                        }
                    }
                }
            }
            if !region_closed {
                break;
            }
        }
        if !region_closed {
            continue;
        }

        sites.push(DraftSite {
            begin_block: bid,
            begin_normal: *begin_normal,
            begin_unwind: *begin_unwind,
            base: *base,
            token,
            read_block,
            read_normal: *read_normal,
            copy,
            region_blocks,
            commit_blocks,
            abort_blocks,
        });
    }
    sites
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RootMutClass {
    RecordOrTupleOnly,
    IncludesArray,
}

fn is_mutating_runtime_op(op: RuntimeOp) -> bool {
    matches!(
        op,
        RuntimeOp::RecordSet
            | RuntimeOp::RecordSetF64
            | RuntimeOp::Store
            | RuntimeOp::ArraySet
            | RuntimeOp::ArraySetProved
            | RuntimeOp::F64ArraySet
            | RuntimeOp::F64ArraySetProved
            | RuntimeOp::Raw64ArraySet
            | RuntimeOp::Raw64ArraySetProved
            | RuntimeOp::Append
            | RuntimeOp::F64ArrayPush
            | RuntimeOp::Raw64ArrayPush
            | RuntimeOp::ArrayPop
            | RuntimeOp::ArrayTruncate
            | RuntimeOp::ArraySwap
            | RuntimeOp::ArrayReverse
            | RuntimeOp::ArraySort
            | RuntimeOp::MapReplace
            | RuntimeOp::MapRemove
            | RuntimeOp::MapPopEntry
    )
}

fn is_readonly_projection_op(op: RuntimeOp) -> bool {
    matches!(
        op,
        RuntimeOp::RecordGet
            | RuntimeOp::RecordGetF64
            | RuntimeOp::Load
            | RuntimeOp::ArrayGet
            | RuntimeOp::ArrayGetProved
            | RuntimeOp::F64ArrayGet
            | RuntimeOp::F64ArrayGetProved
            | RuntimeOp::Raw64ArrayGet
            | RuntimeOp::Raw64ArrayGetProved
    )
}

/// Checks that `site.copy` is used strictly for root-level field/slot mutations and read-only
/// child loads (blocking nested `d.a.b = ...` child corruption, self-insertion `d.self = d`,
/// and any escape of `d` or a loaded non-scalar child into mutating ops or function calls).
fn check_copy_discipline(
    func: &Function,
    site: &DraftSite,
    order: &[BlockId],
    const_int: &HashMap<Register, usize>,
    const_u64: &HashMap<Register, u64>,
    root_shape: Option<DraftRootShape>,
    shapes: &[Vec<(String, bool)>],
) -> Option<RootMutClass> {
    // 1. Collect SSA aliases of `site.copy` carried across `Jump` edges inside the region.
    let mut copy_regs: BTreeSet<Register> = BTreeSet::new();
    copy_regs.insert(site.copy);
    let mut changed = true;
    while changed {
        changed = false;
        for &bid in order {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            if let Some(Terminator::Jump(target, args)) = &block.terminator
                && let Some(tblk) = func.blocks.get(target.0)
            {
                for (&arg, &param) in args.iter().zip(&tblk.params) {
                    if copy_regs.contains(&arg) {
                        if !site.region_blocks.contains(target) {
                            return None;
                        }
                        if copy_regs.insert(param) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    // Verify no `copy_reg` param merges a non-copy incoming argument.
    for &bid in order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        if let Some(Terminator::Jump(target, args)) = &block.terminator
            && let Some(tblk) = func.blocks.get(target.0)
        {
            for (&arg, &param) in args.iter().zip(&tblk.params) {
                if copy_regs.contains(&param) && !copy_regs.contains(&arg) {
                    return None;
                }
            }
        }
    }

    // 2. Inspect every use of `copy_regs` and collect any loaded non-scalar child registers.
    let mut mut_class = RootMutClass::RecordOrTupleOnly;
    let mut child_regs: BTreeSet<Register> = BTreeSet::new();

    for &bid in order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        let in_region = site.region_blocks.contains(&bid);
        for &(dst, ref inst) in &block.instructions {
            let mut reads_copy = false;
            inst.visit_reads(|r| {
                if copy_regs.contains(&r) {
                    reads_copy = true;
                }
            });
            if !reads_copy {
                continue;
            }
            if !in_region {
                return None;
            }
            match inst {
                Instruction::RuntimeCall {
                    op:
                        RuntimeOp::ArrayGetProved
                        | RuntimeOp::F64ArrayGetProved
                        | RuntimeOp::Raw64ArrayGetProved,
                    arguments,
                } if arguments.first().is_some_and(|r| copy_regs.contains(r))
                    && arguments.iter().skip(1).all(|r| !copy_regs.contains(r)) =>
                {
                    mut_class = RootMutClass::IncludesArray;
                    if func
                        .reg_types
                        .get(dst.0)
                        .copied()
                        .unwrap_or_default()
                        .is_gc_managed()
                    {
                        child_regs.insert(dst);
                    }
                }
                Instruction::RuntimeCall {
                    op:
                        RuntimeOp::ArraySetProved
                        | RuntimeOp::F64ArraySetProved
                        | RuntimeOp::Raw64ArraySetProved,
                    arguments,
                } if arguments.first().is_some_and(|r| copy_regs.contains(r))
                    && arguments.iter().skip(1).all(|r| !copy_regs.contains(r)) =>
                {
                    mut_class = RootMutClass::IncludesArray;
                }
                _ => return None,
            }
        }

        let Some(term) = &block.terminator else {
            continue;
        };
        let mut reads_copy = false;
        term.visit_reads(|r| {
            if copy_regs.contains(&r) {
                reads_copy = true;
            }
        });
        if !reads_copy {
            continue;
        }
        if !in_region {
            return None;
        }
        match term {
            Terminator::Jump(_, _) => {}
            Terminator::Invoke {
                target: Target::Runtime(op),
                arguments,
                normal,
                cleanup: false,
                ..
            } => {
                if !arguments.first().is_some_and(|r| copy_regs.contains(r))
                    || arguments.iter().skip(1).any(|r| copy_regs.contains(r))
                {
                    return None;
                }
                let res_reg = func
                    .blocks
                    .get(normal.0)
                    .and_then(|b| b.params.first().copied());
                match op {
                    RuntimeOp::RecordSet | RuntimeOp::RecordSetF64 => {
                        let [_, idx_r, _] = arguments.as_slice() else {
                            return None;
                        };
                        let &slot = const_u64.get(idx_r)?;
                        if let Some(DraftRootShape::Record { shape_id }) = root_shape {
                            let fields = shapes.get(shape_id as usize)?;
                            let &(_, is_f64) = fields.get(usize::try_from(slot).ok()?)?;
                            if is_f64 != (*op == RuntimeOp::RecordSetF64) {
                                return None;
                            }
                        }
                    }
                    RuntimeOp::Store => {
                        let [_, idx_r, _] = arguments.as_slice() else {
                            return None;
                        };
                        if let Some(DraftRootShape::Tuple { len }) = root_shape {
                            let &idx = const_int.get(idx_r)?;
                            if idx >= len {
                                return None;
                            }
                        } else if const_int.get(idx_r).is_none() {
                            return None;
                        }
                    }
                    RuntimeOp::RecordGet | RuntimeOp::RecordGetF64 => {
                        if let Some(dst) = res_reg
                            && func
                                .reg_types
                                .get(dst.0)
                                .copied()
                                .unwrap_or_default()
                                .is_gc_managed()
                        {
                            child_regs.insert(dst);
                        }
                    }
                    RuntimeOp::Load => {
                        if let Some(dst) = res_reg
                            && func
                                .reg_types
                                .get(dst.0)
                                .copied()
                                .unwrap_or_default()
                                .is_gc_managed()
                        {
                            child_regs.insert(dst);
                        }
                    }
                    RuntimeOp::Len => {}
                    RuntimeOp::ArrayGet | RuntimeOp::F64ArrayGet | RuntimeOp::Raw64ArrayGet => {
                        mut_class = RootMutClass::IncludesArray;
                        if let Some(dst) = res_reg
                            && func
                                .reg_types
                                .get(dst.0)
                                .copied()
                                .unwrap_or_default()
                                .is_gc_managed()
                        {
                            child_regs.insert(dst);
                        }
                    }
                    RuntimeOp::ArraySet
                    | RuntimeOp::F64ArraySet
                    | RuntimeOp::Raw64ArraySet
                    | RuntimeOp::Append
                    | RuntimeOp::F64ArrayPush
                    | RuntimeOp::Raw64ArrayPush
                    | RuntimeOp::ArrayPop
                    | RuntimeOp::ArrayTruncate
                    | RuntimeOp::ArraySwap
                    | RuntimeOp::ArrayReverse
                    | RuntimeOp::ArraySort => {
                        mut_class = RootMutClass::IncludesArray;
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }

    // 3. Transitively close `child_regs` through nested projections & `Jump` params and verify
    //    NO loaded non-scalar child is ever mutated or passed to an opaque call/store.
    let mut grew = true;
    while grew {
        grew = false;
        for &bid in order {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for &(dst, ref inst) in &block.instructions {
                if let Instruction::RuntimeCall { op, arguments } = inst
                    && is_readonly_projection_op(*op)
                    && arguments.first().is_some_and(|r| child_regs.contains(r))
                    && func
                        .reg_types
                        .get(dst.0)
                        .copied()
                        .unwrap_or_default()
                        .is_gc_managed()
                    && child_regs.insert(dst)
                {
                    grew = true;
                }
            }
            match &block.terminator {
                Some(Terminator::Jump(target, args)) => {
                    if let Some(tblk) = func.blocks.get(target.0) {
                        for (&arg, &param) in args.iter().zip(&tblk.params) {
                            if child_regs.contains(&arg) && child_regs.insert(param) {
                                grew = true;
                            }
                        }
                    }
                }
                Some(Terminator::Invoke {
                    target: Target::Runtime(op),
                    arguments,
                    normal,
                    ..
                }) if is_readonly_projection_op(*op)
                    && arguments.first().is_some_and(|r| child_regs.contains(r)) =>
                {
                    if let Some(&dst) = func.blocks.get(normal.0).and_then(|b| b.params.first())
                        && func
                            .reg_types
                            .get(dst.0)
                            .copied()
                            .unwrap_or_default()
                            .is_gc_managed()
                        && child_regs.insert(dst)
                    {
                        grew = true;
                    }
                }
                _ => {}
            }
        }
    }

    for &bid in order {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (_, inst) in &block.instructions {
            let mut uses_child = false;
            inst.visit_reads(|r| {
                if child_regs.contains(&r) {
                    uses_child = true;
                }
            });
            if !uses_child {
                continue;
            }
            match inst {
                Instruction::RuntimeCall { op, arguments }
                    if is_mutating_runtime_op(*op)
                        && arguments.first().is_some_and(|r| child_regs.contains(r)) =>
                {
                    return None;
                }
                Instruction::StackStore { .. } => return None,
                _ => {}
            }
        }
        if let Some(term) = &block.terminator {
            let mut uses_child = false;
            term.visit_reads(|r| {
                if child_regs.contains(&r) {
                    uses_child = true;
                }
            });
            if !uses_child {
                continue;
            }
            match term {
                Terminator::Invoke {
                    target: Target::Runtime(op),
                    arguments,
                    ..
                } => {
                    if is_mutating_runtime_op(*op)
                        && arguments.first().is_some_and(|r| child_regs.contains(r))
                    {
                        return None;
                    }
                }
                Terminator::Invoke {
                    target:
                        Target::Function(_)
                        | Target::FunctionWithEnv { .. }
                        | Target::Indirect { .. }
                        | Target::Foreign(_)
                        | Target::Draft(_),
                    ..
                } if site.region_blocks.contains(&bid) => {
                    // Conservatively block passing a loaded draft child into a callee that
                    // could mutate it through `mut` / `derive` inside this region.
                    return None;
                }
                _ => {}
            }
        }
    }

    Some(mut_class)
}

fn is_fresh_alloc_op(op: RuntimeOp) -> bool {
    matches!(
        op,
        RuntimeOp::Record0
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
            | RuntimeOp::Clone
    )
}

/// Tier 1 uniqueness + full-CFG liveness check:
/// Proves `site.base` is a fresh local allocation with zero aliases anywhere outside this
/// function AND is strictly dead on ALL normal, loop-backedge, and unwind/defer paths out of
/// `site.begin_block`.
fn base_is_statically_unique_and_dead_after_begin(
    func: &Function,
    site: &DraftSite,
    order: &[BlockId],
    succs: &HashMap<BlockId, Vec<BlockId>>,
) -> bool {
    // 1. Verify `site.base` is defined directly by a fresh local allocation (or prior DraftCommit).
    let mut def_block = None;
    for &bid in order {
        let Some(blk) = func.blocks.get(bid.0) else {
            continue;
        };
        for &(dst, ref inst) in &blk.instructions {
            if dst == site.base {
                let fresh = matches!(
                    inst,
                    Instruction::RuntimeCall { op, .. } if is_fresh_alloc_op(*op)
                );
                if !fresh {
                    return false;
                }
                def_block = Some(bid);
            }
        }
        if let Some(Terminator::Invoke {
            target,
            normal,
            keep_result: true,
            ..
        }) = &blk.terminator
            && func.blocks.get(normal.0).and_then(|b| b.params.first()) == Some(&site.base)
        {
            let fresh = match target {
                Target::Draft(DraftOp::Commit) => true,
                Target::Runtime(op) => is_fresh_alloc_op(*op),
                _ => false,
            };
            if !fresh {
                return false;
            }
            def_block = Some(bid);
        }
    }
    let Some(def_block) = def_block else {
        return false;
    };

    // 2. Collect ALL blocks reachable from `site.begin_block`'s successors (BOTH `normal` AND
    //    `unwind`, including loop backedges and cleanup/defer pads!), stopping expansion at
    //    `def_block` so a fresh allocation *inside* a loop body can reuse its per-iteration object
    //    while an allocation *outside* the loop (reached again via backedge without hitting
    //    `def_block`) is conservatively rejected.
    let mut after_begin = BTreeSet::new();
    let mut q = VecDeque::new();
    for s in [site.begin_normal, site.begin_unwind] {
        if s != def_block && after_begin.insert(s) {
            q.push_back(s);
        }
    }
    while let Some(cur) = q.pop_front() {
        if let Some(list) = succs.get(&cur) {
            for &nxt in list {
                if nxt != def_block && after_begin.insert(nxt) {
                    q.push_back(nxt);
                }
            }
        }
    }
    // If `begin_block` itself is reachable again without passing through `def_block`,
    // `base` lives across a loop backedge and cannot be mutated in place.
    if def_block != site.begin_block && after_begin.contains(&site.begin_block) {
        return false;
    }

    // 3. Inspect EVERY use of `site.base` across the entire function:
    //    - Zero uses anywhere in `after_begin` (proves dead on BOTH normal & unwind/defer paths).
    //    - Every use before `DraftBegin` must be a non-escaping local init/read op with `base`
    //      ONLY in `arg[0]` (proves zero aliasing/escape before `DraftBegin`!).
    for &bid in order {
        let Some(blk) = func.blocks.get(bid.0) else {
            continue;
        };
        let is_after = after_begin.contains(&bid);
        for (_, inst) in &blk.instructions {
            let mut reads_base = false;
            inst.visit_reads(|r| {
                if r == site.base {
                    reads_base = true;
                }
            });
            if !reads_base {
                continue;
            }
            if is_after {
                return false;
            }
            let safe_init_use = matches!(
                inst,
                Instruction::RuntimeCall { op, arguments }
                    if (is_mutating_runtime_op(*op) || is_readonly_projection_op(*op) || *op == RuntimeOp::Len)
                        && arguments.first() == Some(&site.base)
                        && arguments.iter().skip(1).all(|&r| r != site.base)
            );
            if !safe_init_use {
                return false;
            }
        }
        if let Some(term) = &blk.terminator {
            if bid == site.begin_block {
                // The `DraftBegin(site.base)` terminator itself is the consuming use!
                continue;
            }
            let mut reads_base = false;
            term.visit_reads(|r| {
                if r == site.base {
                    reads_base = true;
                }
            });
            if !reads_base {
                continue;
            }
            if is_after {
                return false;
            }
            let safe_init_use = matches!(
                term,
                Terminator::Invoke {
                    target: Target::Runtime(op),
                    arguments,
                    ..
                } if (is_mutating_runtime_op(*op) || is_readonly_projection_op(*op) || *op == RuntimeOp::Len)
                    && arguments.first() == Some(&site.base)
                    && arguments.iter().skip(1).all(|&r| r != site.base)
            );
            if !safe_init_use {
                return false;
            }
        }
    }

    true
}

fn rewrite_draft_to_reg(func: &mut Function, site: &DraftSite, target_reg: Register) {
    // `DraftBegin` -> Jump(begin_normal, [dummy_unit])
    let begin_takes_param = func
        .blocks
        .get(site.begin_normal.0)
        .is_some_and(|b| !b.params.is_empty());
    let begin_args = if begin_takes_param {
        let u = alloc_reg(func, MirTy::Unit);
        if let Some(blk) = func.blocks.get_mut(site.begin_block.0) {
            blk.instructions.push((u, Instruction::Handle(0)));
        }
        vec![u]
    } else {
        Vec::new()
    };
    if let Some(blk) = func.blocks.get_mut(site.begin_block.0) {
        blk.terminator = Some(Terminator::Jump(site.begin_normal, begin_args));
    }

    // `DraftRead` -> Jump(read_normal, [target_reg])
    if let Some(blk) = func.blocks.get_mut(site.read_block.0) {
        blk.terminator = Some(Terminator::Jump(site.read_normal, vec![target_reg]));
    }

    // `DraftCommit` -> Jump(commit_normal, [target_reg])
    for &(cbid, cnorm, keep) in &site.commit_blocks {
        let takes = keep
            && func
                .blocks
                .get(cnorm.0)
                .is_some_and(|b| !b.params.is_empty());
        if let Some(blk) = func.blocks.get_mut(cbid.0) {
            blk.terminator = Some(Terminator::Jump(
                cnorm,
                if takes { vec![target_reg] } else { Vec::new() },
            ));
        }
    }

    // `DraftAbort` -> Jump(abort_normal, [dummy_unit?])
    for &(abid, anorm, keep) in &site.abort_blocks {
        let takes = keep
            && func
                .blocks
                .get(anorm.0)
                .is_some_and(|b| !b.params.is_empty());
        let args = if takes {
            let u = alloc_reg(func, MirTy::Unit);
            if let Some(blk) = func.blocks.get_mut(abid.0) {
                blk.instructions.push((u, Instruction::Handle(0)));
            }
            vec![u]
        } else {
            Vec::new()
        };
        if let Some(blk) = func.blocks.get_mut(abid.0) {
            blk.terminator = Some(Terminator::Jump(anorm, args));
        }
    }

    func.draft_root_shapes.retain(|(t, _)| *t != site.token);
}

/// Tier 2 shallow root copy: emits a chain of blocks starting from `site.begin_block` that
/// allocates a fresh shallow copy of `site.base` (with ZERO `BitcastF64ToU64` on `f64` fields,
/// ensuring 100% compatibility across Native, JS, and Python!), then routes `DraftRead`,
/// `DraftCommit`, and `DraftAbort` directly to that fresh copy.
fn rewrite_tier2_shallow_copy(
    func: &mut Function,
    site: &DraftSite,
    shape: DraftRootShape,
    shapes: &[Vec<(String, bool)>],
) -> bool {
    let mut cur_bid = site.begin_block;
    let unwind = site.begin_unwind;

    let fresh = match shape {
        DraftRootShape::Record { shape_id } => {
            let Some(fields) = shapes.get(shape_id as usize) else {
                return false;
            };
            let len = fields.len();
            if len == 0 || len > MAX_SHALLOW_COPY_LEN {
                return false;
            }
            let has_f64 = fields.iter().any(|(_, is_f64)| *is_f64);
            if len <= 4 && !has_f64 {
                // Fast path: read all fields via `RecordGet`, then single `Record1..4` alloc.
                let mut vals = Vec::with_capacity(len);
                for slot in 0..len {
                    let idx_r = alloc_reg(func, MirTy::RawU64);
                    let val_r = alloc_reg(func, MirTy::Any);
                    let next_bid = BlockId(func.blocks.len());
                    func.blocks.push(Block {
                        params: vec![val_r],
                        instructions: Vec::new(),
                        terminator: None,
                        source_loc: None,
                    });
                    if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                        blk.instructions
                            .push((idx_r, Instruction::RawU64(slot as u64)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(RuntimeOp::RecordGet),
                            arguments: vec![site.base, idx_r],
                            normal: next_bid,
                            unwind,
                            cleanup: false,
                            keep_result: true,
                        });
                    }
                    vals.push(val_r);
                    cur_bid = next_bid;
                }
                let shape_r = alloc_reg(func, MirTy::RawU64);
                let fresh_r = alloc_reg(func, MirTy::Obj);
                let op = match len {
                    1 => RuntimeOp::Record1,
                    2 => RuntimeOp::Record2,
                    3 => RuntimeOp::Record3,
                    _ => RuntimeOp::Record4,
                };
                let mut ctor_args = Vec::with_capacity(1 + len);
                ctor_args.push(shape_r);
                ctor_args.extend(vals);
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions
                        .push((shape_r, Instruction::RawU64(u64::from(shape_id))));
                    blk.instructions.push((
                        fresh_r,
                        Instruction::RuntimeCall {
                            op,
                            arguments: ctor_args,
                        },
                    ));
                }
                fresh_r
            } else {
                // General & f64-safe path (Native, JS, Py): `RecordNew` + `RecordGet/Set`/`F64`.
                let shape_r = alloc_reg(func, MirTy::RawU64);
                let len_r = alloc_reg(func, MirTy::RawU64);
                let fresh_r = alloc_reg(func, MirTy::Obj);
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions
                        .push((shape_r, Instruction::RawU64(u64::from(shape_id))));
                    blk.instructions
                        .push((len_r, Instruction::RawU64(len as u64)));
                    blk.instructions.push((
                        fresh_r,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::RecordNew,
                            arguments: vec![shape_r, len_r],
                        },
                    ));
                }
                for (slot, &(_, is_f64)) in fields.iter().enumerate() {
                    let idx_get = alloc_reg(func, MirTy::RawU64);
                    let val_r = alloc_reg(func, if is_f64 { MirTy::RawF64 } else { MirTy::Any });
                    let after_get = BlockId(func.blocks.len());
                    func.blocks.push(Block {
                        params: vec![val_r],
                        instructions: Vec::new(),
                        terminator: None,
                        source_loc: None,
                    });
                    if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                        blk.instructions
                            .push((idx_get, Instruction::RawU64(slot as u64)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(if is_f64 {
                                RuntimeOp::RecordGetF64
                            } else {
                                RuntimeOp::RecordGet
                            }),
                            arguments: vec![site.base, idx_get],
                            normal: after_get,
                            unwind,
                            cleanup: false,
                            keep_result: true,
                        });
                    }
                    let idx_set = alloc_reg(func, MirTy::RawU64);
                    let after_set = BlockId(func.blocks.len());
                    func.blocks.push(Block::default());
                    if let Some(blk) = func.blocks.get_mut(after_get.0) {
                        blk.instructions
                            .push((idx_set, Instruction::RawU64(slot as u64)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(if is_f64 {
                                RuntimeOp::RecordSetF64
                            } else {
                                RuntimeOp::RecordSet
                            }),
                            arguments: vec![fresh_r, idx_set, val_r],
                            normal: after_set,
                            unwind,
                            cleanup: false,
                            keep_result: false,
                        });
                    }
                    cur_bid = after_set;
                }
                fresh_r
            }
        }
        DraftRootShape::Tuple { len } => {
            if len == 0 || len > MAX_SHALLOW_COPY_LEN {
                return false;
            }
            let mut vals = Vec::with_capacity(len);
            for slot in 0..len {
                let idx_r = alloc_reg(func, MirTy::SmallInt);
                let val_r = alloc_reg(func, MirTy::Any);
                let next_bid = BlockId(func.blocks.len());
                func.blocks.push(Block {
                    params: vec![val_r],
                    instructions: Vec::new(),
                    terminator: None,
                    source_loc: None,
                });
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions
                        .push((idx_r, Instruction::ConstSmallInt(slot as i64)));
                    blk.terminator = Some(Terminator::Invoke {
                        target: Target::Runtime(RuntimeOp::Load),
                        arguments: vec![site.base, idx_r],
                        normal: next_bid,
                        unwind,
                        cleanup: false,
                        keep_result: true,
                    });
                }
                vals.push(val_r);
                cur_bid = next_bid;
            }
            if len <= 4 {
                let fresh_r = alloc_reg(func, MirTy::Obj);
                let op = match len {
                    1 => RuntimeOp::Tuple1,
                    2 => RuntimeOp::Tuple2,
                    3 => RuntimeOp::Tuple3,
                    _ => RuntimeOp::Tuple4,
                };
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions.push((
                        fresh_r,
                        Instruction::RuntimeCall {
                            op,
                            arguments: vals,
                        },
                    ));
                }
                fresh_r
            } else {
                let len_r = alloc_reg(func, MirTy::RawU64);
                let fresh_r = alloc_reg(func, MirTy::Obj);
                if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                    blk.instructions
                        .push((len_r, Instruction::RawU64(len as u64)));
                    blk.instructions.push((
                        fresh_r,
                        Instruction::RuntimeCall {
                            op: RuntimeOp::TupleNew,
                            arguments: vec![len_r],
                        },
                    ));
                }
                for (slot, val_r) in vals.into_iter().enumerate() {
                    let idx_r = alloc_reg(func, MirTy::SmallInt);
                    let next_bid = BlockId(func.blocks.len());
                    func.blocks.push(Block::default());
                    if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
                        blk.instructions
                            .push((idx_r, Instruction::ConstSmallInt(slot as i64)));
                        blk.terminator = Some(Terminator::Invoke {
                            target: Target::Runtime(RuntimeOp::Store),
                            arguments: vec![fresh_r, idx_r, val_r],
                            normal: next_bid,
                            unwind,
                            cleanup: false,
                            keep_result: false,
                        });
                    }
                    cur_bid = next_bid;
                }
                fresh_r
            }
        }
    };

    // Jump from end of shallow-copy chain (`cur_bid`) into `site.begin_normal`, then
    // redirect `read_block`, `commit_blocks`, and `abort_blocks` to `fresh`.
    let begin_takes_param = func
        .blocks
        .get(site.begin_normal.0)
        .is_some_and(|b| !b.params.is_empty());
    let begin_args = if begin_takes_param {
        let u = alloc_reg(func, MirTy::Unit);
        if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
            blk.instructions.push((u, Instruction::Handle(0)));
        }
        vec![u]
    } else {
        Vec::new()
    };
    if let Some(blk) = func.blocks.get_mut(cur_bid.0) {
        blk.terminator = Some(Terminator::Jump(site.begin_normal, begin_args));
    }

    if let Some(blk) = func.blocks.get_mut(site.read_block.0) {
        blk.terminator = Some(Terminator::Jump(site.read_normal, vec![fresh]));
    }
    for &(cbid, cnorm, keep) in &site.commit_blocks {
        let takes = keep
            && func
                .blocks
                .get(cnorm.0)
                .is_some_and(|b| !b.params.is_empty());
        if let Some(blk) = func.blocks.get_mut(cbid.0) {
            blk.terminator = Some(Terminator::Jump(
                cnorm,
                if takes { vec![fresh] } else { Vec::new() },
            ));
        }
    }
    for &(abid, anorm, keep) in &site.abort_blocks {
        let takes = keep
            && func
                .blocks
                .get(anorm.0)
                .is_some_and(|b| !b.params.is_empty());
        let args = if takes {
            let u = alloc_reg(func, MirTy::Unit);
            if let Some(blk) = func.blocks.get_mut(abid.0) {
                blk.instructions.push((u, Instruction::Handle(0)));
            }
            vec![u]
        } else {
            Vec::new()
        };
        if let Some(blk) = func.blocks.get_mut(abid.0) {
            blk.terminator = Some(Terminator::Jump(anorm, args));
        }
    }

    func.draft_root_shapes.retain(|(t, _)| *t != site.token);
    true
}

fn optimize_one_draft(
    func: &mut Function,
    shapes: &[Vec<(String, bool)>],
    allow_tier2_target: bool,
) -> bool {
    let order = func.rpo();
    let (preds, succs) = build_preds_and_succs(func, &order);
    let sites = find_draft_sites(func, &order, &preds);
    if sites.is_empty() {
        return false;
    }
    let (const_int, const_u64) = collect_consts(func);

    for site in sites {
        let root_shape = func
            .draft_root_shapes
            .iter()
            .find_map(|&(tok, sh)| (tok == site.token).then_some(sh));
        let Some(mut_class) = check_copy_discipline(
            func, &site, &order, &const_int, &const_u64, root_shape, shapes,
        ) else {
            continue;
        };

        // Tier 1: static uniqueness in-place reuse (zero allocation, zero draft table).
        if base_is_statically_unique_and_dead_after_begin(func, &site, &order, &succs) {
            rewrite_draft_to_reg(func, &site, site.base);
            return true;
        }

        // Tier 2: shallow root copy bypassing runtime draft table (live/param base).
        if allow_tier2_target
            && !func.mem_policy.is_strict()
            && mut_class == RootMutClass::RecordOrTupleOnly
            && let Some(shape) = root_shape
            && rewrite_tier2_shallow_copy(func, &site, shape, shapes)
        {
            return true;
        }
    }

    false
}
