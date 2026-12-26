//! Flow-sensitive closure defunctionalization and unified `pending_sret_bytes` upgrade pass.
//!
//! For closures created inside `@no(gc)` / `--no gc` / `--target c` functions whose
//! reaching closure-site sets at every call site are finite, closed, and non-cyclic:
//! 1. Each creation site `RuntimeOp::Closure(FunctionAddress(target), arity, env)` is lowered
//!    into a flat stack tagged union `StackCompositeInit { kind: Tag, len: 1, aux: tag_id, ptr_mask }`
//!    with slot `0` holding `env` (so `lrt_sret_copy` deep-copies both tag and flat env tuple).
//! 2. Each indirect invocation (`ClosureAddress` + `ClosureEnvironment` + `Target::Indirect`) is
//!    lowered into `Load(cls, 0)` + direct `Target::FunctionWithEnv` (for 1-site) or a static
//!    `IsTagId` dispatch chain (for multi-site factories such as `pick(flag)`), eliminating both
//!    heap `lrt_closure` allocation and `Target::Indirect`.
//! 3. Functions returning defunctionalized closures (and `@no(gc)` closures returning flat
//!    composites via `pending_sret_bytes`) are upgraded uniformly with a hidden `sret` buffer
//!    parameter and caller-side `StackSretBuf`.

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
    site_bytes: u32,
}

#[derive(Clone, Default)]
struct RegFlow {
    sites: BTreeSet<usize>,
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
        changed
    }

    fn is_closed_known(&self) -> bool {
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

fn collect_sites(program: &Program) -> Vec<ClosureSite> {
    let mut sites = Vec::new();
    for (fidx, func) in program.functions.iter().enumerate() {
        let mut fn_addrs: HashMap<Register, FunctionId> = HashMap::new();
        let mut raw_u64: HashMap<Register, u64> = HashMap::new();
        let mut unit_regs: BTreeSet<Register> = BTreeSet::new();
        let mut stack_tuple_info: HashMap<Register, (usize, u64)> = HashMap::new();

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
                        kind: StackCompositeKind::Tuple,
                        len,
                        ptr_mask,
                        ..
                    } => {
                        stack_tuple_info.insert(*reg, (*len, *ptr_mask));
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
                    let env_bytes = if !env_is_ptr {
                        0u32
                    } else if let Some(&(len, ptr_mask)) = stack_tuple_info.get(env_reg) {
                        let base = (32 + len.saturating_mul(8)) as u32;
                        if ptr_mask == 0 { base } else { base + 512 }
                    } else {
                        512
                    };
                    let site_bytes = round_up_8(32 + env_bytes);
                    sites.push(ClosureSite {
                        creator_fn: FunctionId(fidx),
                        block: BlockId(bidx),
                        inst_idx,
                        dst_reg: *dst_reg,
                        target_fn,
                        arity,
                        env_reg: *env_reg,
                        env_is_ptr,
                        site_bytes,
                    });
                }
            }
        }
    }
    sites
}

struct IndirectSite {
    addr_block: BlockId,
    addr_normal: BlockId,
    env_block: BlockId,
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
    let mut env_defs: HashMap<Register, (BlockId, Register)> = HashMap::new();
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
                env_defs.insert(res_reg, (BlockId(bidx), *cls_reg));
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
        if let (Some(&(addr_block, cls_a, addr_normal)), Some(&(env_block, cls_e))) =
            (addr_defs.get(address), env_defs.get(environment))
            && cls_a == cls_e
        {
            used_addr_blocks.insert(addr_block);
            out.push(IndirectSite {
                addr_block,
                addr_normal,
                env_block,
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

/// Flow-sensitively defunctionalizes closed finite non-cyclic `@no(gc)` closures into
/// stack-allocated tagged unions + static `IsTagId` dispatch chains.
pub(crate) fn defunctionalize_program(program: &mut Program) -> BTreeSet<FunctionId> {
    let sites = collect_sites(program);
    if sites.is_empty() {
        return BTreeSet::new();
    }

    let fn_count = program.functions.len();
    let normal_reach: Vec<BTreeSet<BlockId>> = program
        .functions
        .iter()
        .map(normal_reachable_blocks)
        .collect();

    let mut env_tuple_sites: HashMap<(FunctionId, Register), Vec<usize>> = HashMap::new();
    for (sidx, site) in sites.iter().enumerate() {
        if site.env_is_ptr {
            env_tuple_sites
                .entry((site.creator_fn, site.env_reg))
                .or_default()
                .push(sidx);
        }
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

    let (indirect_sites, standalone_addr_sites): (Vec<_>, Vec<_>) =
        program.functions.iter().map(find_indirect_sites).unzip();

    let mut reg_flow: Vec<Vec<RegFlow>> = program
        .functions
        .iter()
        .map(|f| vec![RegFlow::default(); f.registers])
        .collect();
    let mut ret_flow: Vec<RegFlow> = vec![RegFlow::default(); fn_count];
    let mut env_slot_flow: HashMap<(usize, usize), RegFlow> = HashMap::new();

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
                if site_by_def.contains_key(&(fidx, *dst)) {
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

    // Fixed-point propagation.
    let mut changed = true;
    while changed {
        changed = false;
        for fidx in 0..fn_count {
            let Some(func) = program.functions.get(fidx) else {
                continue;
            };
            for block in &func.blocks {
                for (dst, inst) in &block.instructions {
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
                            Target::Runtime(RuntimeOp::Store) => {
                                if let [obj, idx_reg, val_reg] = arguments.as_slice()
                                    && let Some(sids) =
                                        env_tuple_sites.get(&(FunctionId(fidx), *obj))
                                    && let Some(&slot) =
                                        const_ints.get(fidx).and_then(|m| m.get(idx_reg))
                                {
                                    let vf = clone_flow(&reg_flow, fidx, *val_reg);
                                    for &sidx in sids {
                                        let entry = env_slot_flow.entry((sidx, slot)).or_default();
                                        if entry.merge_from(&vf) {
                                            changed = true;
                                        }
                                    }
                                }
                                if let Some(rp) = res_param
                                    && mark_reg_unknown(&mut reg_flow, fidx, rp)
                                {
                                    changed = true;
                                }
                            }
                            Target::Runtime(RuntimeOp::Load) => {
                                if let Some(rp) = res_param {
                                    if let [obj, idx_reg] = arguments.as_slice()
                                        && env_inst_regs.get(fidx).is_some_and(|s| s.contains(obj))
                                        && let Some(&slot) =
                                            const_ints.get(fidx).and_then(|m| m.get(idx_reg))
                                    {
                                        let mut any_site = false;
                                        for (sidx, site) in sites.iter().enumerate() {
                                            if site.target_fn.0 == fidx {
                                                any_site = true;
                                                if let Some(sf) = env_slot_flow.get(&(sidx, slot))
                                                    && merge_reg_flow(&mut reg_flow, fidx, rp, sf)
                                                {
                                                    changed = true;
                                                }
                                            }
                                        }
                                        if !any_site && mark_reg_unknown(&mut reg_flow, fidx, rp) {
                                            changed = true;
                                        }
                                    } else if mark_reg_unknown(&mut reg_flow, fidx, rp) {
                                        changed = true;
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

    let mark_reg_bad = |bad: &mut BTreeSet<usize>, fidx: usize, reg: Register| {
        if let Some(rf) = flow_of(&reg_flow, fidx, reg) {
            bad.extend(&rf.sites);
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
        if let Some(rf) = ret_flow.get(fidx)
            && !rf.sites.is_empty()
        {
            link_set(&rf.sites, &mut adj);
            if rf.unknown || external_roots.contains(&fidx) {
                bad_sites.extend(&rf.sites);
            }
        }

        for block in &func.blocks {
            for (_, inst) in &block.instructions {
                if matches!(
                    inst,
                    Instruction::RuntimeCall {
                        op: RuntimeOp::SretCopy,
                        ..
                    }
                ) {
                    continue;
                }
                inst.visit_reads(|r| mark_reg_bad(&mut bad_sites, fidx, r));
            }
            if let Some(term) = &block.terminator {
                match term {
                    Terminator::Jump(_, _) | Terminator::Return(_) | Terminator::Unreachable => {}
                    Terminator::Branch { condition, .. } => {
                        mark_reg_bad(&mut bad_sites, fidx, *condition);
                    }
                    Terminator::Invoke {
                        target, arguments, ..
                    } => match target {
                        Target::Function(_) | Target::FunctionWithEnv { .. } => {
                            if let Target::FunctionWithEnv { environment, .. } = target {
                                mark_reg_bad(&mut bad_sites, fidx, *environment);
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
                                mark_reg_bad(&mut bad_sites, fidx, *address);
                                mark_reg_bad(&mut bad_sites, fidx, *environment);
                                for &arg in arguments {
                                    mark_reg_bad(&mut bad_sites, fidx, arg);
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
                        Target::Runtime(RuntimeOp::Store) => {
                            if let [obj, idx_reg, val_reg] = arguments.as_slice() {
                                mark_reg_bad(&mut bad_sites, fidx, *obj);
                                mark_reg_bad(&mut bad_sites, fidx, *idx_reg);
                                let is_env_store = env_tuple_sites
                                    .contains_key(&(FunctionId(fidx), *obj))
                                    && const_ints
                                        .get(fidx)
                                        .is_some_and(|m| m.contains_key(idx_reg));
                                if !is_env_store {
                                    mark_reg_bad(&mut bad_sites, fidx, *val_reg);
                                }
                            }
                        }
                        Target::Runtime(_) | Target::Draft(_) | Target::Foreign(_) => {
                            for &arg in arguments {
                                mark_reg_bad(&mut bad_sites, fidx, arg);
                            }
                        }
                    },
                }
            }
        }
    }

    // Reject capture cycles.
    let mut capture_edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); sites.len()];
    for (&(sidx, _slot), rf) in &env_slot_flow {
        if let Some(edges) = capture_edges.get_mut(sidx) {
            edges.extend(&rf.sites);
        }
    }
    for start in 0..sites.len() {
        let mut seen = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if let Some(edges) = capture_edges.get(cur) {
                for &next in edges {
                    if next == start {
                        bad_sites.insert(start);
                    } else if seen.insert(next) {
                        stack.push(next);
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
            || comp.iter().any(|&s| {
                sites
                    .get(s)
                    .and_then(|site| program.functions.get(site.creator_fn.0))
                    .is_some_and(|f| f.mem_policy.is_strict())
            });
        if !any_bad && wants_nogc {
            defunc_sites.extend(comp);
        }
    }

    if defunc_sites.is_empty() {
        return BTreeSet::new();
    }

    let mut site_tags: HashMap<usize, u32> = HashMap::new();
    for &sidx in &defunc_sites {
        let tag_id = u32::try_from(program.tag_names.len()).unwrap_or(u32::MAX);
        program.tag_names.push(format!("__defunc_site_{sidx}"));
        site_tags.insert(sidx, tag_id);
    }

    let mut dirty = BTreeSet::new();

    // Rewrite 1 (before block splits): indirect call sites -> `Load(cls, 0)` + direct / `IsTagId` dispatch.
    for (fidx, isites) in indirect_sites.into_iter().enumerate() {
        for isite in isites {
            let Some(rf) = flow_of(&reg_flow, fidx, isite.cls_reg) else {
                continue;
            };
            if !rf.is_closed_known() || !rf.sites.iter().all(|s| defunc_sites.contains(s)) {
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

            let unit_reg = alloc_reg(func, MirTy::Unit);
            if let Some(addr_blk) = func.blocks.get_mut(isite.addr_block.0) {
                addr_blk
                    .instructions
                    .push((unit_reg, Instruction::Handle(0)));
                addr_blk.terminator = Some(Terminator::Jump(isite.addr_normal, vec![unit_reg]));
            }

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

            if let [(_, target_fn)] = targets.as_slice() {
                if let Some(call_blk) = func.blocks.get_mut(isite.call_block.0) {
                    call_blk.terminator = Some(Terminator::Invoke {
                        target: Target::FunctionWithEnv {
                            function: *target_fn,
                            environment: isite.env_reg,
                        },
                        arguments,
                        normal,
                        unwind,
                        cleanup,
                        keep_result,
                    });
                }
            } else {
                let mut cur_block = isite.call_block;
                for (i, &(tag_id, target_fn)) in targets.iter().enumerate() {
                    let is_last = i + 1 == targets.len();
                    if is_last {
                        if let Some(blk) = func.blocks.get_mut(cur_block.0) {
                            blk.terminator = Some(Terminator::Invoke {
                                target: Target::FunctionWithEnv {
                                    function: target_fn,
                                    environment: isite.env_reg,
                                },
                                arguments: arguments.clone(),
                                normal,
                                unwind,
                                cleanup,
                                keep_result,
                            });
                        }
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
                            terminator: Some(Terminator::Invoke {
                                target: Target::FunctionWithEnv {
                                    function: target_fn,
                                    environment: isite.env_reg,
                                },
                                arguments: arguments.clone(),
                                normal,
                                unwind,
                                cleanup,
                                keep_result,
                            }),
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

    // Rewrite 1b: standalone `ClosureAddress` sites (for example, `&no(up)` C FFI pointers)
    // -> static `FunctionAddress` or `IsTagId` dispatch returning `MirTy::RawFnPtr`.
    for (fidx, asites) in standalone_addr_sites.into_iter().enumerate() {
        for asite in asites {
            let Some(rf) = flow_of(&reg_flow, fidx, asite.cls_reg) else {
                continue;
            };
            if !rf.is_closed_known() || !rf.sites.iter().all(|s| defunc_sites.contains(s)) {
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

    // Rewrite 2: creation sites `RuntimeOp::Closure` -> `StackCompositeInit { Tag, len: 1 }` + `Store`.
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
        let fail_block = find_or_create_fail_block(func);
        for sidx in block_sites {
            let Some(site) = sites.get(sidx) else {
                continue;
            };
            let Some(&tag_id) = site_tags.get(&sidx) else {
                continue;
            };
            let ptr_mask = u64::from(site.env_is_ptr);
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
                    ptr_mask,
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

    // Mark closure-returning functions with `pending_sret_bytes`.
    for (fidx, rf) in ret_flow.iter().enumerate() {
        if rf.is_closed_known() && rf.sites.iter().all(|s| defunc_sites.contains(s)) {
            let max_bytes = rf
                .sites
                .iter()
                .filter_map(|&sidx| sites.get(sidx).map(|s| s.site_bytes))
                .max()
                .unwrap_or(0);
            if max_bytes > 0
                && let Some(func) = program.functions.get_mut(fidx)
            {
                func.pending_sret_bytes = func.pending_sret_bytes.max(max_bytes);
                dirty.insert(FunctionId(fidx));
            }
        }
    }

    dirty
}

/// Upgrades every function with `sret_bytes == 0 && pending_sret_bytes > 0` whose call sites
/// are all direct (`Target::Function` / `Target::FunctionWithEnv`) to pass a hidden caller
/// `StackSretBuf` parameter and copy return values via `RuntimeOp::SretCopy`.
pub(crate) fn apply_pending_sret(program: &mut Program) -> BTreeSet<FunctionId> {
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
        let caller_needs_gc_clone = !caller.mem_policy.is_unmanaged();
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
