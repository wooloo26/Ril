//! A locally handled task effect can still suspend its JS or Python host.
//! Trace only activated callbacks. Taking a function's address, returning
//! it or putting it in a container need not change the caller's ABI.
use std::collections::{HashMap, HashSet};

use crate::{Block, FunctionId, Instruction, Program, Register, RuntimeOp, Target, Terminator};

fn schedules(op: RuntimeOp) -> bool {
    matches!(
        op,
        RuntimeOp::ConcSimEnter
            | RuntimeOp::ConcHostEnter
            | RuntimeOp::ConcScopeEnter
            | RuntimeOp::ConcSpawn
            | RuntimeOp::ConcJoin
            | RuntimeOp::ConcRace
            | RuntimeOp::ConcRaceAny
            | RuntimeOp::ConcSleepMs
            | RuntimeOp::ConcYield
            | RuntimeOp::ConcWaitFd
            | RuntimeOp::ConcNotifyWaitSince
            | RuntimeOp::ConcBlocking
    )
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Demand {
    /// Execute a function body.
    Run(FunctionId),
    /// Call the function held in a particular SSA register.
    Invoke(FunctionId, Register),
    /// Call a function returned by a direct call.
    InvokeResult(FunctionId),
}

impl Demand {
    fn owner(self) -> FunctionId {
        match self {
            Self::Run(f) | Self::Invoke(f, _) | Self::InvokeResult(f) => f,
        }
    }
}

use Demand::{Invoke, InvokeResult, Run};

#[derive(Default)]
struct Calls {
    scheduler: HashSet<FunctionId>,
    // The per-export reachability bound includes addresses of stored values.
    references: HashMap<FunctionId, Vec<FunctionId>>,
    // Trace an invocation back to its producer, including across calls.
    sources: HashMap<Demand, Vec<Demand>>,
    open: HashSet<Demand>,
}

#[derive(Default)]
struct Aggregates<'a> {
    fields: HashMap<Register, &'a [Register]>,
    arrays: HashSet<Register>,
    escaped: HashSet<Register>,
    index: HashMap<Register, u64>,
}

impl<'a> Aggregates<'a> {
    fn collect(blocks: &[&'a Block]) -> Self {
        let mut info = Self::default();
        // Only project immutable local constructors. An unknown write or
        // escape requires considering all possible callbacks in this export.
        for block in blocks {
            for &(dst, ref inst) in &block.instructions {
                match inst {
                    Instruction::RawU64(i) => {
                        info.index.insert(dst, *i);
                    }
                    Instruction::ConstSmallInt(i) if *i >= 0 => {
                        info.index.insert(dst, *i as u64);
                    }
                    Instruction::RuntimeCall {
                        op: RuntimeOp::ArrayNew,
                        ..
                    } => {
                        info.arrays.insert(dst);
                    }
                    _ => {
                        if let Some(slots) = inst.managed_fields() {
                            info.fields.insert(dst, slots);
                        }
                    }
                }
                if !matches!(
                    inst,
                    Instruction::RuntimeCall {
                        op: RuntimeOp::ArrayGetProved,
                        ..
                    }
                ) {
                    inst.visit_reads(|r| {
                        info.escaped.insert(r);
                    });
                }
            }
            match &block.terminator {
                Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::Append),
                    arguments,
                    ..
                }) => {
                    if let [_, value] = arguments.as_slice() {
                        info.escaped.insert(*value);
                    }
                }
                Some(Terminator::Invoke {
                    target:
                        Target::Runtime(
                            RuntimeOp::Load
                            | RuntimeOp::RecordGet
                            | RuntimeOp::ArrayGet
                            | RuntimeOp::ArrayGetProved,
                        ),
                    ..
                })
                | None => {}
                Some(term) => term.visit_reads(|r| {
                    info.escaped.insert(r);
                }),
            }
        }

        info
    }
}

impl Calls {
    fn link(&mut self, use_site: Demand, source: Demand) {
        self.sources.entry(use_site).or_default().push(source);
    }

    fn runtime(
        &mut self,
        id: FunctionId,
        locals: &Aggregates<'_>,
        op: RuntimeOp,
        args: &[Register],
        dst: Option<Register>,
    ) {
        match (op, args, dst) {
            (RuntimeOp::Append, [xs, value], _) if locals.arrays.contains(xs) => {
                self.link(Invoke(id, *xs), Invoke(id, *value));
            }
            (RuntimeOp::Closure | RuntimeOp::ClosureAddress, [src, ..], Some(r)) => {
                self.link(Invoke(id, r), Invoke(id, *src));
            }
            (RuntimeOp::Load | RuntimeOp::RecordGet, [obj, key], Some(r))
                if !locals.escaped.contains(obj)
                    && let Some(slots) = locals.fields.get(obj)
                    && let Some(i) =
                        locals.index.get(key).and_then(|&n| usize::try_from(n).ok())
                    && let Some(&src) = slots.get(i) =>
            {
                self.link(Invoke(id, r), Invoke(id, src));
            }
            (RuntimeOp::ArrayGet | RuntimeOp::ArrayGetProved, [xs, _], Some(r))
                if locals.arrays.contains(xs) && !locals.escaped.contains(xs) =>
            {
                self.link(Invoke(id, r), Invoke(id, *xs));
            }
            (RuntimeOp::ParJoin, [left, _, _, right, ..], _) => {
                for &address in [left, right] {
                    self.link(Run(id), Invoke(id, address));
                }
            }
            (
                RuntimeOp::WithCtl
                | RuntimeOp::WithCtlFast
                | RuntimeOp::HandlerPushFnFrame
                | RuntimeOp::HandlerPushFn,
                _,
                _,
            ) => {
                self.open.insert(Run(id));
            }
            _ => {}
        }
    }

    fn collect(&mut self, program: &Program, id: FunctionId, blocks: &[&Block]) {
        let Some(func) = program.functions.get(id.0) else {
            return;
        };
        let locals = if blocks.iter().any(|b| {
            matches!(
                b.terminator,
                Some(Terminator::Invoke {
                    target: Target::Indirect { .. },
                    ..
                })
            )
        }) {
            Aggregates::collect(blocks)
        } else {
            Aggregates::default()
        };
        for block in blocks {
            for &(dst, ref inst) in &block.instructions {
                match inst {
                    Instruction::FunctionAddress(target) => {
                        self.references.entry(id).or_default().push(*target);
                        self.link(Invoke(id, dst), Run(*target));
                        // A callback can also be entered indirectly, with no
                        // direct call edge to describe its arguments.
                        if let Some(entry) = program
                            .functions
                            .get(target.0)
                            .and_then(|f| f.blocks.first())
                        {
                            self.open
                                .extend(entry.params.iter().map(|&p| Invoke(*target, p)));
                        }
                    }
                    Instruction::RuntimeCall { op, arguments } => {
                        self.runtime(id, &locals, *op, arguments, Some(dst));
                    }
                    _ => {}
                }
            }
            match &block.terminator {
                Some(Terminator::Return(r)) => self.link(InvokeResult(id), Invoke(id, *r)),
                Some(Terminator::Jump(target, args)) => {
                    if let Some(dest) = func.blocks.get(target.0) {
                        for (&param, &src) in dest.params.iter().zip(args) {
                            self.link(Invoke(id, param), Invoke(id, src));
                        }
                    }
                }
                Some(Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    keep_result,
                    ..
                }) => {
                    let dst = func
                        .blocks
                        .get(normal.0)
                        .and_then(|b| b.params.first())
                        .copied()
                        .filter(|_| *keep_result);
                    match target {
                        Target::Runtime(op) => self.runtime(id, &locals, *op, arguments, dst),
                        Target::Indirect { address, .. } => {
                            self.link(Run(id), Invoke(id, *address));
                        }
                        Target::Function(callee)
                        | Target::FunctionWithEnv {
                            function: callee, ..
                        } => {
                            self.references.entry(id).or_default().push(*callee);
                            self.link(Run(id), Run(*callee));
                            if let Some(entry) = program
                                .functions
                                .get(callee.0)
                                .and_then(|f| f.blocks.first())
                            {
                                for (&param, &src) in entry.params.iter().zip(arguments) {
                                    self.link(Invoke(*callee, param), Invoke(id, src));
                                }
                            }
                            if let Some(r) = dst {
                                self.link(Invoke(id, r), InvokeResult(*callee));
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
    }

    fn needs_scheduler(&self, export: FunctionId) -> bool {
        // A recursive helper may be shared by synchronous and asynchronous
        // exports. Only the current export can supply its arguments here.
        let mut reachable = HashSet::new();
        let mut queue = vec![export];
        while let Some(f) = queue.pop() {
            if reachable.insert(f)
                && let Some(next) = self.references.get(&f)
            {
                queue.extend(next);
            }
        }
        if reachable.is_disjoint(&self.scheduler) {
            return false;
        }
        let mut seen = HashSet::new();
        let mut pending = vec![Run(export)];
        while let Some(node) = pending.pop() {
            if !reachable.contains(&node.owner()) || !seen.insert(node) {
                continue;
            }
            if self.open.contains(&node) || matches!(node, Run(f) if self.scheduler.contains(&f)) {
                return true;
            }
            if let Some(deps) = self.sources.get(&node) {
                pending.extend(deps);
            } else if !matches!(node, Run(_)) {
                // Opaque producer (e.g. an indexed read from a mutable
                // collection). Its target could be any reachable address.
                return true;
            }
        }
        false
    }
}

pub(crate) fn mark_task_exports(program: &mut Program) {
    if program.exports.is_empty() || !(program.target.is_js() || program.target.is_py()) {
        return;
    }
    // Most libraries do not use tasks. Skip the callback analysis when
    // there is no scheduler entry in any live block.
    let mut graph = Calls::default();
    let mut live = Vec::new();
    for (index, func) in program.functions.iter().enumerate() {
        let id = FunctionId(index);
        let blocks: Vec<_> = crate::live_rpo(program, func)
            .into_iter()
            .filter_map(|b| func.blocks.get(b.0))
            .collect();
        if blocks.iter().any(|block| {
            matches!(block.terminator, Some(Terminator::Invoke {target: Target::Runtime(op), ..}) if schedules(op))
                || block.instructions.iter().any(|(_, inst)| matches!(inst, Instruction::RuntimeCall {op, ..} if schedules(*op)))
        }) {
            graph.scheduler.insert(id);
        }
        live.push((id, blocks));
    }
    if graph.scheduler.is_empty() {
        return;
    }
    for (id, blocks) in live {
        graph.collect(program, id, &blocks);
    }
    for export in &mut program.exports {
        export.is_async |= graph.needs_scheduler(export.function);
    }
}
