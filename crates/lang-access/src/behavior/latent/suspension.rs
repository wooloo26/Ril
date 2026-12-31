//! A control handler which only packages or unwinds its continuation cannot resume it.
//! A matching, unconditional operation therefore splits the current execution
//! from work reached only on resumption. All other handlers keep the whole body.

use std::collections::BTreeMap;

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Resolution};
use lang_source::span::Span;
use lang_syntax::syntax::{Ast, Expr, ExprId, StmtId, StmtKind};
use lang_ty::TypedProgram;

use super::{
    Binding, Call, Collector, Graph, Location, Owner, Projection, Suspension, Value,
    values::Evaluator,
};

use super::{BehaviorCondition, BehaviorInput, Origin, Source, Sources};
use crate::{check::Operation, guard::Guard};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SuspensionSummary {
    pub until: Suspension,
    pub prefix: PhaseSummary,
    /// Absent if cancellation must conservatively use the producer.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cleanup: Option<PhaseSummary>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct PhaseSummary {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub behaviors: Vec<BehaviorCondition>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<BehaviorInput>,
}

impl PhaseSummary {
    fn from_sources(program: &TypedProgram, producer: Owner, sources: &Sources) -> Self {
        let (behaviors, inputs) = sources.export(program, producer);
        Self { behaviors, inputs }
    }

    fn sources(&self, owner: Owner) -> Sources {
        let mut out = Sources::default();
        out.import_inputs(owner, &self.inputs);
        for event in &self.behaviors {
            out.insert(
                Source {
                    kind: Some(event.kind),
                    origin: Origin::Unknown,
                    in_defer: false,
                    cleanup_only: event.cleanup_only,
                    via_handlers: event
                        .via_handlers
                        .iter()
                        .cloned()
                        .map(|h| (owner, h))
                        .collect(),
                },
                Guard::import(&event.when),
            );
        }
        out
    }
}

fn operation(program: &TypedProgram, path: Span) -> Option<Operation> {
    let id = program.hir.resolve(path)?.definition()?;
    Operation::at(program, id, path)
}

impl Operation {
    fn as_input(&self, program: &TypedProgram, param: DefinitionId) -> Option<Suspension> {
        let lang_ty::Ty::Callable(signature) = program.bindings.get(&param)?.base_ty() else {
            return None;
        };
        self.in_signature(program, signature)
    }

    pub(super) fn in_signature(
        &self,
        program: &TypedProgram,
        signature: &lang_ty::Callable,
    ) -> Option<Suspension> {
        if !signature.effects.contains(&self.effect) {
            return None;
        }
        Some(Suspension {
            effect: self.effect.clone(),
            operation: program.hir.definition(self.id).name.value.clone(),
        })
    }
}

fn does_not_resume(program: &TypedProgram, ast: &Ast, expr: ExprId) -> bool {
    let data = |id| does_not_resume(program, ast, id);
    match &ast.expr(expr).value {
        Expr::Path(_) | Expr::Unit | Expr::Literal(_) => true,
        Expr::Tuple(items) => items.iter().copied().all(data),
        Expr::Wrap { args, .. } => args.iter().all(|arg| data(arg.value)),
        Expr::Call { callee, args } => {
            let Expr::Path(path) = &ast.expr(*callee).value else {
                return false;
            };
            program
                .hir
                .resolve(path.span)
                .and_then(Resolution::definition)
                .is_some_and(|id| {
                    matches!(program.hir.definition(id).kind, DefinitionKind::Variant(_))
                        || program.hir.intrinsic(id) == Some(Intrinsic::UnwindCtl)
                })
                && args.iter().all(|arg| data(arg.value))
        }
        Expr::Block { statements, .. } => matches!(statements.as_slice(),
            [stmt] if matches!(ast.stmt(*stmt).value.kind, StmtKind::Expr(value) if data(value))),
        _ => false,
    }
}

fn direct_call(ast: &Ast, stmt: StmtId) -> Option<(Span, Span)> {
    let stmt = &ast.stmt(stmt).value;
    if !stmt.attrs.is_empty() {
        return None;
    }
    let StmtKind::Expr(id) = stmt.kind else {
        return None;
    };
    let call = ast.expr(id);
    let Expr::Call { callee, .. } = call.value else {
        return None;
    };
    let Expr::Path(path) = &ast.expr(callee).value else {
        return None;
    };
    Some((call.span, path.span))
}

struct Boundary {
    operation: Operation,
    site: Span,
    callee: Span,
    scope: Span,
}

fn boundary(program: &TypedProgram, (file, id): Location) -> Option<Boundary> {
    let ast = &program.hir.file(file).ast;
    let block = ast.expr(id);
    let Expr::Block { statements, .. } = &block.value else {
        return None;
    };
    let [first, next, ..] = statements.as_slice() else {
        return None;
    };
    let binding = &ast.stmt(*first).value;
    let StmtKind::With(handlers) = &binding.kind else {
        return None;
    };
    let [handler] = handlers.as_slice() else {
        return None;
    };
    if !handler.is_ctl || !binding.attrs.is_empty() {
        return None;
    }
    let Expr::Closure { body, .. } = ast.expr(handler.value).value else {
        return None;
    };
    if !does_not_resume(program, ast, body) {
        return None;
    }
    let operation = operation(program, handler.operation.span)?;
    let (site, callee) = direct_call(ast, *next)?;
    Some(Boundary {
        operation,
        site,
        callee,
        scope: block.span,
    })
}

impl Graph {
    pub(super) fn split_suspensions(&mut self, collector: &mut Collector<'_>) {
        let program = collector.program;
        let mut dormant: BTreeMap<Owner, Vec<(Span, Owner)>> = BTreeMap::new();
        let mut resumed = Vec::new();
        for binding in self.bindings.values() {
            let Binding::Continuation(owner, handler) = binding else {
                continue;
            };
            let Some(&block) = self.scopes.get(handler) else {
                continue;
            };
            let Some(cut) = boundary(program, block) else {
                continue;
            };
            let rest = Owner::Suspended(cut.site);
            if operation(program, cut.callee).as_ref() == Some(&cut.operation) {
                // Evaluate the operation's arguments before suspension. A
                // following expression outside this block still runs now.
                let suffix = Span::new(cut.site.file, cut.site.end, cut.scope.end);
                dormant.entry(*owner).or_default().push((suffix, rest));
                if let Some(span) = super::effects::declaration(program, *owner) {
                    self.dormant.entry(span).or_default().push(suffix);
                }
                self.suspended.entry(*handler).or_default().insert(rest);
                self.cleanups.entry(*handler).or_default();
            } else if let Some(param) = program
                .hir
                .resolve(cut.callee)
                .and_then(Resolution::definition)
                && matches!(self.bindings.get(&param), Some(Binding::Parameter(root, _)) if root == owner)
                && let Some(until) = cut.operation.as_input(program, param)
                && let Some(usage) = self
                    .invoked
                    .iter_mut()
                    .find(|u| u.owner == *owner && u.span == cut.site)
            {
                // An arbitrary producer may return without suspending, so
                // keep the code following its invocation in the caller.
                let mut full = usage.clone();
                full.owner = rest;
                resumed.push(full);
                usage.until = Some(until);
                self.suspended.entry(*handler).or_default().insert(rest);
                let mut cleanup = usage.clone();
                cleanup.owner = Owner::Cleanup(cut.site);
                cleanup.action = super::Action::Unwind;
                self.cleanups
                    .entry(*handler)
                    .or_default()
                    .insert(cleanup.owner);
                resumed.push(cleanup);
            }
        }
        self.invoked.extend(resumed);
        if !dormant.is_empty() {
            let relocate = |owner: &mut Owner, at: Span| {
                if let Some(ranges) = dormant.get(owner)
                    && let Some((_, dest)) = ranges
                        .iter()
                        .find(|(r, _)| r.file == at.file && r.start <= at.start && at.end <= r.end)
                {
                    *owner = *dest;
                }
            };
            for (rule, origin) in collector.rules.iter_mut().zip(&collector.origins) {
                if let Some(at) = origin.at {
                    relocate(&mut rule.conclusion.owner, at);
                }
            }
            for usage in &mut self.invoked {
                relocate(&mut usage.owner, usage.span);
            }
        }
        // Public producers may be consumed by a different compilation unit.
        self.producer_prefixes(collector);
    }

    pub(in crate::behavior) fn suspension_summary(
        &self,
        program: &TypedProgram,
        producer: Owner,
        signature: &lang_ty::Callable,
    ) -> Option<SuspensionSummary> {
        let ((_, op), prefix) = self
            .prefixes
            .iter()
            .find(|((owner, _), _)| *owner == producer)?;
        let until = op.in_signature(program, signature)?;
        let cleanup = self.cleanups.get(prefix).map(|owners| {
            let mut all = Sources::default();
            for owner in owners {
                if let Some(events) = self.behaviors.get(owner) {
                    all.merge(events);
                }
            }
            PhaseSummary::from_sources(program, producer, &all)
        });
        Some(SuspensionSummary {
            until,
            prefix: PhaseSummary::from_sources(
                program,
                producer,
                self.behaviors.get(prefix).unwrap_or(&Sources::default()),
            ),
            cleanup,
        })
    }

    pub(super) fn import_suspension(
        &mut self,
        program: &TypedProgram,
        id: DefinitionId,
        summary: &SuspensionSummary,
    ) {
        let Some(effect) = program
            .callables
            .get(&id)
            .and_then(|c| c.effects.iter().find(|e| **e == summary.until.effect))
        else {
            return;
        };
        let Some(parent) = program.effect_definition(effect) else {
            return;
        };
        let Some(op) = program.hir.effect_operations(parent).find(|&op| {
            program.hir.definition(op).name.value == summary.until.operation
                && program.hir.is_ctl_operation(op)
        }) else {
            return;
        };
        let site = program.hir.definition(id).name.span;
        let producer = Owner::Fn(id);
        let prefix = Owner::Before(site);
        self.prefixes.insert(
            (
                producer,
                Operation {
                    id: op,
                    effect: effect.clone(),
                },
            ),
            prefix,
        );
        self.producers.insert(site, producer);
        self.behaviors
            .insert(prefix, summary.prefix.sources(producer));
        if let Some(cleanup) = &summary.cleanup {
            let action = Owner::Cleanup(site);
            self.cleanups.entry(prefix).or_default().insert(action);
            self.behaviors.insert(action, cleanup.sources(producer));
        }
    }

    fn producer_prefixes(&mut self, collector: &mut Collector<'_>) {
        let program = collector.program;
        let mut sites = BTreeMap::new();
        for (&owner, bodies) in &self.bodies {
            // The first expression is the whole function or closure. Other
            // entries are results of individual return statements.
            let Some(&(file, root)) = bodies.first() else {
                continue;
            };
            let ast = &program.hir.file(file).ast;
            let Expr::Block { statements, .. } = &ast.expr(root).value else {
                continue;
            };
            let mut defers = Vec::new();
            let mut direct = true;
            for &stmt in statements {
                if matches!(
                    ast.stmt(stmt).value.kind,
                    StmtKind::With(_) | StmtKind::WithCall { .. }
                ) {
                    break;
                }
                if let Some((site, callee)) = direct_call(ast, stmt)
                    && let Some(op) = operation(program, callee)
                    && program.hir.is_ctl_operation(op.id)
                {
                    sites.insert(owner, site);
                    let before = Owner::Before(site);
                    self.prefixes.insert((owner, op), before);
                    self.producers.insert(site, owner);
                    // A straight-line prefix of defer registrations runs
                    // its cleanups only on resumption or cancellation.
                    if direct
                        && matches!(ast.stmt(stmt).value.kind,StmtKind::Expr(id)
                        if matches!(&ast.expr(id).value,Expr::Call{args,..} if args.iter().all(|a|matches!(ast.expr(a.value).value, Expr::Literal(_) | Expr::Path(_) | Expr::Unit))))
                    {
                        self.cleanups.insert(before, defers.into_iter().collect());
                    }
                    break;
                }
                if matches!(ast.stmt(stmt).value.kind, StmtKind::Defer { .. }) {
                    defers.push(Owner::Defer(ast.stmt(stmt).span));
                } else {
                    direct = false;
                }
            }
        }
        if sites.is_empty() {
            return;
        }
        // Keep all unlocated facts and every argument of the operation.
        // The original owner is unchanged for ordinary calls and resumption.
        let prefix = |owner, at: Option<Span>| {
            let &site = sites.get(&owner)?;
            (!at.is_some_and(|at| at.file == site.file && at.start >= site.end))
                .then_some(Owner::Before(site))
        };
        let mut rules = Vec::new();
        for (index, (rule, origin)) in collector.rules.iter().zip(&collector.origins).enumerate() {
            if let Some(before) = prefix(rule.conclusion.owner, origin.at) {
                if let Some(cleanups) = self.cleanups.get(&before)
                    && rule.premises.iter().any(|p| cleanups.contains(&p.owner))
                {
                    continue;
                }
                let mut copy = rule.clone();
                copy.conclusion.owner = before;
                rules.push((
                    copy,
                    origin.clone(),
                    collector.rule_guards.get(&index).cloned(),
                ));
            }
        }
        for (rule, origin, guard) in rules {
            if let Some(guard) = guard {
                collector.rule_guards.insert(collector.rules.len(), guard);
            }
            collector.push_rule(rule, origin);
        }
        let mut invoked = Vec::new();
        for usage in &self.invoked {
            if let Some(before) = prefix(usage.owner, Some(usage.span)) {
                let mut copy = usage.clone();
                copy.owner = before;
                invoked.push(copy);
            }
        }
        self.invoked.extend(invoked);
    }
}

impl Evaluator<'_> {
    pub(super) fn until_suspension(
        &mut self,
        (file, arg): Location,
        call: &Call,
        parameter: usize,
        until: &Suspension,
    ) -> Option<Value> {
        let op = self.applied_operation(call, parameter, until)?;
        self.producer_value((file, arg), op)
    }

    pub(super) fn applied_operation(
        &self,
        call: &Call,
        parameter: usize,
        until: &Suspension,
    ) -> Option<Operation> {
        let callback =
            |outer: &lang_ty::Callable| match outer.parameters.get(parameter)?.ty.base_ty() {
                lang_ty::Ty::Callable(c) => Some(c.clone()),
                _ => None,
            };
        let receiver = self
            .graph
            .receivers
            .get(&call.site)
            .and_then(|&(file, expr)| {
                let span = self.program.hir.file(file).ast.expr(expr).span;
                match self.program.types.get(&span)?.base_ty() {
                    lang_ty::Ty::Callable(sig) => callback(sig),
                    _ => None,
                }
            });
        let effect = if let Some(signature) = &receiver {
            let mut matched = signature
                .effects
                .iter()
                .filter(|label| self.program.effect_may_instantiate_as(&until.effect, label));
            let first = matched.next()?;
            if matched.next().is_some() {
                return None;
            }
            first.clone()
        } else {
            let Owner::Fn(callee) = call.callee else {
                return None;
            };
            let template = callback(self.program.callables.get(&callee)?)?;
            let slot = template.effects.iter().position(|e| *e == until.effect)?;
            match self
                .program
                .effects
                .callback_types
                .get(&(call.site, callee, parameter))
                .map(lang_ty::Ty::base_ty)
            {
                Some(lang_ty::Ty::Callable(sig)) => sig.effects.get(slot)?.clone(),
                _ => until.effect.clone(),
            }
        };
        let hir = &self.program.hir;
        let parent = self.program.effect_definition(&effect)?;
        let definition = hir
            .effect_operations(parent)
            .find(|&id| hir.definition(id).name.value == until.operation)?;
        Some(Operation {
            id: definition,
            effect,
        })
    }

    fn producer_value(&mut self, loc: Location, op: Operation) -> Option<Value> {
        let at = self.program.hir.file(loc.0).ast.expr(loc.1).span;
        let guard = Guard::at(self.program, at);
        if guard.impossible() {
            return Some(Value::default());
        }
        self.producer_at(loc, op).map(|v| v.guarded(&guard))
    }

    fn producer_at(&mut self, (file, arg): Location, op: Operation) -> Option<Value> {
        let hir = &self.program.hir;
        let node = hir.file(file).ast.expr(arg);
        let owner = match &node.value {
            Expr::If {
                yes, no: Some(no), ..
            } => {
                let mut result = self.producer_value((file, *yes), op.clone())?;
                result.merge(&self.producer_value((file, *no), op)?);
                return Some(result);
            }
            Expr::Block { statements, .. } if !self.graph.handlers.contains_key(&node.span) => {
                let StmtKind::Expr(expr) = hir.file(file).ast.stmt(*statements.last()?).value.kind
                else {
                    return None;
                };
                return self.producer_value((file, expr), op);
            }
            Expr::Closure { .. } => Owner::Closure(node.span),
            Expr::Path(path) => {
                let id = hir.resolve(path.span)?.definition()?;
                if let Some(Binding::From(inits)) = self.graph.bindings.get(&id)
                    && let [(loc, None)] = inits.as_slice()
                    && !self.graph.loop_values.contains_key(&id)
                    && self.enter_binding(id)
                {
                    let value = self.producer_value(*loc, op);
                    self.active.remove(&id);
                    return value;
                }
                if let Some(Binding::Parameter(_, _)) = self.graph.bindings.get(&id) {
                    // Forward the promise only if this formal has the very
                    // same effect instance in its own declared signature.
                    let next = op.as_input(self.program, id)?;
                    let mut value = self.value((file, arg));
                    for sources in value.0.values_mut() {
                        sources.until(&next);
                    }
                    return Some(value);
                }
                Owner::Fn(id)
            }
            _ => return None,
        };
        let prefix = *self.graph.prefixes.get(&(owner, op))?;
        let mut value = self.callable(prefix);
        if let Some(cleanups) = self.graph.cleanups.get(&prefix) {
            let sources = value.0.entry(Projection::Cleanup(None)).or_default();
            if let Owner::Before(site) = prefix
                && !cleanups.is_empty()
            {
                sources.insert(Source::target(Owner::Cleanup(site)), Guard::default());
            }
            for cleanup in cleanups {
                if let Some(events) = self.graph.behaviors.get(cleanup) {
                    sources.merge(events);
                }
            }
        } else {
            value.bound_cleanup();
        }
        Some(value)
    }
}
