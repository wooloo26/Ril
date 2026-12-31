//! Guarded fixed point. Normalize direct sources to their enclosing owner
//! after each step. Keep input sources symbolic until a caller supplies a
//! value. Once stable, materialize the live Horn edges for witnesses.

use super::*;
use crate::{behavior::CallEdges, horn};
use values::Evaluator;

struct Step {
    owner: Owner,
    site: Option<Span>,
    sources: Sources,
    /// A contribution from an existing Horn edge preserves the original
    /// diagnostic, including the specialized reason for a direct event.
    rule: Option<usize>,
}

impl Graph {
    pub(super) fn initialize(&mut self, collector: &Collector<'_>) {
        let exports: BTreeMap<_, _> = collector
            .imports
            .functions
            .keys()
            .map(|&id| (collector.program.hir.export_name(id), id))
            .collect();
        for (&def, summary) in &collector.imports.behaviors {
            let owner = Owner::Fn(def);
            if let Some(suspension) = &summary.suspension {
                self.import_suspension(collector.program, def, suspension);
            }
            self.behaviors
                .entry(owner)
                .or_default()
                .import_inputs(owner, &summary.behavior_inputs);
            for item in summary
                .direct_behaviors
                .iter()
                .filter(|e| e.cleanup_only || !e.via_handlers.is_empty())
            {
                let mut source = Source::direct(BFact {
                    owner,
                    kind: item.kind,
                });
                source.cleanup_only = item.cleanup_only;
                source.via_handlers = item
                    .via_handlers
                    .iter()
                    .cloned()
                    .map(|h| (owner, h))
                    .collect();
                self.behaviors
                    .entry(owner)
                    .or_default()
                    .insert(source, Guard::import(&item.when));
            }
            if let Some(outputs) = &summary.returned_behavior {
                let mut value = Value::default();
                for out in outputs {
                    if let Some(&callee) =
                        out.callee.as_ref().and_then(|symbol| exports.get(symbol))
                    {
                        self.result_targets.insert(owner, callee);
                    }
                    let sources = value.0.entry(out.projection.clone()).or_default();
                    sources.import_inputs(owner, &out.inputs);
                    for effect in &out.effects {
                        let mut source = Source::opaque();
                        if let Some(input) = &effect.input {
                            source.origin = Origin::Input(
                                if effect.on_invoke {
                                    Owner::Invocation
                                } else {
                                    owner
                                },
                                Input {
                                    parameter: input.parameter,
                                    projection: input.projection.clone(),
                                    arguments: Some(crate::guard::CallArguments::import(
                                        &input.arguments,
                                    )),
                                    required: None,
                                    handled: Vec::new(),
                                    until: input.until.clone(),
                                },
                            );
                        } else if let Some(label) = &effect.effect {
                            source.origin = Origin::Effect(label.clone(), effect.operation.clone());
                        }
                        sources.insert(source, Guard::import(&effect.when));
                    }
                    for fact in &out.behaviors {
                        sources.insert(
                            Source {
                                kind: Some(fact.kind),
                                origin: Origin::Unknown,
                                in_defer: false,
                                cleanup_only: fact.cleanup_only,
                                via_handlers: fact
                                    .via_handlers
                                    .iter()
                                    .cloned()
                                    .map(|h| (owner, h))
                                    .collect(),
                            },
                            Guard::import(&fact.when),
                        );
                    }
                }
                self.returns.insert(owner, value);
            }
        }
        self.bodies.retain(|&owner, _| {
            let signature = match owner {
                Owner::Fn(id) => collector.program.callables.get(&id),
                Owner::Closure(span) => match collector.program.types.get(&span) {
                    Some(Ty::Callable(c)) => Some(c),
                    _ => None,
                },
                _ => None,
            };
            signature.is_some_and(|c| carries(collector.program, &c.result))
        });
        for (&owner, bodies) in &self.bodies {
            self.returns.entry(owner).or_default();
            if let [body] = bodies.as_slice()
                && let Some(target) = Self::returned_function(collector.program, *body)
            {
                self.result_targets.insert(owner, target);
            }
        }
        // A call through an immutable function value has a known result
        // template only when every link in its origin is unambiguous.
        let mut unresolved = self.receivers.clone();
        loop {
            let previous = unresolved.len();
            unresolved.retain(|&site, receiver| {
                if let Some(target) = self.receiver_target(collector.program, *receiver)
                    && let Some(call) = self.indirect_calls.get(&site)
                {
                    self.call(site, Owner::Fn(target), call.args.clone());
                    false
                } else {
                    true
                }
            });
            if unresolved.is_empty() || unresolved.len() == previous {
                break;
            }
        }
    }

    fn returned_function(program: &TypedProgram, (file, expr): Location) -> Option<DefinitionId> {
        let ast = &program.hir.file(file).ast;
        let mut node = ast.expr(expr);
        while let Expr::Block { statements, .. } = &node.value {
            let [stmt] = statements.as_slice() else {
                return None;
            };
            let lang_syntax::syntax::StmtKind::Expr(value) = ast.stmt(*stmt).value.kind else {
                return None;
            };
            node = ast.expr(value);
        }
        let Expr::Path(path) = &node.value else {
            return None;
        };
        let def = program.hir.resolve(path.span)?.definition()?;
        let result = &program.callables.get(&def)?.result;
        (program.hir.operation_effect(def).is_none() && carries(program, result)).then_some(def)
    }

    fn receiver_target(&self, program: &TypedProgram, mut loc: Location) -> Option<DefinitionId> {
        let mut seen = BTreeSet::new();
        loop {
            let (file, id) = loc;
            let node = program.hir.file(file).ast.expr(id);
            if let Some(callees) = self.calls.get(&node.span) {
                let mut targets = callees
                    .keys()
                    .map(|owner| self.result_targets.get(owner).copied());
                let target = targets.next()??;
                return targets.all(|known| known == Some(target)).then_some(target);
            }
            let Expr::Path(path) = &node.value else {
                return None;
            };
            let def = program.hir.resolve(path.span)?.definition()?;
            if !seen.insert(def) || self.loop_values.contains_key(&def) {
                return None;
            }
            let Binding::From(values) = self.bindings.get(&def)? else {
                return None;
            };
            let [(source, None)] = values.as_slice() else {
                return None;
            };
            loc = *source;
        }
    }

    /// Resolve value identities independently of behavior rules. The access
    /// solver needs these before it can publish handler and row conditions.
    pub(super) fn solve_values(&mut self, collector: &mut Collector<'_>) {
        collector.rules.clear();
        collector.origins.clear();
        collector.rule_guards.clear();
        self.split_suspensions(collector);
        self.initialize(collector);
        for sources in self
            .behaviors
            .values_mut()
            .chain(self.returns.values_mut().flat_map(|v| v.0.values_mut()))
        {
            sources.0.retain(|source, _| source.kind.is_none());
        }
        let invoked = std::mem::take(&mut self.invoked);
        self.invoked.extend(
            invoked
                .iter()
                .filter(|u| matches!(u.owner, Owner::Suspended(_) | Owner::Cleanup(_)))
                .cloned(),
        );
        self.stabilize(collector, &CallEdges::new());
        self.invoked = invoked;
    }

    fn recursive_edges(&self, collector: &mut Collector<'_>) {
        // A recursive invocation can change its arguments, for example
        // swapping two callbacks, even though the owner is unchanged.
        for &(owner, site) in &self.recursive {
            for kind in BKind::ALL {
                let fact = BFact { owner, kind };
                collector.push_rule(
                    horn::Rule {
                        premises: vec![fact],
                        conclusion: fact,
                    },
                    RuleOrigin {
                        at: Some(site),
                        call: None,
                        cause: None,
                        detail: None,
                        follow_premise: Some(0),
                    },
                );
            }
        }
    }

    fn rule_step(
        &self,
        evaluator: &mut Evaluator<'_>,
        rule: &horn::Rule<BFact>,
        site: Option<Span>,
        condition: &Guard,
    ) -> Sources {
        let mut result = Sources::default();
        if condition.impossible() {
            return result;
        }
        match rule.premises.as_slice() {
            [] => {
                result.insert(Source::direct(rule.conclusion), condition.clone());
            }
            [input] => {
                let Some(available) = self.behaviors.get(&input.owner) else {
                    return result;
                };
                let call = site.and_then(|s| self.calls.get(&s)?.get(&input.owner));
                let uses = evaluator.activate(available, Some(input.kind), call);
                for (mut contribution, required) in uses.0 {
                    if contribution.kind != Some(rule.conclusion.kind) {
                        if let Origin::Input(_, slot) = &mut contribution.origin {
                            slot.required.get_or_insert(input.kind);
                        }
                        contribution.kind = Some(rule.conclusion.kind);
                    }
                    result.insert(contribution, condition.and(&required));
                }
            }
            // A joint trigger (such as a second failure during cleanup)
            // requires a path satisfying each of its direct premises.
            facts => {
                let mut when = condition.clone();
                for fact in facts {
                    let Some(required) = self
                        .behaviors
                        .get(&fact.owner)
                        .and_then(|s| s.0.get(&Source::direct(*fact)))
                    else {
                        return result;
                    };
                    when = when.and(required);
                }
                result.insert(Source::direct(rule.conclusion), when);
            }
        }
        result
    }

    fn merge_step(&mut self, step: &Step) -> bool {
        if step.sources.0.is_empty() {
            return false;
        }
        let summary = self.behaviors.entry(step.owner).or_default();
        let mut changed = false;
        for (src, guard) in &step.sources.0 {
            // A residual invocation input has already run without a
            // recoverable argument. It must not bind to a future caller.
            let mut normalized = if matches!(src.origin, Origin::Input(Owner::Invocation, _)) {
                let mut source = src.clone();
                source.origin = Origin::Unknown;
                source
            } else if matches!(src.origin, Origin::Input(..)) {
                let mut source = src.clone();
                source.in_defer |= matches!(step.owner, Owner::Defer(_));
                source
            } else {
                let Some(kind) = src.kind else { continue };
                Source::direct(BFact {
                    owner: step.owner,
                    kind,
                })
            };
            normalized.via_handlers.clone_from(&src.via_handlers);
            normalized.cleanup_only =
                src.cleanup_only && !src.in_defer && !matches!(step.owner, Owner::Defer(_));
            changed |= summary.insert(normalized, guard.clone());
        }
        changed
    }

    pub(super) fn solve(&mut self, collector: &mut Collector<'_>) {
        self.recursive_edges(collector);
        self.split_suspensions(collector);
        self.initialize(collector);
        let edges = Self::direct_calls(collector);
        let mut stable = self.stabilize(collector, &edges);
        let mut calls = edges.clone();
        for step in &stable {
            let Some(site) = step.site else { continue };
            for (source, when) in &step.sources.0 {
                if let Origin::Target(callee) = source.origin {
                    calls
                        .entry((step.owner, callee, site))
                        .or_insert_with(Guard::never)
                        .join(when);
                }
            }
        }
        // Reachability of the callable is independent of its behavior.
        // Seed cycles after discovering the targets, then propagate the
        // additional events through the same fixed point.
        if collector.seed_recursion(&calls, &edges) {
            stable = self.stabilize(collector, &edges);
        }
        Self::materialize(collector, stable);
    }

    fn direct_calls(collector: &Collector<'_>) -> CallEdges {
        let mut edges = CallEdges::new();
        for (idx, (rule, origin)) in collector.rules.iter().zip(&collector.origins).enumerate() {
            let ([from], Some(site)) = (rule.premises.as_slice(), origin.at) else {
                continue;
            };
            if matches!(rule.conclusion.owner, Owner::PostDefer(_))
                || from.kind != rule.conclusion.kind
            {
                continue;
            }
            let mut guard = Guard::at(collector.program, site);
            if let Some(extra) = collector.rule_guards.get(&idx) {
                guard = guard.and(extra);
            }
            if !guard.impossible() {
                edges
                    .entry((rule.conclusion.owner, from.owner, site))
                    .or_insert_with(Guard::never)
                    .join(&guard);
            }
        }
        edges
    }

    fn stabilize(&mut self, collector: &Collector<'_>, edges: &CallEdges) -> Vec<Step> {
        let program = collector.program;
        let conditions: Vec<_> = collector
            .origins
            .iter()
            .enumerate()
            .map(|(idx, origin)| {
                let guard = origin
                    .at
                    .map(|at| Guard::at(program, at))
                    .unwrap_or_default();
                if let Some(extra) = collector.rule_guards.get(&idx) {
                    guard.and(extra)
                } else {
                    guard
                }
            })
            .collect();
        loop {
            let mut evaluator = Evaluator::new(self, program);
            let mut steps = Vec::with_capacity(collector.rules.len() + self.invoked.len());
            for (index, ((rule, origin), condition)) in collector
                .rules
                .iter()
                .zip(&collector.origins)
                .zip(&conditions)
                .enumerate()
            {
                let sources = self.rule_step(&mut evaluator, rule, origin.at, condition);
                if !sources.0.is_empty() {
                    steps.push(Step {
                        owner: rule.conclusion.owner,
                        site: origin.at,
                        sources,
                        rule: Some(index),
                    });
                }
            }
            for (&(owner, from, site), condition) in edges {
                let Some(available) = self.behaviors.get(&from) else {
                    continue;
                };
                let call = self.calls.get(&site).and_then(|m| m.get(&from));
                let mut sources = evaluator.activate(available, None, call);
                if !sources.0.is_empty() {
                    sources.guarded(condition);
                    steps.push(Step {
                        owner,
                        site: Some(site),
                        sources,
                        rule: None,
                    });
                }
            }
            for usage in &self.invoked {
                let sources = evaluator.invocation(usage);
                if !sources.0.is_empty() {
                    steps.push(Step {
                        owner: usage.owner,
                        site: Some(usage.span),
                        sources,
                        rule: None,
                    });
                }
            }
            let mut changed = self.grow_values(program);
            for step in &steps {
                changed |= self.merge_step(step);
            }
            if !changed {
                break steps;
            }
        }
    }

    /// One monotone step for stored results, loop-carried values and
    /// handler exits. Both kinds of obligations use the same substitution.
    pub(super) fn grow_values(&mut self, program: &TypedProgram) -> bool {
        let mut evaluator = Evaluator::new(self, program);
        let mut outputs = Vec::new();
        for (&owner, expressions) in &self.bodies {
            let mut value = Value::default();
            for &expr in expressions {
                value.merge(&evaluator.value(expr));
            }
            outputs.push((owner, value));
        }
        let loops: Vec<_> = self
            .loop_values
            .keys()
            .map(|&def| (def, evaluator.initializers(def)))
            .collect();
        let exits: Vec<_> = self
            .scopes
            .iter()
            .map(|(&owner, &expr)| (owner, evaluator.value(expr)))
            .collect();
        let mut changed = false;
        for (def, value) in loops {
            changed |= self.loop_values.entry(def).or_default().grow(&value);
        }
        for (owner, value) in outputs {
            changed |= self.returns.entry(owner).or_default().grow(&value);
        }
        for (owner, value) in exits {
            changed |= self.exits.entry(owner).or_default().grow(&value);
        }
        changed
    }

    fn materialize(collector: &mut Collector<'_>, steps: Vec<Step>) {
        let old = std::mem::take(&mut collector.rules);
        let origins = std::mem::take(&mut collector.origins);
        let mut cleanups = BTreeSet::new();
        let mut opaque_calls = BTreeSet::new();
        for step in steps {
            let mut retained = false;
            for source in step.sources.0.keys() {
                let Some(kind) = source.kind else { continue };
                if source.cleanup_only && !source.in_defer && !matches!(step.owner, Owner::Defer(_))
                {
                    continue;
                }
                let premise = match source.origin {
                    Origin::Input(..) | Origin::Target(_) | Origin::Effect(..) => continue,
                    _ if source.cleanup_only => None,
                    Origin::Known(fact) => Some(fact),
                    Origin::Unknown => None,
                };
                if kind == BKind::Diverge
                    && matches!(source.origin, Origin::Unknown)
                    && let Some(span) = step.site
                    && opaque_calls.insert(span)
                {
                    collector
                        .direct_diverges
                        .push(crate::behavior::DirectBehaviorSite {
                            span,
                            enclosing_fn: match step.owner {
                                Owner::Fn(id) => Some(id),
                                Owner::Closure(at) => collector
                                    .closures_meta
                                    .iter()
                                    .find(|c| c.span == at)
                                    .and_then(|c| c.enclosing),
                                _ => None,
                            },
                            cause: WitnessCause::IndirectCall,
                            detail: None,
                            explicit: false,
                        });
                }
                let origin = RuleOrigin {
                    at: step.site,
                    call: None,
                    // A callback chosen by the implementation contributes
                    // its concrete allocation cost. A handler selected by
                    // an argument's effect row remains polymorphic.
                    cause: (premise.is_none() || !source.via_handlers.is_empty())
                        .then_some(WitnessCause::IndirectCall),
                    detail: Some("invocation through a callable or continuation".to_owned()),
                    follow_premise: premise.map(|_| 0),
                };
                if let Some(site) = step.site
                    && source.in_defer
                    && kind == BKind::Panic
                    && !matches!(step.owner, Owner::Defer(_))
                {
                    let cleanup = Owner::Defer(site);
                    if cleanups.insert(site) {
                        let parent = if let Owner::Fn(id) = step.owner {
                            Some(id)
                        } else {
                            None
                        };
                        collector.defer_records.push((
                            site,
                            parent,
                            cleanup,
                            Owner::PostDefer(site),
                            false,
                        ));
                    }
                    collector.push_rule(
                        horn::Rule {
                            premises: premise.into_iter().collect(),
                            conclusion: BFact {
                                owner: cleanup,
                                kind,
                            },
                        },
                        origin.clone(),
                    );
                }
                if let Some(index) = step.rule
                    && let (Some(rule), Some(original)) = (old.get(index), origins.get(index))
                    && (rule.premises.len() != 1 || rule.premises.first() == premise.as_ref())
                {
                    if !retained {
                        collector.push_rule(rule.clone(), original.clone());
                        retained = true;
                    }
                    continue;
                }
                collector.push_rule(
                    horn::Rule {
                        premises: premise.into_iter().collect(),
                        conclusion: BFact {
                            owner: step.owner,
                            kind,
                        },
                    },
                    origin,
                );
            }
        }
    }
}
