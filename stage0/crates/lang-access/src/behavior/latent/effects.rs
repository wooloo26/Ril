//! The access pass needs callable identities before the handler rules can be
//! finalized. Reuse the value graph, including its stored fields, back edges,
//! suspended bodies and armed cleanups. No inferred behavior is a premise.

use super::*;
use crate::guard::{CallArguments, EffectPhase};
use values::Evaluator;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct ActionInput {
    /// An outer formal is not a positional argument of this closure.
    pub captured: Option<DefinitionId>,
    pub parameter: usize,
    pub projection: Projection,
    pub until: Option<Suspension>,
    pub arguments: CallArguments,
}

/// A known prefix ends after evaluating the operation's arguments. Only
/// cleanups proved dormant by the suspension analysis may be excluded.
struct Prefix {
    end: Span,
    dormant: Vec<Span>,
}

pub(crate) enum ActionTarget {
    Parameter(ActionInput),
    Body(Span, EffectPhase, CallArguments),
    Effect(String, Option<String>),
    Stored(crate::EffectInput, bool),
    Opaque,
}

#[derive(Default)]
pub(crate) struct EffectPlan {
    graph: Graph,
    local: BTreeMap<Span, Owner>,
    invocations: BTreeMap<Span, Vec<usize>>,
    prefixes: BTreeMap<Span, Prefix>,
}

pub(super) fn declaration(program: &TypedProgram, owner: Owner) -> Option<Span> {
    match owner {
        Owner::Fn(def) => Some(program.hir.definition(def).name.span),
        Owner::Closure(span) => Some(span),
        _ => None,
    }
}

impl EffectPlan {
    pub(crate) fn collect(
        program: &TypedProgram,
        analysis: &crate::Analysis,
        imports: &crate::ImportedAccess,
        reachable: Option<&std::collections::HashSet<DefinitionId>>,
    ) -> Self {
        let (mut collector, _) =
            crate::behavior::collect(program, analysis, imports, Default::default(), reachable);
        let mut graph = std::mem::take(&mut collector.latent);
        let local = graph
            .bodies
            .keys()
            .filter_map(|&o| Some((declaration(program, o)?, o)))
            .collect();
        graph.solve_values(&mut collector);
        let mut plan = Self {
            graph,
            local,
            ..Self::default()
        };
        for (index, usage) in plan.graph.invoked.iter().enumerate() {
            if matches!(usage.action, Action::Call | Action::Unwind)
                && matches!(
                    usage.owner,
                    Owner::Fn(_) | Owner::Closure(_) | Owner::Defer(_)
                )
            {
                plan.invocations.entry(usage.span).or_default().push(index);
            }
        }
        for (&end, &producer) in &plan.graph.producers {
            let Some(span) = declaration(program, producer) else {
                continue;
            };
            let dormant = plan
                .graph
                .cleanups
                .get(&Owner::Before(end))
                .into_iter()
                .flatten()
                .filter_map(|owner| match owner {
                    Owner::Defer(d) => Some(*d),
                    _ => None,
                })
                .collect();
            plan.prefixes.insert(span, Prefix { end, dormant });
        }
        plan
    }

    /// Keep formal invocations symbolic until the value is supplied. A
    /// closure can capture a parameter of an outer function, which binds
    /// when that function returns. Its own inputs bind at invocation.
    pub(crate) fn add_event(
        &mut self,
        owner: Span,
        label: Option<&str>,
        operation: Option<&str>,
        input: Option<&ActionInput>,
        guard: &Guard,
    ) -> bool {
        let Some(&body) = self.local.get(&owner) else {
            return false;
        };
        let mut source = Source::opaque();
        if let Some(input) = input {
            let target = match input.captured {
                None => Some((body, input.parameter)),
                Some(def) => match self.graph.bindings.get(&def) {
                    Some(Binding::Parameter(parent, idx)) => Some((*parent, *idx)),
                    _ => None,
                },
            };
            if let Some((origin, parameter)) = target {
                source.origin = Origin::Input(
                    origin,
                    Input {
                        parameter,
                        projection: input.projection.clone(),
                        arguments: Some(input.arguments.clone()),
                        until: input.until.clone(),
                        required: None,
                        handled: Vec::new(),
                    },
                );
            }
        } else if let Some(effect) = label {
            source.origin = Origin::Effect(effect.to_owned(), operation.map(String::from));
        }
        self.graph
            .behaviors
            .entry(body)
            .or_default()
            .insert(source, guard.clone())
    }

    pub(crate) fn propagate_values(&mut self, program: &TypedProgram) {
        while self.graph.grow_values(program) {}
    }

    pub(crate) fn tracks(&self, span: Span) -> bool {
        self.local.contains_key(&span)
    }

    fn local_body(&self, program: &TypedProgram, owner: Owner) -> bool {
        declaration(program, owner).is_some_and(|span| self.local.get(&span) == Some(&owner))
    }

    /// Only the suffix in the delimited block moves to the continuation.
    /// Argument evaluation and expressions after the block still execute.
    pub(crate) fn suspended(&self, owner: Span, site: Span) -> bool {
        self.graph.dormant.get(&owner).is_some_and(|spans| {
            spans
                .iter()
                .any(|s| s.file == site.file && s.start <= site.start && site.end <= s.end)
        })
    }

    /// An unlocated rule is kept in both phases. Dropping such a rule
    /// would turn an incomplete proof into a stronger caller contract.
    pub(crate) fn phases(&self, body: Span, site: Option<Span>) -> (bool, bool) {
        let Some(prefix) = self.prefixes.get(&body) else {
            return (false, false);
        };
        let Some(site) = site.filter(|s| s.file == prefix.end.file) else {
            return (true, true);
        };
        let dormant = prefix
            .dormant
            .iter()
            .any(|d| d.start <= site.start && site.end <= d.end);
        (site.start < prefix.end.end && !dormant, dormant)
    }

    fn target(&self, program: &TypedProgram, owner: Owner) -> ActionTarget {
        let (body, phase) = match owner {
            Owner::Before(end) => (self.graph.producers.get(&end).copied(), EffectPhase::Prefix),
            Owner::Cleanup(end) => (
                self.graph.producers.get(&end).copied(),
                EffectPhase::Cleanup,
            ),
            _ => (Some(owner), EffectPhase::Full),
        };
        match body.and_then(|o| declaration(program, o)) {
            Some(span) => ActionTarget::Body(span, phase, CallArguments::default()),
            None => ActionTarget::Opaque,
        }
    }

    /// Keep result paths and entry guards even when the producing body is
    /// private. The caller only needs its guarded outward operations.
    pub(crate) fn returned(
        &self,
        program: &TypedProgram,
        mut record: impl FnMut(Span, &Projection, ActionTarget, &Guard),
    ) {
        for (&owner, result) in &self.graph.returns {
            let Some(span) = declaration(program, owner) else {
                continue;
            };
            for (projection, sources) in &result.0 {
                for (source, when) in &sources.0 {
                    if source.kind.is_some() {
                        continue;
                    }
                    let target = match &source.origin {
                        Origin::Input(from, slot)
                            if *from == owner || *from == Owner::Invocation =>
                        {
                            ActionTarget::Stored(
                                crate::EffectInput {
                                    parameter: slot.parameter,
                                    projection: slot.projection.clone(),
                                    arguments: slot
                                        .arguments
                                        .as_ref()
                                        .map(|a| a.export(parameters(program, owner)))
                                        .unwrap_or_default(),
                                    until: slot.until.clone(),
                                },
                                *from == Owner::Invocation,
                            )
                        }
                        Origin::Target(o) => self.target(program, *o),
                        Origin::Effect(e, op) => ActionTarget::Effect(e.clone(), op.clone()),
                        _ => ActionTarget::Opaque,
                    };
                    record(span, projection, target, when);
                }
            }
        }
    }

    fn actions(
        &self,
        program: &TypedProgram,
        caller: Span,
        sources: Sources,
        args: &CallArguments,
        site: Span,
    ) -> Vec<(ActionTarget, Guard)> {
        let mut result = Vec::new();
        let mut pending = vec![(sources, args.clone(), self.graph.indirect_calls.get(&site))];
        while let Some((sources, args, call)) = pending.pop() {
            for (source, when) in sources.0 {
                if source.kind.is_some() {
                    continue;
                }
                let when = when.invoke(&args, site);
                if when.impossible() {
                    continue;
                }
                let action = match source.origin {
                    Origin::Input(Owner::Invocation, input) if let Some(call) = call => {
                        // The wrapper captured its environment earlier. This
                        // invocation supplies the callback and its own arguments.
                        let actual = Evaluator::new(&self.graph, program).argument(call, &input);
                        let mut effects = actual.action(input.projection.is_cleanup());
                        effects.guarded(&when);
                        let forwarded = input
                            .arguments
                            .map(|a| a.invoke(&args, site))
                            .unwrap_or_default();
                        pending.push((effects, forwarded, None));
                        continue;
                    }
                    Origin::Input(owner, input) => {
                        let captured = if declaration(program, owner) == Some(caller) {
                            None
                        } else if let Some(def) = parameters(program, owner).and_then(|map| {
                            map.iter().find_map(|(def, &position)| {
                                (position == input.parameter).then_some(*def)
                            })
                        }) {
                            Some(def)
                        } else {
                            result.push((ActionTarget::Opaque, when));
                            continue;
                        };
                        ActionTarget::Parameter(ActionInput {
                            captured,
                            parameter: input.parameter,
                            projection: input.projection,
                            until: input.until,
                            arguments: input
                                .arguments
                                .map_or_else(|| args.clone(), |inner| inner.invoke(&args, site)),
                        })
                    }
                    Origin::Target(owner) if self.local_body(program, owner) => continue,
                    Origin::Target(owner) => match self.target(program, owner) {
                        ActionTarget::Body(span, phase, _) => {
                            ActionTarget::Body(span, phase, args.clone())
                        }
                        other => other,
                    },
                    Origin::Effect(e, op) => ActionTarget::Effect(e, op),
                    _ => ActionTarget::Opaque,
                };
                result.push((action, when));
            }
        }
        result
    }

    /// The value at an indirect call or continuation operation.
    pub(crate) fn invocation(
        &self,
        program: &TypedProgram,
        caller: Span,
        site: Span,
    ) -> Option<Vec<(ActionTarget, Guard)>> {
        let mut evaluator = Evaluator::new(&self.graph, program);
        let mut actions = Vec::new();
        for index in self.invocations.get(&site)? {
            let usage = self.graph.invoked.get(*index)?;
            let mut available = evaluator
                .selected(usage.value, usage.selection.as_ref())
                .action(usage.action == Action::Unwind);
            if let Some(until) = &usage.until {
                available.until(until);
            }
            actions.extend(self.actions(
                program,
                caller,
                available,
                &CallArguments::at(program, site),
                site,
            ));
        }
        Some(actions)
    }

    /// One published input, projected out of the actual argument. Multiple
    /// possible callees require a matching declaration or an opaque result.
    pub(crate) fn argument(
        &self,
        program: &TypedProgram,
        caller: Span,
        site: Span,
        owner: Option<Span>,
        input: &ActionInput,
        args: &CallArguments,
    ) -> Option<Vec<(ActionTarget, Guard)>> {
        let call = if let Some(calls) = self.graph.calls.get(&site) {
            let mut candidates = calls
                .values()
                .filter(|call| owner.is_none() || declaration(program, call.callee) == owner);
            let call = candidates.next()?;
            if candidates.next().is_some() {
                return None;
            }
            call
        } else {
            self.graph.indirect_calls.get(&site)?
        };
        let template = Input {
            parameter: input.parameter,
            projection: input.projection.clone(),
            until: input.until.clone(),
            required: None,
            arguments: None,
            handled: Vec::new(),
        };
        let value = Evaluator::new(&self.graph, program).argument(call, &template);
        let sources = value.action(input.projection.is_cleanup());
        Some(self.actions(program, caller, sources, args, site))
    }
}
