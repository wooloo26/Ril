//! An invocation activates the behaviors of a callable. Stored callables
//! and continuations carry dependencies without executing them. Solve
//! direct events, input dependencies, and the behavior of returned values
//! together, with the same execution conditions as effect rows.

mod activation;
pub(crate) mod effects;
mod solve;
mod sources;
mod suspension;
mod values;

use crate::{check::Operation, guard::Guard};
pub use sources::{BehaviorCondition, BehaviorInput, ReturnedBehavior, ReturnedEffect};
use sources::{Input, Origin, Source, Sources, Value};
pub use suspension::SuspensionSummary;

use std::collections::{BTreeMap, BTreeSet};

use lang_hir::DefinitionId;
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Expr, ExprId, ForbiddenBehavior, Pattern, PatternId};
use lang_ty::{Ty, TypedProgram};
use serde::{Deserialize, Serialize};

use super::{BFact, BKind, Collector, Owner, RuleOrigin, WalkCtx, WitnessCause};

/// One selected payload. Deeper projections are joined conservatively within
/// it. This keeps recursive traversals finite without a depth cutoff.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Payload {
    Field(String),
    Tuple(usize),
    Variant(String, usize),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Projection {
    Call(Option<Payload>),
    Cleanup(Option<Payload>),
    ResumeResult(Option<Payload>, Option<Payload>),
    CleanupResult(Option<Payload>, Option<Payload>),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Suspension {
    /// Qualified declaration instance. Specialization can add or reorder
    /// other labels, including those from a callback's open row.
    pub effect: String,
    pub operation: String,
}

/// An operation provided to a callback by its enclosing function. An
/// implementation that never uses this effect does not run the handler.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct HandlerUse {
    pub parameter: usize,
    pub operation: Suspension,
}

impl Projection {
    const ALL: [Self; 4] = [
        Self::Call(None),
        Self::Cleanup(None),
        Self::ResumeResult(None, None),
        Self::CleanupResult(None, None),
    ];
}

type Location = (FileId, ExprId);

fn parameters(program: &TypedProgram, owner: Owner) -> Option<&lang_ty::execution::Parameters> {
    let span = match owner {
        Owner::Fn(id) => program.hir.definition(id).name.span,
        Owner::Closure(span) => span,
        _ => return None,
    };
    program.proofs.execution.parameters.get(&span)
}

#[derive(Debug)]
enum Binding {
    Parameter(Owner, usize),
    Continuation(Owner, Owner),
    From(Vec<(Location, Option<Payload>)>),
}

#[derive(Debug)]
struct Call {
    site: Span,
    callee: Owner,
    args: Vec<Option<ExprId>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Action {
    /// The call site supplies the actual arguments of this callable.
    Call,
    /// An intrinsic provides its own arguments when invoking a callback.
    Indirect,
    Recover,
    Unwind,
}

#[derive(Clone, Debug)]
struct Invocation {
    owner: Owner,
    action: Action,
    arena: bool,
    handlers: Vec<(Operation, Option<Owner>)>,
    selection: Option<Payload>,
    value: Location,
    span: Span,
    until: Option<Suspension>,
}

#[derive(Default)]
pub(super) struct Graph {
    bindings: BTreeMap<DefinitionId, Binding>,
    calls: BTreeMap<Span, BTreeMap<Owner, Call>>,
    indirect_calls: BTreeMap<Span, Call>,
    receivers: BTreeMap<Span, Location>,
    result_targets: BTreeMap<Owner, DefinitionId>,
    invoked: Vec<Invocation>,
    bodies: BTreeMap<Owner, Vec<Location>>,
    handlers: BTreeMap<Span, Vec<Owner>>,
    handled_conditions: BTreeMap<Span, BTreeMap<Operation, Guard>>,
    scopes: BTreeMap<Owner, Location>,
    exits: BTreeMap<Owner, Value>,
    recursive: Vec<(Owner, Span)>,
    loops: Vec<Vec<PatternId>>,
    loop_values: BTreeMap<DefinitionId, Value>,
    returns: BTreeMap<Owner, Value>,
    behaviors: BTreeMap<Owner, Sources>,
    /// Owners of cleanups active across a suspension.
    cleanups: BTreeMap<Owner, BTreeSet<Owner>>,
    suspended: BTreeMap<Owner, BTreeSet<Owner>>,
    dormant: BTreeMap<Span, Vec<Span>>,
    prefixes: BTreeMap<(Owner, crate::check::Operation), Owner>,
    producers: BTreeMap<Span, Owner>,
}

impl Graph {
    pub(super) fn parameters(&mut self, owner: Owner, formals: &BTreeMap<DefinitionId, usize>) {
        for (&def, &slot) in formals {
            self.bindings
                .entry(def)
                .or_insert(Binding::Parameter(owner, slot));
        }
    }

    pub(super) fn continuation(&mut self, id: DefinitionId, owner: Owner, handler: Owner) {
        self.bindings
            .insert(id, Binding::Continuation(owner, handler));
    }

    pub(super) fn block(&mut self, span: Span, id: ExprId) {
        for &handler in self.handlers.get(&span).into_iter().flatten() {
            self.scopes.insert(handler, (span.file, id));
        }
    }

    pub(super) fn handler(&mut self, scope: Span, owner: Owner) {
        self.handlers.entry(scope).or_default().push(owner);
    }

    pub(super) fn recursive_call(&mut self, owner: Owner, span: Span) {
        self.recursive.push((owner, span));
    }

    pub(super) fn enter_loop(&mut self, inits: &[lang_syntax::syntax::LoopInit]) {
        self.loops.push(inits.iter().map(|i| i.pattern).collect());
    }

    pub(super) fn exit_loop(&mut self) {
        self.loops.pop();
    }

    pub(super) fn recur(
        &mut self,
        program: &TypedProgram,
        file: FileId,
        args: &[lang_syntax::syntax::RecurArg],
    ) {
        let Some(inits) = self.loops.last().cloned() else {
            return;
        };
        let ast = &program.hir.file(file).ast;
        for (idx, arg) in args.iter().enumerate() {
            let pat = if let Some(name) = &arg.name {
                inits.iter().find(|&&pat| {
                    matches!(&ast.pattern(pat).value,
                    Pattern::Binding(_, n) if n.value == name.value)
                })
            } else {
                inits.get(idx)
            };
            let Some(&pattern) = pat else { continue };
            let mut live = false;
            for def in program.hir.bindings_within(ast.pattern(pattern).span) {
                if program
                    .bindings
                    .get(&def)
                    .is_some_and(|ty| carries(program, ty))
                {
                    self.loop_values.entry(def).or_default();
                    live = true;
                }
            }
            if live {
                self.bind(program, file, pattern, arg.value);
            }
        }
    }

    pub(super) fn bind(
        &mut self,
        program: &TypedProgram,
        file: FileId,
        pattern: PatternId,
        expr: ExprId,
    ) {
        let ast = &program.hir.file(file).ast;
        if let Pattern::Tuple(parts) = &ast.pattern(pattern).value
            && let Expr::Tuple(values) = &ast.expr(expr).value
            && parts.len() == values.len()
        {
            for (&part, &value) in parts.iter().zip(values) {
                self.bind(program, file, part, value);
            }
            return;
        }
        let mut add = |pat, payload: Option<Payload>| {
            for id in program.hir.bindings_within(ast.pattern(pat).span) {
                if program.var_bindings.contains(&id) {
                    continue;
                }
                let value = self
                    .bindings
                    .entry(id)
                    .or_insert_with(|| Binding::From(Vec::new()));
                if let Binding::From(sources) = value {
                    sources.push(((file, expr), payload.clone()));
                }
            }
        };
        match &ast.pattern(pattern).value {
            Pattern::Constructor(path, Some(args)) if let Some(tag) = path.segments.last() => {
                let name = program
                    .hir
                    .resolve(path.span)
                    .and_then(lang_hir::Resolution::definition)
                    .map_or(&tag.name.value, |def| {
                        &program.hir.definition(def).name.value
                    });
                for (i, arg) in args.iter().enumerate() {
                    add(*arg, Some(Payload::Variant(name.clone(), i)));
                }
            }
            Pattern::Tuple(items) => {
                for (i, item) in items.iter().enumerate() {
                    add(*item, Some(Payload::Tuple(i)));
                }
            }
            _ => add(pattern, None),
        }
    }

    pub(super) fn result(&mut self, owner: Owner, file: FileId, expr: ExprId) {
        self.bodies.entry(owner).or_default().push((file, expr));
    }

    pub(super) fn call(&mut self, span: Span, callee: Owner, args: Vec<Option<ExprId>>) {
        self.calls.entry(span).or_default().insert(
            callee,
            Call {
                site: span,
                callee,
                args,
            },
        );
    }

    pub(super) fn tracks_value(&self, id: DefinitionId) -> bool {
        matches!(self.bindings.get(&id), Some(Binding::From(_)))
    }

    pub(super) fn handler_value(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        operation: DefinitionId,
        expr: ExprId,
        field: Option<String>,
    ) -> Owner {
        let owner = Owner::Handler(span, operation);
        self.invoked.push(Invocation {
            owner,
            span,
            action: Action::Indirect,
            arena: ctx.arena_depth > 0,
            handlers: Vec::new(),
            selection: field.map(Payload::Field),
            value: (ctx.file, expr),
            until: None,
        });
        owner
    }

    pub(super) fn invoke(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        expr: ExprId,
        args: Vec<Option<ExprId>>,
    ) {
        self.receivers.insert(span, (ctx.file, expr));
        self.indirect_calls.insert(
            span,
            Call {
                site: span,
                callee: Owner::Invocation,
                args,
            },
        );
        self.invocation(ctx, span, expr, Action::Call);
    }

    pub(super) fn invocation(&mut self, ctx: &WalkCtx, span: Span, expr: ExprId, action: Action) {
        self.invoke_slot(ctx, span, expr, action, None);
    }

    pub(super) fn invoke_slot(
        &mut self,
        ctx: &WalkCtx,
        span: Span,
        expr: ExprId,
        action: Action,
        selection: Option<Payload>,
    ) {
        for owner in std::iter::once(ctx.owner).chain(ctx.active_post_defers.iter().copied()) {
            self.invoked.push(Invocation {
                owner,
                value: (ctx.file, expr),
                span,
                action,
                arena: ctx.arena_depth > 0,
                handlers: ctx
                    .handlers
                    .iter()
                    .map(|(op, _, owner)| (op.clone(), *owner))
                    .collect(),
                selection: selection.clone(),
                until: None,
            });
        }
    }

    pub(super) fn upper_facts(&self) -> BTreeSet<BFact> {
        self.behaviors
            .iter()
            .flat_map(|(&owner, sources)| {
                sources
                    .0
                    .keys()
                    .filter(|src| !src.cleanup_only)
                    .filter_map(move |src| {
                        Some(BFact {
                            owner,
                            kind: src.kind?,
                        })
                    })
            })
            .collect()
    }

    pub(super) fn proves_value(
        &self,
        program: &TypedProgram,
        value: Location,
        behavior: ForbiddenBehavior,
    ) -> bool {
        !values::Evaluator::new(self, program)
            .value(value)
            .action(false)
            .0
            .keys()
            .any(|s| !s.cleanup_only && s.kind.is_some_and(|k| k.violates(behavior)))
    }

    pub(super) fn lacks_exclusion(&self, owner: Owner, behavior: ForbiddenBehavior) -> bool {
        self.behaviors.get(&owner).is_some_and(|s| {
            s.0.keys().any(|src| {
                !src.cleanup_only
                    && matches!(src.origin, Origin::Input(..))
                    && src.kind.is_some_and(|k| k.violates(behavior))
            })
        })
    }

    pub(super) fn summary(
        &self,
        program: &TypedProgram,
        owner: Owner,
    ) -> (Vec<BehaviorCondition>, Vec<BehaviorInput>) {
        self.behaviors
            .get(&owner)
            .map(|s| s.export(program, owner))
            .unwrap_or_default()
    }

    pub(super) fn returned(
        &self,
        program: &TypedProgram,
        analysis: &crate::Analysis,
        owner: Owner,
    ) -> Option<Vec<ReturnedBehavior>> {
        let span = effects::declaration(program, owner)?;
        Some(
            self.returns
                .get(&owner)?
                .0
                .iter()
                .filter(|(_, sources)| !sources.0.is_empty())
                .map(|(projection, sources)| {
                    let (behaviors, inputs) = sources.export(program, owner);
                    ReturnedBehavior {
                        projection: projection.clone(),
                        callee:self.result_targets.get(&owner).filter(|&&id|
                            *projection==Projection::Call(None) && program.hir.definition(id).visibility==lang_syntax::syntax::Visibility::Public
                        ).map(|&id|program.hir.export_name(id)),
                        effects: analysis
                            .returned_effects
                            .get(&(span, projection.clone()))
                            .cloned()
                            .unwrap_or_else(|| {
                                sources
                                    .0
                                    .iter()
                                    .filter(|(s, _)| {
                                        s.kind.is_none()
                                            && !matches!(s.origin, Origin::Input(o, _) if o == owner || o == Owner::Invocation)
                                    })
                                    .map(|(_, guard)| ReturnedEffect {
                                        input: None,
                                        on_invoke: false,
                                        effect: None,
                                        operation: None,
                                        when: guard.export(parameters(program, owner)),
                                    })
                                    .collect()
                            }),
                        behaviors,
                        inputs,
                    }
                })
                .collect(),
        )
    }
}

fn carries(program: &TypedProgram, ty: &Ty) -> bool {
    program.extract_ctl_callable(ty).is_some() || crate::check::carries_callable(program, ty)
}

impl Collector<'_> {
    pub(super) fn propagate_behaviors(&mut self) {
        let mut graph = std::mem::take(&mut self.latent);
        graph
            .handled_conditions
            .clone_from(&self.analysis.handled_conditions);
        graph.solve(self);
        self.latent = graph;
    }
}
