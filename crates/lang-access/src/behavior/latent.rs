//! Panic through stored callables. A callable can be *returned* without being
//! invoked. Keep those dependencies separate until the consuming call supplies
//! actual arguments. The ordinary Horn graph still owns direct panic facts and
//! their witnesses.

mod suspension;
mod values;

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
    ResumeResult(Option<Payload>, Option<Payload>),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Suspension {
    /// Position in the callback's declared effects. A package-local type or
    /// definition ID would not survive importing an interface.
    pub effect: usize,
    pub operation: String,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct PanicInput {
    pub parameter: usize,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub in_defer: bool,
    pub projection: Projection,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub until: Option<Suspension>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReturnedPanic {
    pub projection: Projection,
    pub may_panic: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub defer_panic: bool,
    pub inputs: Vec<PanicInput>,
}

type Location = (FileId, ExprId);
type Slot = (Owner, PanicInput);

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Sources {
    unknown: bool,
    owners: BTreeSet<Owner>,
    inputs: BTreeSet<Slot>,
    defer_unknown: bool,
    defer_owners: BTreeSet<Owner>,
}

impl Sources {
    fn unknown() -> Self {
        Self {
            unknown: true,
            ..Self::default()
        }
    }

    fn merge(&mut self, other: &Self) {
        self.unknown |= other.unknown;
        self.owners.extend(&other.owners);
        self.inputs.extend(other.inputs.iter().cloned());
        self.defer_unknown |= other.defer_unknown;
        self.defer_owners.extend(&other.defer_owners);
    }

    fn in_defer(mut self) -> Self {
        self.defer_unknown |= self.unknown;
        self.defer_owners.extend(&self.owners);
        self.inputs = self
            .inputs
            .into_iter()
            .map(|(owner, mut input)| {
                input.in_defer = true;
                (owner, input)
            })
            .collect();
        self
    }

    fn until(&mut self, stop: &Suspension) {
        self.inputs = std::mem::take(&mut self.inputs)
            .into_iter()
            .map(|(owner, mut input)| {
                input.until = Some(stop.clone());
                (owner, input)
            })
            .collect();
    }

    fn exported(&self, owner: Owner) -> Vec<PanicInput> {
        self.inputs
            .iter()
            .filter(|(o, _)| *o == owner)
            .filter(|(_, slot)| {
                // A full invocation already covers the prefix.
                slot.until.is_none()
                    || !self.inputs.contains(&(
                        owner,
                        PanicInput {
                            until: None,
                            ..slot.clone()
                        },
                    ))
            })
            .map(|(_, slot)| slot.clone())
            .collect()
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Value(BTreeMap<Projection, Sources>);

impl Value {
    fn single(sources: Sources) -> Self {
        Self(BTreeMap::from([(Projection::Call(None), sources)]))
    }

    fn unknown() -> Self {
        Self(BTreeMap::from([
            (Projection::Call(None), Sources::unknown()),
            (Projection::ResumeResult(None, None), Sources::unknown()),
        ]))
    }

    fn merge(&mut self, other: &Self) {
        for (key, sources) in &other.0 {
            self.0.entry(key.clone()).or_default().merge(sources);
        }
    }

    fn field(&mut self, key: Payload, value: Self) {
        for (projection, sources) in value.0 {
            let dest = match projection {
                Projection::Call(_) => Projection::Call(Some(key.clone())),
                Projection::ResumeResult(_, result) => {
                    Projection::ResumeResult(Some(key.clone()), result)
                }
            };
            self.0.entry(dest).or_default().merge(&sources);
        }
    }

    fn flattened(self) -> Self {
        let mut out = Self::default();
        for (key, sources) in self.0 {
            let dest = match key {
                Projection::Call(_) => Projection::Call(None),
                Projection::ResumeResult(_, result) => Projection::ResumeResult(None, result),
            };
            out.0.entry(dest).or_default().merge(&sources);
        }
        out
    }

    fn all(&self) -> Sources {
        let mut result = Sources::default();
        for (projection, sources) in &self.0 {
            if matches!(projection, Projection::Call(_)) {
                result.merge(sources);
            }
        }
        result
    }

    fn project(&self, key: &Payload) -> Self {
        let mut result = Self::default();
        for (projection, sources) in &self.0 {
            let (base, dest) = match projection {
                Projection::Call(item) => (item, Projection::Call(None)),
                Projection::ResumeResult(item, result) => {
                    (item, Projection::ResumeResult(None, result.clone()))
                }
            };
            if let Some(item) = base {
                if item == key {
                    result.0.entry(dest).or_default().merge(sources);
                }
            } else {
                let mut selected = sources.clone();
                selected.inputs = selected
                    .inputs
                    .into_iter()
                    .map(|(owner, mut input)| {
                        match &mut input.projection {
                            Projection::Call(slot) => {
                                slot.get_or_insert_with(|| key.clone());
                            }
                            Projection::ResumeResult(slot, result) => {
                                let target = if matches!(projection, Projection::Call(_)) {
                                    result
                                } else {
                                    slot
                                };
                                target.get_or_insert_with(|| key.clone());
                            }
                        }
                        (owner, input)
                    })
                    .collect();
                result.0.entry(dest).or_default().merge(&selected);
            }
        }
        result
    }

    /// The continuation can return a new callable. Its behavior belongs to
    /// the returned value, separate from executing the suspended computation.
    fn resumed(&self) -> Self {
        let mut out = Self::default();
        for (key, sources) in &self.0 {
            if let Projection::ResumeResult(_, item) = key {
                out.0
                    .entry(Projection::Call(item.clone()))
                    .or_default()
                    .merge(sources);
                out.0
                    .entry(Projection::ResumeResult(None, item.clone()))
                    .or_default()
                    .merge(sources);
            }
        }
        out
    }

    fn grow(&mut self, other: &Self) -> bool {
        if self == other {
            return false;
        }
        let old = self.clone();
        self.merge(other);
        *self != old
    }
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

#[derive(Clone, Debug)]
struct Invocation {
    owner: Owner,
    value: Location,
    span: Span,
    until: Option<Suspension>,
}

#[derive(Default)]
pub(super) struct Graph {
    bindings: BTreeMap<DefinitionId, Binding>,
    calls: BTreeMap<Span, Call>,
    invoked: Vec<Invocation>,
    bodies: BTreeMap<Owner, Vec<Location>>,
    handlers: BTreeMap<Span, Vec<Owner>>,
    scopes: BTreeMap<Owner, Location>,
    exits: BTreeMap<Owner, Value>,
    recursive: Vec<(Owner, Span)>,
    loops: Vec<Vec<PatternId>>,
    loop_values: BTreeMap<DefinitionId, Value>,
    closure_inputs: BTreeMap<Owner, BTreeSet<DefinitionId>>,
    returns: BTreeMap<Owner, Value>,
    demands: BTreeMap<Owner, Sources>,
    suspended: BTreeMap<Owner, BTreeSet<Owner>>,
    prefixes: BTreeMap<(Owner, crate::check::Operation), Owner>,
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

    pub(super) fn closure_input(&mut self, owner: Owner, input: DefinitionId) {
        if matches!(owner, Owner::Closure(_)) {
            self.closure_inputs.entry(owner).or_default().insert(input);
        }
    }

    pub(super) fn lacks_exclusion(
        &self,
        program: &TypedProgram,
        owner: Owner,
        behavior: ForbiddenBehavior,
    ) -> bool {
        if behavior == ForbiddenBehavior::Panic {
            return self.has_inputs(owner);
        }
        behavior != ForbiddenBehavior::Ctl && self.closure_inputs.get(&owner).is_some_and(|inputs| {
            inputs.iter().any(|input| {
                !matches!(program.bindings.get(input).map(Ty::base_ty), Some(Ty::Callable(c)) if c.forbids_behavior(behavior))
            })
        })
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
        self.calls.insert(
            span,
            Call {
                site: span,
                callee,
                args,
            },
        );
    }

    pub(super) fn invoke(&mut self, ctx: &WalkCtx, span: Span, expr: ExprId) {
        for owner in std::iter::once(ctx.owner).chain(ctx.active_post_defers.iter().copied()) {
            self.invoked.push(Invocation {
                owner,
                value: (ctx.file, expr),
                span,
                until: None,
            });
        }
    }

    pub(super) fn proves_value(
        &self,
        program: &TypedProgram,
        value: Location,
        facts: &BTreeSet<BFact>,
    ) -> bool {
        let sources = values::Evaluator::new(self, program).value(value).all();
        !sources.unknown
            && sources.inputs.is_empty()
            && !sources.owners.iter().any(|owner| {
                facts.contains(&BFact {
                    owner: *owner,
                    kind: BKind::Panic,
                })
            })
    }

    pub(super) fn inputs(&self, owner: Owner) -> Vec<PanicInput> {
        self.demands
            .get(&owner)
            .map(|s| s.exported(owner))
            .unwrap_or_default()
    }

    pub(super) fn depends_on_capture(&self, owner: Owner) -> bool {
        self.demands
            .get(&owner)
            .is_some_and(|s| s.inputs.iter().any(|(caller, _)| *caller != owner))
    }

    fn has_inputs(&self, owner: Owner) -> bool {
        self.demands
            .get(&owner)
            .is_some_and(|s| !s.inputs.is_empty())
    }

    pub(super) fn returned(
        &self,
        owner: Owner,
        facts: &BTreeSet<BFact>,
    ) -> Option<Vec<ReturnedPanic>> {
        Some(
            self.returns
                .get(&owner)?
                .0
                .iter()
                .map(|(payload, sources)| {
                    let may_panic = sources.unknown
                        || sources.owners.iter().any(|&source| {
                            facts.contains(&BFact {
                                owner: source,
                                kind: BKind::Panic,
                            })
                        })
                        || sources.inputs.iter().any(|(o, _)| *o != owner);
                    ReturnedPanic {
                        projection: payload.clone(),
                        may_panic,
                        defer_panic: sources.defer_unknown
                            || sources.defer_owners.iter().any(|&source| {
                                facts.contains(&BFact {
                                    owner: source,
                                    kind: BKind::Panic,
                                })
                            }),
                        inputs: sources.exported(owner),
                    }
                })
                .collect(),
        )
    }
}

fn carries(program: &TypedProgram, ty: &Ty) -> bool {
    program.extract_ctl_callable(ty).is_some() || crate::check::carries_callable(program, ty)
}

impl Graph {
    fn initialize(&mut self, collector: &Collector<'_>) {
        for (&def, summary) in &collector.imports.behaviors {
            let owner = Owner::Fn(def);
            let inputs = &mut self.demands.entry(owner).or_default().inputs;
            inputs.extend(summary.panic_inputs.iter().cloned().map(|p| (owner, p)));
            if let Some(outputs) = &summary.returned_panic {
                self.returns.insert(
                    owner,
                    Value(
                        outputs
                            .iter()
                            .map(|out| {
                                let inputs =
                                    out.inputs.iter().cloned().map(|p| (owner, p)).collect();
                                (
                                    out.projection.clone(),
                                    Sources {
                                        unknown: out.may_panic,
                                        defer_unknown: out.defer_panic,
                                        inputs,
                                        ..Sources::default()
                                    },
                                )
                            })
                            .collect(),
                    ),
                );
            }
        }
        self.bodies.retain(|&owner, _| {
            let call = match owner {
                Owner::Fn(id) => collector.program.callables.get(&id),
                Owner::Closure(span) => match collector.program.types.get(&span) {
                    Some(Ty::Callable(c)) => Some(c),
                    _ => None,
                },
                _ => None,
            };
            call.is_some_and(|c| carries(collector.program, &c.result))
        });
        for owner in self.bodies.keys() {
            self.returns.entry(*owner).or_default();
        }
    }

    fn solve(&mut self, collector: &mut Collector<'_>) {
        self.split_suspensions(collector);
        self.initialize(collector);
        let mut edges: Vec<_> = self
            .recursive
            .iter()
            .map(|&(owner, span)| (owner, owner, Some(span)))
            .collect();
        for (rule, origin) in collector.rules.iter().zip(&collector.origins) {
            if let [
                BFact {
                    owner: from,
                    kind: BKind::Panic,
                },
            ] = rule.premises.as_slice()
                && rule.conclusion.kind == BKind::Panic
            {
                edges.push((*from, rule.conclusion.owner, origin.at));
            }
        }
        // Both lattices are finite. A return contains a set of origins per
        // payload, and an invocation consumes a set of formal inputs. A cycle
        // can only add an origin or a formal already present in the program.
        let contributions = loop {
            let mut evaluator = values::Evaluator::new(self, collector.program);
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
            let mut contributions = Vec::new();
            for usage in &self.invoked {
                let mut sources = evaluator.value(usage.value).all();
                if let Some(until) = &usage.until {
                    sources.until(until);
                }
                contributions.push((usage.owner, Some(usage.span), sources));
            }
            for &(source, target, span) in &edges {
                let Some(deps) = self.demands.get(&source) else {
                    continue;
                };
                if deps.inputs.is_empty() {
                    continue;
                }
                let sources = if let Some(site) = span
                    && let Some(call) = self.calls.get(&site)
                    && call.callee == source
                {
                    evaluator.substitute(deps, site.file, call)
                } else {
                    deps.clone()
                };
                contributions.push((target, span, sources));
            }
            let mut changed = false;
            for (def, value) in loops {
                changed |= self.loop_values.entry(def).or_default().grow(&value);
            }
            for (owner, output) in outputs {
                changed |= self.returns.entry(owner).or_default().grow(&output);
            }
            for (owner, output) in exits {
                changed |= self.exits.entry(owner).or_default().grow(&output);
            }
            for (owner, _, sources) in &contributions {
                if sources.inputs.is_empty() {
                    continue;
                }
                let inputs = &mut self.demands.entry(*owner).or_default().inputs;
                let before = inputs.len();
                inputs.extend(sources.inputs.iter().cloned().map(|(origin, mut slot)| {
                    slot.in_defer |= matches!(owner, Owner::Defer(_));
                    (origin, slot)
                }));
                changed |= before != inputs.len();
            }
            if !changed {
                break contributions;
            }
        };
        let mut cleanup_sites = BTreeSet::new();
        for (owner, span, sources) in contributions {
            let origin = RuleOrigin {
                at: span,
                call: None,
                cause: Some(WitnessCause::IndirectCall),
                detail: Some("invocation through a stored callable or continuation".to_owned()),
                follow_premise: None,
            };
            // An argument actually invoked during cleanup must satisfy the
            // implicit panic exclusion even when the caller has no @no clause.
            if let Some(site) = span
                && !matches!(owner, Owner::Defer(_))
                && (sources.defer_unknown || !sources.defer_owners.is_empty())
            {
                let cleanup = Owner::Defer(site);
                if cleanup_sites.insert(site) {
                    let parent = if let Owner::Fn(id) = owner {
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
                if sources.defer_unknown {
                    collector.seed(cleanup, BKind::Panic, origin.clone());
                }
                for source in sources.defer_owners {
                    collector.link(
                        source,
                        cleanup,
                        BKind::Panic,
                        RuleOrigin {
                            follow_premise: Some(0),
                            ..origin.clone()
                        },
                    );
                }
            }
            if sources.unknown {
                collector.seed(owner, BKind::Panic, origin.clone());
            }
            for source in sources.owners {
                collector.link(
                    source,
                    owner,
                    BKind::Panic,
                    RuleOrigin {
                        follow_premise: Some(0),
                        ..origin.clone()
                    },
                );
            }
        }
    }
}

impl Collector<'_> {
    pub(super) fn propagate_callback_panics(&mut self) {
        let mut graph = std::mem::take(&mut self.latent);
        graph.solve(self);
        self.latent = graph;
    }
}
