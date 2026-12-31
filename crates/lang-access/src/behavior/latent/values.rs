use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Expr, ExprId, GuardArm, Member, StmtKind};
use lang_ty::{Ty, TypedProgram};

use super::{
    Binding, Graph, Guard, Input, Location, Origin, Owner, Payload, Projection, Sources, Value,
};

/// Resolution of a projected argument is independent of the requested
/// behavior and of the proof arguments supplied at its later invocation.
#[derive(Eq, PartialEq, Ord, PartialOrd)]
struct ArgumentKey {
    site: Span,
    callee: Owner,
    parameter: usize,
    projection: Projection,
    handled: Vec<super::Suspension>,
    until: Option<super::Suspension>,
}

/// Reads a single iteration of the interprocedural solution. A local binding
/// can be revisited through a loop back edge. Its other initializers still
/// contribute, so only that cyclic edge is skipped.
pub(super) struct Evaluator<'a> {
    pub(super) graph: &'a Graph,
    pub(super) program: &'a TypedProgram,
    pub(super) active: BTreeSet<DefinitionId>,
    incomplete: bool,
    arguments: BTreeMap<ArgumentKey, Rc<Value>>,
}

impl<'a> Evaluator<'a> {
    pub(super) fn new(graph: &'a Graph, program: &'a TypedProgram) -> Self {
        Self {
            graph,
            program,
            active: BTreeSet::new(),
            incomplete: false,
            arguments: BTreeMap::new(),
        }
    }

    pub(super) fn enter_binding(&mut self, id: DefinitionId) -> bool {
        let fresh = self.active.insert(id);
        self.incomplete |= !fresh;
        fresh
    }

    /// The graph is immutable for one evaluator's lifetime. Reuse complete
    /// results across kinds and nested calls, but never publish a partial
    /// value obtained by cutting a cycle in an ancestor's traversal.
    pub(super) fn argument(&mut self, call: &super::Call, input: &Input) -> Rc<Value> {
        let key = ArgumentKey {
            site: call.site,
            callee: call.callee,
            parameter: input.parameter,
            projection: input.projection.clone(),
            handled: input.handled.clone(),
            until: input.until.clone(),
        };
        if let Some(value) = self.arguments.get(&key) {
            return Rc::clone(value);
        }
        let outer = std::mem::take(&mut self.incomplete);
        let value = Rc::new(self.resolve_argument(call, input));
        if !self.incomplete {
            self.arguments.insert(key, Rc::clone(&value));
        }
        self.incomplete |= outer;
        value
    }

    fn resolve(&self, span: Span) -> Option<DefinitionId> {
        self.program
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    pub(super) fn callable(&self, owner: Owner) -> Value {
        let mut value = self.captured(owner);
        value
            .0
            .entry(Projection::Call(None))
            .or_default()
            .insert(super::Source::target(owner), Guard::default());
        let producer = match owner {
            Owner::Before(site) => self.graph.producers.get(&site).copied().unwrap_or(owner),
            _ => owner,
        };
        let formals = super::parameters(self.program, producer);
        for sources in value.0.values_mut() {
            for (mut source, when) in std::mem::take(&mut sources.0) {
                if let Origin::Input(origin, input) = &mut source.origin {
                    if *origin == producer {
                        *origin = Owner::Invocation;
                    }
                    if let Some(args) = &mut input.arguments {
                        *args = args.as_value(formals);
                    }
                }
                sources.insert(source, when.as_value(formals));
            }
        }
        value
    }

    fn captured(&self, owner: Owner) -> Value {
        Value::single(
            self.graph
                .behaviors
                .get(&owner)
                .cloned()
                .unwrap_or_default(),
        )
    }

    fn continuation(&self, owner: Owner, handler: Owner) -> Value {
        let mut k = self.captured(owner);
        // The resumed body may contain operations even if none of the
        // implicit behaviors are possible. Cancellation selects a separate
        // projection below and cannot charge this marker on its own.
        k.0.entry(Projection::Call(None))
            .or_default()
            .insert(super::Source::opaque(), Guard::default());
        for &rest in self.graph.suspended.get(&handler).into_iter().flatten() {
            k.merge(&self.captured(rest));
        }
        if let Some(cleanups) = self.graph.cleanups.get(&handler) {
            let sources = k.0.entry(Projection::Cleanup(None)).or_default();
            for cleanup in cleanups {
                if let Some(behavior) = self.graph.behaviors.get(cleanup) {
                    sources.merge(behavior);
                }
            }
        } else {
            k.bound_cleanup();
        }
        if let Some(exit) = self.graph.exits.get(&handler) {
            for (component, effects) in &exit.0 {
                if !component.is_result() {
                    k.0.entry(component.successor()).or_default().merge(effects);
                }
            }
        }
        k
    }

    fn binding(&mut self, def: DefinitionId, selection: Option<&Payload>) -> Value {
        let mut value = self.binding_value(def, selection);
        // The arrow written inside an effect declaration excludes the
        // enclosing effect itself. Its value type at each occurrence carries
        // that label with its actual type arguments.
        if self.program.hir.operation_effect(def).is_none()
            && let Some(ty) = self.program.bindings.get(&def)
        {
            let selected = selection.and_then(|key| key.select_type(self.program, ty));
            if let Some(ty) = selected
                .as_ref()
                .or_else(|| selection.is_none().then_some(ty))
            {
                value.restrict(self.program, ty, &[]);
            }
        }
        value
    }

    fn binding_value(&mut self, def: DefinitionId, selection: Option<&Payload>) -> Value {
        if let Some(val) = self.graph.loop_values.get(&def) {
            return match selection {
                Some(key) => val.project(key),
                None => val.clone(),
            };
        }
        let Some(binding) = self.graph.bindings.get(&def) else {
            // A first-class control operation has no function body to
            // visit. Handling is decided at invocation, using its instance.
            if self.program.hir.is_ctl_operation(def) {
                let mut sources = Sources::default();
                sources.insert(super::Source::opaque(), Guard::default());
                sources.insert(
                    super::Source {
                        kind: Some(super::BKind::Ctl),
                        origin: Origin::Unknown,
                        in_defer: false,
                        cleanup_only: false,
                        via_handlers: BTreeSet::new(),
                    },
                    Guard::default(),
                );
                return Value::single(sources);
            }
            return match self.program.hir.definition(def).kind {
                DefinitionKind::Function | DefinitionKind::Primitive(_) => {
                    self.callable(Owner::Fn(def))
                }
                DefinitionKind::Variant(_) => Value::default(),
                _ => Value::unknown(),
            };
        };
        match binding {
            Binding::Continuation(owner, handler) => self.continuation(*owner, *handler),
            Binding::Parameter(owner, parameter) => {
                let mut value = Value::default();
                let ordinary = matches!(
                    self.program.bindings.get(&def).map(Ty::base_ty),
                    Some(Ty::Callable(_))
                );
                for key in Projection::ALL {
                    if ordinary && key.is_result() {
                        continue;
                    }
                    let input = Input {
                        parameter: *parameter,
                        projection: key.with_base(selection.cloned()),
                        required: None,
                        arguments: None,
                        handled: Vec::new(),
                        until: None,
                    };
                    let sources = Sources::possible(Origin::Input(*owner, input), key.is_cleanup());
                    value.0.insert(key, sources);
                }
                value
            }
            Binding::From(inits) => {
                if !self.enter_binding(def) {
                    return Value::default();
                }
                let mut value = Value::default();
                for &(loc, ref key) in inits {
                    let base = self.selected(loc, key.as_ref().or(selection));
                    value.merge(&base);
                }
                self.active.remove(&def);
                value
            }
        }
    }

    pub(super) fn initializers(&mut self, def: DefinitionId) -> Value {
        let Some(Binding::From(inits)) = self.graph.bindings.get(&def) else {
            return Value::unknown();
        };
        let mut out = Value::default();
        for (loc, key) in inits {
            out.merge(&self.selected(*loc, key.as_ref()));
        }
        out
    }

    pub(super) fn selected(&mut self, loc: Location, selection: Option<&Payload>) -> Value {
        let (file, expr) = loc;
        let node = self.program.hir.file(file).ast.expr(expr);
        if let Expr::Path(path) = &node.value
            && let Some(id) = self.resolve(path.span)
            && selection.is_some()
        {
            return self
                .binding(id, selection)
                .guarded(&Guard::at(self.program, node.span));
        }
        let value = self.value(loc);
        match selection {
            Some(key) => value.project(key),
            None => value,
        }
    }

    fn aggregate(&mut self, file: FileId, items: impl Iterator<Item = ExprId>) -> Value {
        let mut out = Value::default();
        for item in items {
            out.merge(&self.value((file, item)));
        }
        out
    }

    pub(super) fn value(&mut self, loc: Location) -> Value {
        let (file, id) = loc;
        let ast = &self.program.hir.file(file).ast;
        let node = ast.expr(id);
        let guard = Guard::at(self.program, node.span);
        let ty = self.program.types.get(&node.span);
        if guard.impossible()
            || ty.is_some_and(|ty| {
                !matches!(ty, Ty::Unknown | Ty::Infer(_)) && !super::carries(self.program, ty)
            })
        {
            return Value::default();
        }
        let mut value = self.raw(loc).guarded(&guard);
        if let Some(ty) = ty {
            value.restrict(self.program, ty, &[]);
        }
        value
    }

    fn raw(&mut self, (file, id): Location) -> Value {
        let ast = &self.program.hir.file(file).ast;
        let node = ast.expr(id);
        if let Some(calls) = self.graph.calls.get(&node.span) {
            let mut value = Value::default();
            for call in calls.values() {
                if let Some(result) = self.graph.returns.get(&call.callee) {
                    value.merge(&self.returned(result, call));
                } else {
                    value.merge(&Value::unknown());
                }
            }
            return value;
        }
        match &node.value {
            Expr::Path(path) => self
                .resolve(path.span)
                .map_or_else(Value::unknown, |def| self.binding(def, None)),
            Expr::DynamicMember { args: None, .. } => {
                if let Some(&target) = self
                    .program
                    .staging
                    .concrete_dynamic_targets
                    .get(&node.span)
                {
                    self.binding(target, None)
                } else {
                    let candidates = self.program.pending_function_targets(node.span);
                    if candidates.is_empty() {
                        return Value::unknown();
                    }
                    let mut result = Value::default();
                    for target in candidates {
                        result.merge(&self.binding(target, None));
                    }
                    result
                }
            }
            Expr::Closure { .. } | Expr::Accessor(_) => self.callable(Owner::Closure(node.span)),
            Expr::Block { statements, .. } => {
                let mut result = statements
                    .last()
                    .and_then(|&last| match ast.stmt(last).value.kind {
                        StmtKind::Expr(expr) => Some(self.value((file, expr))),
                        _ => None,
                    })
                    .unwrap_or_default();
                for owner in self.graph.handlers.get(&node.span).into_iter().flatten() {
                    if let Some(handled) = self.graph.returns.get(owner) {
                        result.merge(handled);
                    } else {
                        result.merge(&Value::unknown());
                    }
                }
                result
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Meta(value)
            | Expr::Raw { base: value, .. } => self.value((file, *value)),
            Expr::Member { base, member, .. } => {
                let key = match member {
                    Member::Name(name) => Some(Payload::Field(name.value.clone())),
                    Member::Index(index) => index.value.parse().ok().map(Payload::Tuple),
                    Member::Computed(_) => None,
                };
                self.selected((file, *base), key.as_ref())
            }
            Expr::Index { base, .. } => self.value((file, *base)).flattened(),
            Expr::Wrap { args, .. } if let [arg] = args.as_slice() => self.value((file, arg.value)),
            Expr::Wrap { args, .. } => self.aggregate(file, args.iter().map(|arg| arg.value)),
            Expr::Call { callee, args } => {
                let span = ast.expr(*callee).span;
                let Some(def) = self.resolve(span) else {
                    return Value::unknown();
                };
                if let DefinitionKind::Variant(_) = self.program.hir.definition(def).kind {
                    let tag = &self.program.hir.definition(def).name.value;
                    let mut value = Value::default();
                    if self.program.packed_tuple_payloads.contains(&node.span)
                        && let [arg] = args.as_slice()
                    {
                        let parts = self.value((file, arg.value));
                        let count =
                            self.program
                                .types
                                .get(&ast.expr(arg.value).span)
                                .and_then(|t| {
                                    if let Ty::Tuple(parts) = t.base_ty() {
                                        Some(parts.len())
                                    } else {
                                        None
                                    }
                                });
                        let Some(count) = count else {
                            return parts.flattened();
                        };
                        for i in 0..count {
                            value.field(
                                Payload::Variant(tag.clone(), i),
                                parts.project(&Payload::Tuple(i)),
                            );
                        }
                        return value;
                    }
                    for (idx, arg) in args.iter().enumerate() {
                        value.field(
                            Payload::Variant(tag.clone(), idx),
                            self.value((file, arg.value)),
                        );
                    }
                    return value;
                }
                if self.program.hir.intrinsic(def) == Some(Intrinsic::ResumeCtl)
                    && let Some(arg) = args.first()
                {
                    return self.value((file, arg.value)).resumed();
                }
                Value::unknown()
            }
            Expr::Record { fields, spread, .. } => {
                let mut value = spread
                    .map(|expr| self.value((file, expr)))
                    .unwrap_or_default();
                for field in fields {
                    let child = if let Some(expr) = field.explicit_value() {
                        self.value((file, expr))
                    } else if let Some(def) = self.resolve(field.name.span) {
                        self.binding(def, None)
                    } else {
                        Value::unknown()
                    };
                    value.field(Payload::Field(field.name.value.clone()), child);
                }
                value
            }
            Expr::Tuple(items) => {
                let mut value = Value::default();
                for (idx, &expr) in items.iter().enumerate() {
                    value.field(Payload::Tuple(idx), self.value((file, expr)));
                }
                value
            }
            Expr::Array(items) => self.aggregate(file, items.iter().copied()).flattened(),
            Expr::ArrayComp { body, .. }
                if matches!(ast.expr(*body).value, Expr::Closure { .. }) =>
            {
                self.value((file, *body)).flattened()
            }
            Expr::Map(items) => self
                .aggregate(file, items.iter().map(|(_, v)| *v))
                .flattened(),
            Expr::If { yes, no, .. } => {
                let mut value = self.value((file, *yes));
                if let Some(other) = no {
                    value.merge(&self.value((file, *other)));
                }
                value
            }
            Expr::Match { arms, .. } => {
                let mut value = Value::default();
                for arm in arms {
                    arm.for_each_case(&mut |_, _, body| value.merge(&self.value((file, body))));
                }
                value
            }
            Expr::GuardMatch { arms, .. } => self.aggregate(
                file,
                arms.iter().map(|arm| match arm {
                    GuardArm::Cond { body, .. } | GuardArm::Wildcard(body) => *body,
                }),
            ),
            Expr::Literal(_) | Expr::Unit | Expr::Transfer { .. } => Value::default(),
            _ => Value::unknown(),
        }
    }
}
