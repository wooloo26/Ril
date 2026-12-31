use std::collections::BTreeSet;

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Expr, ExprId, GuardArm, Member, StmtKind};
use lang_ty::{Ty, TypedProgram};

use super::{
    Binding, Call, Graph, Location, Owner, PanicInput, Payload, Projection, Sources, Value,
};

/// Reads a single iteration of the interprocedural solution. A local binding
/// can be revisited through a loop back edge. Its other initializers still
/// contribute, so only that cyclic edge is skipped.
pub(super) struct Evaluator<'a> {
    pub(super) graph: &'a Graph,
    pub(super) program: &'a TypedProgram,
    pub(super) active: BTreeSet<DefinitionId>,
}

impl<'a> Evaluator<'a> {
    pub(super) fn new(graph: &'a Graph, program: &'a TypedProgram) -> Self {
        Self {
            graph,
            program,
            active: BTreeSet::new(),
        }
    }

    fn resolve(&self, span: Span) -> Option<DefinitionId> {
        self.program
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    pub(super) fn callable(&self, owner: Owner) -> Value {
        let mut sources = Sources::default();
        sources.owners.insert(owner);
        if let Some(deps) = self.graph.demands.get(&owner) {
            sources.inputs.extend(deps.inputs.iter().cloned());
        }
        Value::single(sources)
    }

    fn binding(&mut self, def: DefinitionId, selection: Option<&Payload>) -> Value {
        if let Some(val) = self.graph.loop_values.get(&def) {
            return match selection {
                Some(key) => val.project(key),
                None => val.clone(),
            };
        }
        let Some(binding) = self.graph.bindings.get(&def) else {
            return match self.program.hir.definition(def).kind {
                DefinitionKind::Function | DefinitionKind::Primitive(_) => {
                    self.callable(Owner::Fn(def))
                }
                DefinitionKind::Variant(_) => Value::default(),
                _ => Value::unknown(),
            };
        };
        match binding {
            Binding::Continuation(owner, handler) => {
                let mut k = self.callable(*owner);
                for &rest in self.graph.suspended.get(owner).into_iter().flatten() {
                    k.merge(&self.callable(rest));
                }
                if let Some(exit) = self.graph.exits.get(handler) {
                    for (component, effects) in &exit.0 {
                        if let Projection::Call(item) = component {
                            k.0.entry(Projection::ResumeResult(None, item.clone()))
                                .or_default()
                                .merge(effects);
                        }
                    }
                }
                k
            }
            Binding::Parameter(owner, parameter) => {
                let mut value = Value::default();
                for (projection, key) in [
                    (Projection::Call(selection.cloned()), Projection::Call(None)),
                    (
                        Projection::ResumeResult(selection.cloned(), None),
                        Projection::ResumeResult(None, None),
                    ),
                ] {
                    if matches!(projection, Projection::ResumeResult(..))
                        && matches!(
                            self.program.bindings.get(&def).map(Ty::base_ty),
                            Some(Ty::Callable(_))
                        )
                    {
                        continue;
                    }
                    let input = PanicInput {
                        parameter: *parameter,
                        in_defer: false,
                        projection,
                        until: None,
                    };
                    value
                        .0
                        .entry(key)
                        .or_default()
                        .inputs
                        .insert((*owner, input));
                }
                value
            }
            Binding::From(inits) => {
                if !self.active.insert(def) {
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

    fn excludes_panic(&self, ty: &Ty, selection: Option<&Payload>) -> bool {
        let proved = |ty: &Ty| {
            let signature = match ty.base_ty() {
                Ty::Callable(c) => Some(c.as_ref()),
                _ => self.program.extract_ctl_callable(ty),
            };
            signature.is_some_and(|c| c.forbids_behavior(super::ForbiddenBehavior::Panic))
        };
        match (ty.base_ty(), selection) {
            (ty, None) => proved(ty),
            (Ty::Record(fields, _), Some(Payload::Field(key))) => {
                fields.get(key).is_some_and(|field| proved(&field.ty))
            }
            (Ty::Tuple(items), Some(Payload::Tuple(i))) => {
                items.get(*i).is_some_and(|item| proved(&item.ty))
            }
            (Ty::Adt(adt), Some(Payload::Variant(tag, i))) => {
                self.program.sum_variants_ref(adt).is_some_and(|variants| {
                    variants
                        .get(tag)
                        .and_then(|items| items.get(*i))
                        .is_some_and(proved)
                })
            }
            _ => false,
        }
    }

    fn argument(&mut self, file: FileId, call: &Call, input: &PanicInput) -> Value {
        let Some(&Some(arg)) = call.args.get(input.parameter) else {
            return Value::unknown();
        };
        match &input.projection {
            Projection::Call(payload)
                if self
                    .program
                    .types
                    .get(&self.program.hir.file(file).ast.expr(arg).span)
                    .is_some_and(|ty| self.excludes_panic(ty, payload.as_ref())) =>
            {
                Value::default()
            }
            Projection::Call(None)
                if let Some(until) = &input.until
                    && let Some(value) =
                        self.until_suspension((file, arg), call, input.parameter, until) =>
            {
                value
            }
            Projection::Call(payload) => self.selected((file, arg), payload.as_ref()),
            Projection::ResumeResult(payload, result) => {
                let v = self.selected((file, arg), payload.as_ref()).resumed();
                if let Some(key) = result {
                    v.project(key)
                } else {
                    v
                }
            }
        }
    }

    pub(super) fn substitute(&mut self, src: &Sources, file: FileId, call: &Call) -> Sources {
        let mut out = src.clone();
        out.inputs.clear();
        for (owner, input) in &src.inputs {
            if *owner == call.callee {
                let actual = self.argument(file, call, input).all();
                out.merge(&if input.in_defer {
                    actual.in_defer()
                } else {
                    actual
                });
            } else {
                out.inputs.insert((*owner, input.clone()));
            }
        }
        out
    }

    fn returned(&mut self, result: &Value, file: FileId, call: &Call) -> Value {
        let mut out = Value::default();
        for (key, src) in &result.0 {
            // A forwarded value retains the individual callable fields of
            // the actual argument, including a step obtained by resumption.
            if matches!(
                key,
                Projection::Call(None) | Projection::ResumeResult(None, None)
            ) && src.owners.is_empty()
                && !src.unknown
            {
                for (owner, input) in &src.inputs {
                    if *owner != call.callee {
                        out.0
                            .entry(key.clone())
                            .or_default()
                            .inputs
                            .insert((*owner, input.clone()));
                        continue;
                    }
                    let actual = self.argument(file, call, input);
                    for (part, sources) in actual.0 {
                        if let Projection::Call(item) = part {
                            let dest = match key {
                                Projection::Call(_) => Projection::Call(item),
                                Projection::ResumeResult(_, _) => {
                                    Projection::ResumeResult(None, item)
                                }
                            };
                            out.0.entry(dest).or_default().merge(&if input.in_defer {
                                sources.in_defer()
                            } else {
                                sources
                            });
                        }
                    }
                }
            } else {
                out.0
                    .entry(key.clone())
                    .or_default()
                    .merge(&self.substitute(src, file, call));
            }
        }
        out
    }

    fn selected(&mut self, loc: Location, selection: Option<&Payload>) -> Value {
        let (file, expr) = loc;
        let node = self.program.hir.file(file).ast.expr(expr);
        if let Expr::Path(path) = &node.value
            && let Some(id) = self.resolve(path.span)
            && selection.is_some()
        {
            return self.binding(id, selection);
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
        if let Some(ty) = self.program.types.get(&node.span) {
            if matches!(ty.base_ty(), Ty::Callable(c) if c.forbids_behavior(super::ForbiddenBehavior::Panic))
            {
                return Value::default();
            }
            if !super::carries(self.program, ty) {
                return Value::default();
            }
        }
        if let Some(call) = self.graph.calls.get(&node.span) {
            let Some(result) = self.graph.returns.get(&call.callee) else {
                return Value::unknown();
            };
            return self.returned(result, file, call);
        }
        match &node.value {
            Expr::Path(path) => self
                .resolve(path.span)
                .map_or_else(Value::unknown, |def| self.binding(def, None)),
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
                    let child = if let Some(expr) = field.value {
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
