use super::*;
use crate::guard::CallArguments;

impl BKind {
    pub fn violates(self, behavior: ForbiddenBehavior) -> bool {
        self == Self::from_forbidden(behavior)
            || matches!(
                (self, behavior),
                (
                    Self::GcAlloc,
                    ForbiddenBehavior::Gc | ForbiddenBehavior::Alloc
                ) | (Self::Gc, ForbiddenBehavior::Alloc)
            )
    }

    pub(super) fn in_cleanup(self) -> bool {
        !matches!(self, Self::Ctl | Self::Panic)
    }

    fn admitted(
        self,
        program: &TypedProgram,
        signature: &lang_ty::Callable,
        handled: &[Operation],
    ) -> bool {
        let behavior = match self {
            Self::Gc | Self::GcAlloc => ForbiddenBehavior::Gc,
            Self::Alloc => ForbiddenBehavior::Alloc,
            Self::Ctl => ForbiddenBehavior::Ctl,
            Self::Block => ForbiddenBehavior::Block,
            Self::Panic => ForbiddenBehavior::Panic,
            Self::Abort => ForbiddenBehavior::Abort,
            Self::Diverge => ForbiddenBehavior::Diverge,
        };
        if signature.forbids_behavior(behavior) {
            return false;
        }
        self != Self::Ctl
            || signature.open_effects
            || !signature.effect_vars.is_empty()
            || !signature.effect_infers.is_empty()
            || signature.effects.iter().any(|label| {
                if !program.effect_has_ctl(label) {
                    return false;
                }
                let Some(parent) = program.effect_definition(label) else {
                    return true;
                };
                let mut operations = program
                    .hir
                    .effect_operations(parent)
                    .filter(|&op| program.hir.is_ctl_operation(op))
                    .peekable();
                operations.peek().is_none()
                    || operations
                        .any(|id| !handled.iter().any(|op| op.id == id && &op.effect == label))
            })
    }
}

impl Payload {
    pub(super) fn select_type(&self, program: &TypedProgram, ty: &Ty) -> Option<Ty> {
        match (self, ty.base_ty()) {
            (Self::Field(name), Ty::Record(fields, _)) => Some(fields.get(name)?.ty.clone()),
            (Self::Tuple(i), Ty::Tuple(items)) => Some(items.get(*i)?.ty.clone()),
            (Self::Variant(tag, i), Ty::Adt(adt)) => {
                program.sum_variants_ref(adt)?.get(tag)?.get(*i).cloned()
            }
            _ => None,
        }
    }
}

impl Projection {
    /// Recover the bound on the selected action, never another member of
    /// the same aggregate. An incomplete projection supplies no evidence.
    pub(crate) fn bound<T>(
        &self,
        program: &TypedProgram,
        ty: &Ty,
        check: impl FnOnce(&lang_ty::Callable) -> T,
    ) -> Option<T> {
        let mut ty = ty.clone();
        let mut key = self.base().as_ref();
        let mut result = self.is_result();
        let mut seen = BTreeSet::new();
        loop {
            if let Some(call) = signature(program, &ty) {
                if key.is_some() {
                    return None;
                }
                if !result {
                    return Some(check(call));
                }
                result = false;
                key = self.result().as_ref();
                ty = call.result.clone();
                seen.clear();
                continue;
            }
            ty = match ty.base_ty() {
                Ty::Adt(adt)
                    if adt.kind == lang_ty::AdtKind::Nominal && seen.insert(adt.definition) =>
                {
                    program.nominal_layout_ref(adt)?.into_owned()
                }
                Ty::Array(item) => item.ty.clone(),
                _ => key.take()?.select_type(program, &ty)?,
            };
        }
    }
}

impl Value {
    /// Only a source signature can bound an opaque input. A concrete
    /// implementation retains its own evidence for coercion checks.
    pub(super) fn restrict(&mut self, program: &TypedProgram, ty: &Ty, handled: &[Operation]) {
        let Some(call) = signature(program, ty) else {
            return;
        };
        for (part, sources) in &mut self.0 {
            if !part.is_result() && part.base().is_none() {
                sources.0.retain(|source, _| {
                    matches!(source.origin, Origin::Known(_)) && source.kind != Some(BKind::Ctl)
                        || source
                            .kind
                            .is_none_or(|kind| kind.admitted(program, call, handled))
                });
            }
        }
    }

    /// The whole producer is a safe upper bound when the active defers
    /// cannot be isolated. A user cleanup cannot suspend or panic.
    pub(super) fn bound_cleanup(&mut self) {
        if self.0.contains_key(&Projection::Cleanup(None)) {
            return;
        }
        let mut actions = self.action(false);
        actions
            .0
            .retain(|src, _| src.kind.is_none_or(BKind::in_cleanup));
        self.0.insert(Projection::Cleanup(None), actions);
    }
}

fn signature<'a>(program: &'a TypedProgram, ty: &'a Ty) -> Option<&'a lang_ty::Callable> {
    match ty.base_ty() {
        Ty::Callable(c) => Some(c),
        _ => program.extract_ctl_callable(ty),
    }
}

impl Source {
    fn invoke(&mut self, guard: &Guard, args: &CallArguments, span: Span) -> Guard {
        if let Origin::Input(_, slot) = &mut self.origin {
            slot.arguments = Some(
                slot.arguments
                    .as_ref()
                    .map_or_else(|| args.clone(), |nested| nested.invoke(args, span)),
            );
        }
        guard.invoke(args, span)
    }
}

impl values::Evaluator<'_> {
    fn applied_handlers(&self, call: &Call, input: &Input) -> Vec<Operation> {
        input
            .handled
            .iter()
            .filter_map(|op| self.applied_operation(call, input.parameter, op))
            .collect()
    }

    pub(super) fn invocation(&mut self, usage: &Invocation) -> Sources {
        let entry = Guard::at(self.program, usage.span);
        if entry.impossible() {
            return Sources::default();
        }
        let mut value = self.selected(usage.value, usage.selection.as_ref());
        let (file, expr) = usage.value;
        let ty = self
            .program
            .types
            .get(&self.program.hir.file(file).ast.expr(expr).span);
        // The invocation is of the selected callable, whose effect and
        // exclusion rows may differ from the other slots of the producer.
        let selected = ty.and_then(|ty| {
            if let Some(key) = &usage.selection {
                key.select_type(self.program, ty)
            } else if self.program.effects.joins.contains_key(&usage.span)
                && let Ty::Array(item) = ty.base_ty()
            {
                Some(item.ty.clone())
            } else {
                None
            }
        });
        let ty = selected.as_ref().or(ty);
        if let Some(ty) = ty {
            let ops = usage
                .handlers
                .iter()
                .map(|(op, _)| op.clone())
                .collect::<Vec<_>>();
            value.restrict(self.program, ty, &ops);
        }
        let mut sources = value.action(usage.action == Action::Unwind);
        if let Some(until) = &usage.until {
            sources.until(until);
        }
        if let Some(call) = ty.and_then(|t| signature(self.program, t))
            && !usage.handlers.is_empty()
        {
            let installed: Vec<_> = usage
                .handlers
                .iter()
                .filter_map(|(op, _)| op.in_signature(self.program, call))
                .collect();
            sources.map_inputs(|input| {
                input.handled.extend(installed.iter().cloned());
                input.handled.sort();
                input.handled.dedup();
            });
        }
        let args = if usage.action == Action::Call {
            CallArguments::at(self.program, usage.span)
        } else {
            CallArguments::default()
        };
        let mut result = Sources::default();
        for (mut source, guard) in sources.0 {
            if usage.action == Action::Recover && source.kind == Some(BKind::Panic) {
                source.cleanup_only = true;
            }
            if matches!(usage.owner, Owner::PostDefer(_)) && source.kind != Some(BKind::Panic)
                || usage.arena && source.kind == Some(BKind::GcAlloc)
                || usage.action == Action::Unwind && source.kind.is_some_and(|k| !k.in_cleanup())
            {
                continue;
            }
            let guard = source.invoke(&guard, &args, usage.span);
            if matches!(source.origin, Origin::Input(Owner::Invocation, _))
                && let Some(call) = self.graph.indirect_calls.get(&usage.span)
            {
                self.substitute(&source, &guard, call, |actual, when, _| {
                    result.insert(actual, when.and(&entry));
                });
            } else {
                result.insert(source, guard.and(&entry));
            }
        }
        if !usage.handlers.is_empty()
            && let Some(call) = ty.and_then(|ty| signature(self.program, ty))
        {
            self.invoke_handlers(usage, call, &entry, &mut result);
        }
        result
    }

    fn parameter_at(&self, loc: Location) -> Option<(Owner, usize)> {
        let (file, expr) = loc;
        let Expr::Path(path) = &self.program.hir.file(file).ast.expr(expr).value else {
            return None;
        };
        let id = self.program.hir.resolve(path.span)?.definition()?;
        match self.graph.bindings.get(&id)? {
            Binding::Parameter(owner, position) => Some((*owner, *position)),
            _ => None,
        }
    }

    fn invoke_handlers(
        &self,
        usage: &Invocation,
        signature: &lang_ty::Callable,
        entry: &Guard,
        result: &mut Sources,
    ) {
        let parameter = self.parameter_at(usage.value);
        let mut seen = BTreeSet::new();
        for (op, target) in usage.handlers.iter().rev() {
            if !seen.insert(op)
                || usage.action == Action::Unwind && self.program.hir.is_ctl_operation(op.id)
            {
                continue;
            }
            let exercised = self
                .graph
                .handled_conditions
                .get(&usage.span)
                .and_then(|ops| ops.get(op));
            let current = exercised.map_or_else(|| entry.clone(), |g| entry.and(g));
            if current.impossible() {
                continue;
            }
            let position = op.in_signature(self.program, signature);
            if position.is_none()
                && !signature.open_effects
                && signature.effect_vars.is_empty()
                && signature.effect_infers.is_empty()
            {
                continue;
            }
            let Some(behavior) = target.and_then(|handler| self.graph.behaviors.get(&handler))
            else {
                continue;
            };
            for (src, active) in &behavior.0 {
                if matches!(usage.owner, Owner::PostDefer(_)) && src.kind != Some(BKind::Panic)
                    || usage.arena && src.kind == Some(BKind::GcAlloc)
                {
                    continue;
                }
                let mut contribution = src.clone();
                if let (Some((owner, parameter)), Some(operation)) = (parameter, position.clone()) {
                    contribution.via_handlers.insert((
                        owner,
                        HandlerUse {
                            parameter,
                            operation,
                        },
                    ));
                }
                result.insert(contribution, active.and(&current));
            }
        }
    }

    fn handler_requirements(
        &self,
        source: &Source,
        call: &Call,
    ) -> Option<BTreeSet<(Owner, HandlerUse)>> {
        let mut retained = BTreeSet::new();
        for (owner, usage) in &source.via_handlers {
            if *owner != call.callee {
                retained.insert((*owner, usage.clone()));
                continue;
            }
            let Some(&Some(expr)) = call.args.get(usage.parameter) else {
                continue;
            };
            let span = self.program.hir.file(call.site.file).ast.expr(expr).span;
            let Some(actual) = self
                .program
                .types
                .get(&span)
                .and_then(|t| signature(self.program, t))
            else {
                continue;
            };
            let Some(op) = self.applied_operation(call, usage.parameter, &usage.operation) else {
                continue;
            };
            if let Some(operation) = op.in_signature(self.program, actual) {
                if let Some((owner, parameter)) = self.parameter_at((call.site.file, expr)) {
                    retained.insert((
                        owner,
                        HandlerUse {
                            parameter,
                            operation,
                        },
                    ));
                }
            } else if !actual.open_effects
                && actual.effect_vars.is_empty()
                && actual.effect_infers.is_empty()
                && !actual
                    .effects
                    .iter()
                    .any(|e| self.program.effect_covers(e, &op.effect))
            {
                return None;
            }
        }
        Some(retained)
    }

    pub(super) fn resolve_argument(&mut self, call: &Call, input: &Input) -> Value {
        let Some(&Some(arg)) = call.args.get(input.parameter) else {
            return Value::unknown();
        };
        let file = call.site.file;
        let loc = (file, arg);
        let part = &input.projection;
        if let Some(until) = &input.until
            && part.base().is_none()
            && !part.is_result()
            && let Some(value) = self.until_suspension(loc, call, input.parameter, until)
        {
            return value;
        }
        let mut value = self.selected(loc, part.base().as_ref());
        if part.is_result() {
            value = value.resumed();
            if let Some(key) = part.result() {
                value = value.project(key);
            }
        }
        if input.until.is_some() && part.is_cleanup() {
            value.bound_cleanup();
        }
        if !input.handled.is_empty()
            && let Some(ty) = self
                .program
                .types
                .get(&self.program.hir.file(file).ast.expr(arg).span)
        {
            value.restrict(self.program, ty, &self.applied_handlers(call, input));
        }
        value
    }

    /// For f(g), an input of the actual f can refer to a second formal
    /// of this wrapper. Follow only an exact value identity. A captured
    /// parameter of another owner must never bind to this argument list.
    fn forwarded(&self, call: &Call, through: &Input, source: &Source) -> Option<Input> {
        use lang_ty::solver::{Atom, ProofAtom};
        let Origin::Input(owner, inner) = &source.origin else {
            return None;
        };
        if through.projection != Projection::Call(None)
            || through.until.is_some()
            || inner.until.is_some()
            || !inner.handled.is_empty()
        {
            return None;
        }
        let args = through.arguments.as_ref()?;
        if *owner != Owner::Invocation {
            return None;
        }
        let position = match args.data.get(&inner.parameter)?.origin.as_ref()? {
            Atom::Val(p) if p.path.is_empty() => {
                *parameters(self.program, call.callee)?.get(&p.root)?
            }
            Atom::Proof(ProofAtom::Val(p)) if p.is_entry && p.path.is_empty() => p.param_idx,
            _ => return None,
        };
        let mut forwarded = inner.clone();
        forwarded.parameter = position;
        if let Some(nested) = &inner.arguments {
            forwarded.arguments = Some(nested.invoke(args, call.site));
        }
        Some(forwarded)
    }

    /// Substitute one dependency. If the input represents the entire
    /// argument, preserve the individual fields of the value supplied here.
    fn substitute(
        &mut self,
        source: &Source,
        when: &Guard,
        call: &Call,
        mut emit: impl FnMut(Source, Guard, Option<Payload>),
    ) {
        let when = when.apply(
            self.program,
            parameters(self.program, call.callee),
            call.site,
        );
        if when.impossible() {
            return;
        }
        let Some(via_handlers) = self.handler_requirements(source, call) else {
            return;
        };
        let initial = match &source.origin {
            Origin::Input(owner, input) if *owner == call.callee => input,
            _ => {
                let mut actual = source.clone();
                if let Origin::Input(_, slot) = &mut actual.origin
                    && let Some(args) = &mut slot.arguments
                {
                    *args = args.apply(
                        self.program,
                        parameters(self.program, call.callee),
                        call.site,
                    );
                }
                actual.via_handlers = via_handlers;
                emit(actual, when, None);
                return;
            }
        };
        let mut pending = vec![(
            initial.clone(),
            source.clone(),
            when,
            via_handlers,
            BTreeSet::new(),
        )];
        while let Some((input, source, when, handlers, mut path)) = pending.pop() {
            path.insert(input.parameter);
            let args = input.arguments.as_ref().map(|args| {
                args.apply(
                    self.program,
                    parameters(self.program, call.callee),
                    call.site,
                )
            });
            let needed = input.required.or(source.kind);
            let arg = self.argument(call, &input);
            for (part, actual) in &arg.0 {
                if part.is_result() || part.is_cleanup() != input.projection.is_cleanup() {
                    continue;
                }
                for (item, guard) in &actual.0 {
                    if item.kind != needed {
                        continue;
                    }
                    let mut item = item.clone();
                    if item.kind != source.kind {
                        if let Origin::Input(_, slot) = &mut item.origin
                            && let Some(kind) = item.kind
                        {
                            slot.required.get_or_insert(kind);
                        }
                        item.kind = source.kind;
                    }
                    // The callee may forward a callback one more time or
                    // invoke a known body now. Never substitute the wrapper's
                    // arguments as if they belonged to the callback itself.
                    let forwarded = self.forwarded(call, &input, &item);
                    let guard = if let Some(args) = &args {
                        item.invoke(guard, args, call.site)
                    } else {
                        guard.clone()
                    };
                    item.via_handlers.extend(handlers.iter().cloned());
                    item.in_defer |= source.in_defer;
                    item.cleanup_only |= source.cleanup_only;
                    let active = when.and(&guard);
                    if active.impossible() {
                        continue;
                    }
                    if let Some(next) = forwarded
                        && !path.contains(&next.parameter)
                    {
                        let handlers = std::mem::take(&mut item.via_handlers);
                        pending.push((next, item, active, handlers, path.clone()));
                    } else {
                        emit(item, active, part.base().clone());
                    }
                }
            }
        }
    }

    pub(super) fn activate(
        &mut self,
        src: &Sources,
        kind: Option<BKind>,
        call: Option<&Call>,
    ) -> Sources {
        let mut result = Sources::default();
        for (source, when) in &src.0 {
            if source.kind != kind {
                continue;
            }
            if let Some(call) = call {
                self.substitute(source, when, call, |actual, active, _| {
                    result.insert(actual, active);
                });
            } else {
                result.insert(source.clone(), when.clone());
            }
        }
        result
    }

    pub(super) fn returned(&mut self, result: &Value, call: &Call) -> Value {
        let mut out = Value::default();
        for (key, sources) in &result.0 {
            for (source, when) in &sources.0 {
                self.substitute(source, when, call, |actual, active, item| {
                    let projection = if item.is_none()
                        || key.base().is_some()
                        || key.result().is_some()
                    {
                        key.clone()
                    } else {
                        match key {
                            Projection::ResumeResult(..) => Projection::ResumeResult(None, item),
                            Projection::CleanupResult(..) => Projection::CleanupResult(None, item),
                            _ => key.with_base(item),
                        }
                    };
                    out.0.entry(projection).or_default().insert(actual, active);
                });
            }
        }
        out
    }
}
