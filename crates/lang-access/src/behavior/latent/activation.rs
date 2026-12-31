use super::*;
use crate::guard::CallArguments;

impl BKind {
    pub(in crate::behavior) fn violates(self, behavior: ForbiddenBehavior) -> bool {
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
                    matches!(source.origin, Origin::Known(_)) && source.kind != BKind::Ctl
                        || source.kind.admitted(program, call, handled)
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
        actions.0.retain(|src, _| src.kind.in_cleanup());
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
            if usage.action == Action::Recover && source.kind == BKind::Panic {
                source.cleanup_only = true;
            }
            if matches!(usage.owner, Owner::PostDefer(_)) && source.kind != BKind::Panic
                || usage.arena && source.kind == BKind::GcAlloc
                || usage.action == Action::Unwind && !source.kind.in_cleanup()
            {
                continue;
            }
            let guard = source.invoke(&guard, &args, usage.span);
            result.insert(source, guard.and(&entry));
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
                if matches!(usage.owner, Owner::PostDefer(_)) && src.kind != BKind::Panic
                    || usage.arena && src.kind == BKind::GcAlloc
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
                result.insert(contribution, active.and(entry));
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

    fn argument(&mut self, call: &Call, input: &Input) -> Value {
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
        let input = match &source.origin {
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
        let args = input.arguments.as_ref().map(|args| {
            args.apply(
                self.program,
                parameters(self.program, call.callee),
                call.site,
            )
        });
        let needed = input.required.unwrap_or(source.kind);
        let arg = self.argument(call, input);
        for (part, actual) in arg.0 {
            if part.is_result() || part.is_cleanup() != input.projection.is_cleanup() {
                continue;
            }
            for (mut item, guard) in actual.0 {
                if item.kind != needed {
                    continue;
                }
                if item.kind != source.kind {
                    if let Origin::Input(_, slot) = &mut item.origin {
                        slot.required.get_or_insert(item.kind);
                    }
                    item.kind = source.kind;
                }
                // The callee may forward a callback one more time or
                // invoke a known body now. Never substitute the wrapper's
                // arguments as if they belonged to the callback itself.
                let guard = if let Some(args) = &args {
                    item.invoke(&guard, args, call.site)
                } else {
                    guard
                };
                item.via_handlers.extend(via_handlers.iter().cloned());
                item.in_defer |= source.in_defer;
                item.cleanup_only |= source.cleanup_only;
                emit(item, when.and(&guard), part.base().clone());
            }
        }
    }

    pub(super) fn activate(&mut self, src: &Sources, kind: BKind, call: Option<&Call>) -> Sources {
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
