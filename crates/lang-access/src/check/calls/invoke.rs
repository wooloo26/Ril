use super::*;
use crate::check::places;
use crate::flow::HoldKind;

type AliasMap<'a> = BTreeMap<Span, (DefinitionId, &'a Function)>;
type ClosureMap = BTreeMap<Span, ClosureModes>;

struct DowngradeCheckCtx<'a> {
    sig: Option<&'a Callable>,
    target: Option<&'a Datum>,
    id: Option<DefinitionId>,
    callee_expr: &'a Expr,
    values: &'a [(usize, Mode, Datum)],
    value_spans: &'a [Span],
    arg_was_shared: &'a [bool],
    span: Span,
}

struct KnownAliasCall<'a> {
    sig: Option<&'a Callable>,
    receiver: &'a Datum,
    receiver_span: Span,
    aliases: &'a AliasMap<'a>,
    closures: &'a ClosureMap,
    values: &'a [(usize, Mode, Datum)],
    value_spans: &'a [Span],
    carries_callable: bool,
    span: Span,
}

struct IndirectCallReturn<'a> {
    sig: Option<&'a Callable>,
    target: Option<Datum>,
    closures: &'a BTreeMap<Span, ClosureModes>,
    values: Vec<(usize, Mode, Datum)>,
    value_spans: Vec<Span>,
    has_via_closures: bool,
    all_closures_known: bool,
    carries_callable: bool,
    span: Span,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(in crate::check) enum DetachParamKind {
    Detach,
    DetachSlice,
}

impl<'p> Analyzer<'p> {
    pub(in crate::check) fn param_detach_kind(ty: &Ty) -> Option<DetachParamKind> {
        match ty.base_ty() {
            Ty::Callable(cb) if cb.is_detach() => Some(DetachParamKind::Detach),
            Ty::Array(elem) if matches!(elem.ty.base_ty(), Ty::Callable(cb) if cb.is_detach()) => {
                Some(DetachParamKind::DetachSlice)
            }
            _ => None,
        }
    }

    pub(in crate::check) fn param_is_up_mut(ty: &Ty) -> bool {
        matches!(ty.base_ty(), Ty::Callable(cb) if cb.is_up_mut())
    }

    pub(in crate::check) fn param_is_up_ref(ty: &Ty) -> bool {
        matches!(ty.base_ty(), Ty::Callable(cb) if cb.is_up_ref())
    }

    fn has_stateful_outer_handler(
        &self,
        ctx: &Context,
        cb: &Datum,
        formal_covered: &[String],
    ) -> bool {
        let is_covered = |eff: &str| {
            formal_covered
                .iter()
                .any(|cov| self.program.effect_covers(cov, eff))
        };
        let handler_is_stateful = |handler_datum: &Datum| {
            handler_datum.contains_live_callable_environment()
                || handler_datum
                    .members
                    .values()
                    .flat_map(Datum::origins)
                    .any(|o| o.mode != Access::Immutable)
        };
        for (op_id, eff) in &cb.latent_operations {
            if is_covered(eff) {
                continue;
            }
            let op_key = crate::check::Operation {
                id: *op_id,
                effect: eff.clone(),
            };
            if ctx.handlers.get(&op_key).is_some_and(handler_is_stateful) {
                return true;
            }
        }
        for eff in &cb.latent_effects {
            if is_covered(eff) {
                continue;
            }
            if ctx
                .handlers
                .iter()
                .any(|(op, handler_datum)| op.effect == *eff && handler_is_stateful(handler_datum))
            {
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn check_detach_callable_datum(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        cb: &Datum,
        cb_span: Option<Span>,
        kind: DetachParamKind,
        allows_ref: bool,
        allows_mut: bool,
        forbid_ctl: bool,
        invoke_obligations: bool,
        formal_covered: &[String],
        call_span: Span,
    ) {
        if kind == DetachParamKind::DetachSlice {
            for member in cb.members.values() {
                let elem_span = member.roots.first().and_then(|r| r.snapshot_provider);
                self.check_detach_callable_datum(
                    ctx,
                    ledger,
                    member,
                    elem_span.or(cb_span),
                    DetachParamKind::Detach,
                    allows_ref,
                    allows_mut,
                    forbid_ctl,
                    invoke_obligations,
                    formal_covered,
                    call_span,
                );
            }
            return;
        }
        if invoke_obligations {
            self.link_invocation(ctx, cb);
            for source in cb.root_dependencies() {
                self.seed(ctx, Obligation::Invoke(source));
            }
            self.charge_latent_effects_filtered_if(
                ctx,
                ledger,
                cb,
                formal_covered,
                call_span,
                None,
            );
        }
        if forbid_ctl
            && (cb.uses_ctl_handler
                || cb
                    .latent_operations
                    .iter()
                    .any(|op| self.program.hir.is_ctl_operation(op.0)))
        {
            self.error(
                Code::E0616,
                call_span,
                "ctl cannot be performed inside detached @no(ctl) callable",
            );
        }
        if self.has_stateful_outer_handler(ctx, cb, formal_covered) {
            self.error(
                Code::E0523,
                call_span,
                "detached callable cannot invoke stateful outer effect handler",
            );
        }
        let err_span = cb_span.unwrap_or(call_span);
        if let Some(span) = cb_span
            && let Some(caps) = self.closure_captures.get(&span).cloned()
        {
            let consumed_decls: BTreeSet<Span> = self
                .program
                .closure_consumed_linear
                .get(&span)
                .map(|ids| {
                    ids.iter()
                        .map(|id| self.program.hir.definition(*id).name.span)
                        .collect()
                })
                .unwrap_or_default();
            for (decl, mode) in &caps {
                let bad_mode = if allows_mut {
                    false
                } else if allows_ref {
                    matches!(mode, Mode::Mut | Mode::Shared)
                } else {
                    matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared)
                };
                if bad_mode && !consumed_decls.contains(decl) {
                    self.error(
                        Code::E0523,
                        span,
                        "detached callable cannot capture forbidden live binding",
                    );
                }
                if let Some(ty) = self
                    .definition(*decl)
                    .and_then(|id| self.program.bindings.get(&id))
                    && self.program.is_thread_local(ty) == Some(true)
                {
                    self.error(
                        Code::E0534,
                        span,
                        "detached callable cannot capture thread-local value",
                    );
                }
            }
        }
        if !allows_mut {
            let bad_origin = |mode: Access| {
                if allows_ref {
                    matches!(mode, Access::Mut | Access::Shared)
                } else {
                    matches!(mode, Access::Ref | Access::Mut | Access::Shared)
                }
            };
            if cb
                .members
                .values()
                .flat_map(Datum::origins)
                .any(|o| bad_origin(o.mode))
            {
                self.error(
                    Code::E0523,
                    err_span,
                    "detached callable cannot capture forbidden live state",
                );
            }
            if cb
                .members
                .values()
                .flat_map(Datum::origins)
                .any(|o| matches!(o.alloc_region, AllocRegion::Local { .. }))
            {
                self.error(
                    Code::E0608,
                    err_span,
                    "detached callable cannot capture arena-allocated value",
                );
            }
        }
    }

    pub(in crate::check) fn check_up_mut_callable_datum(
        &mut self,
        cb: &Datum,
        cb_span: Option<Span>,
        call_span: Span,
    ) {
        let err_span = cb_span.unwrap_or(call_span);
        if let Some(span) = cb_span
            && let Some(caps) = self.closure_captures.get(&span).cloned()
        {
            for (_, mode) in &caps {
                if *mode == Mode::Shared {
                    self.error(
                        Code::E0534,
                        span,
                        "&up(mut) callable cannot capture ^mut shared-mutable binding",
                    );
                }
            }
        }
        if cb
            .members
            .values()
            .flat_map(Datum::origins)
            .any(|o| o.mode == Access::Shared)
        {
            self.error(
                Code::E0534,
                err_span,
                "&up(mut) callable cannot capture ^mut shared-mutable state",
            );
        }
    }

    fn check_detach_value_arg(&mut self, val_datum: &Datum, val_span: Span) {
        let val_ty = self.ty(val_span);
        let is_flat_copy = self.program.is_immediate_nogc_scalar(val_ty)
            || self.program.flat_sret_bytes(val_ty).is_some();
        if !is_flat_copy
            && val_datum.origins().any(|o| {
                matches!(o.alloc_region, AllocRegion::Local { .. })
                    || (self.no.gc && o.alloc_region == AllocRegion::CallerAlloc)
            })
        {
            self.error(
                Code::E0608,
                val_span,
                "arena-allocated value cannot escape across &detach boundary",
            );
        }
    }

    fn check_detach_call_arguments(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        sig: &Callable,
        values: &[(usize, Mode, Datum)],
        value_spans: &[Span],
        call_span: Span,
    ) {
        for param_name in sig.detach_binding_names() {
            if let Some(param_idx) = sig
                .parameters
                .iter()
                .position(|p| p.label.as_deref() == Some(param_name))
                && let Some(((_, _, val_datum), &val_span)) = values
                    .iter()
                    .zip(value_spans)
                    .find(|((idx, _, _), _)| *idx == param_idx)
            {
                self.check_detach_value_arg(val_datum, val_span);
            }
        }

        let mut up_mut_args: Vec<(Span, &Datum)> = Vec::new();
        for ((param_idx, _, arg_datum), &arg_span) in values.iter().zip(value_spans) {
            let Some(param) = sig.parameters.get(*param_idx) else {
                continue;
            };
            let is_up_mut = Self::param_is_up_mut(&param.ty);
            let is_up_ref = Self::param_is_up_ref(&param.ty);
            if is_up_mut {
                self.check_up_mut_callable_datum(arg_datum, Some(arg_span), call_span);
                up_mut_args.push((arg_span, arg_datum));
            }
            let Some(kind) = Self::param_detach_kind(&param.ty) else {
                continue;
            };
            let formal_cb = match param.ty.base_ty() {
                Ty::Callable(cb) => Some(cb),
                Ty::Array(elem) => match elem.ty.base_ty() {
                    Ty::Callable(cb) => Some(cb),
                    _ => None,
                },
                _ => None,
            };
            let forbid_ctl = formal_cb
                .is_some_and(|cb| cb.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl));
            let formal_covered: &[String] = formal_cb.map_or(&[], |cb| cb.effects.as_slice());
            self.check_detach_callable_datum(
                ctx,
                ledger,
                arg_datum,
                Some(arg_span),
                kind,
                is_up_ref || is_up_mut,
                is_up_mut,
                forbid_ctl,
                true,
                formal_covered,
                call_span,
            );
        }

        let cap_mode = |d: &Datum| {
            if d.origins().any(|o| o.mode == Access::Shared) {
                Mode::Shared
            } else if d.origins().any(|o| o.mode == Access::Mut) {
                Mode::Mut
            } else if d.origins().any(|o| o.mode == Access::Ref) {
                Mode::Ref
            } else {
                Mode::Plain
            }
        };
        for i in 0..up_mut_args.len() {
            let Some(&(l_span, l_cb)) = up_mut_args.get(i) else {
                continue;
            };
            for &(r_span, r_cb) in up_mut_args.iter().skip(i + 1) {
                if let (Some(l_caps), Some(r_caps)) = (
                    self.closure_captures.get(&l_span).cloned(),
                    self.closure_captures.get(&r_span).cloned(),
                ) {
                    let mut reported = false;
                    for (l_decl, l_mode) in &l_caps {
                        for (r_decl, r_mode) in &r_caps {
                            if l_decl == r_decl
                                && (matches!(l_mode, Mode::Mut | Mode::Shared)
                                    || matches!(r_mode, Mode::Mut | Mode::Shared))
                            {
                                self.error(
                                    Code::E0523,
                                    call_span,
                                    "&up(mut) branches cannot share mutable binding",
                                );
                                reported = true;
                                break;
                            }
                        }
                        if reported {
                            break;
                        }
                    }
                }
                let mut reported = false;
                for l_cap in l_cb.members.values() {
                    let lm = cap_mode(l_cap);
                    for r_cap in r_cb.members.values() {
                        let rm = cap_mode(r_cap);
                        if (matches!(lm, Mode::Mut | Mode::Shared)
                            || matches!(rm, Mode::Mut | Mode::Shared))
                            && conflicts(l_cap, lm, r_cap, rm).next().is_some()
                        {
                            self.error(
                                Code::E0523,
                                call_span,
                                "&up(mut) branches capture overlapping mutable regions",
                            );
                            reported = true;
                            break;
                        }
                    }
                    if reported {
                        break;
                    }
                }
                if !reported {
                    let l_is_up_mut = matches!(
                        self.ty(l_span).base_ty(),
                        Ty::Callable(cb) if cb.is_up_mut()
                    );
                    let r_is_up_mut = matches!(
                        self.ty(r_span).base_ty(),
                        Ty::Callable(cb) if cb.is_up_mut()
                    );
                    if (l_is_up_mut || r_is_up_mut)
                        && (conflicts(l_cb, Mode::Mut, r_cb, Mode::Mut).next().is_some()
                            || l_cb.roots.iter().any(|lr| {
                                r_cb.roots.iter().any(|rr| lr.region.overlaps(&rr.region))
                            }))
                    {
                        self.error(
                            Code::E0523,
                            call_span,
                            "&up(mut) arguments cannot alias the same mutable callable",
                        );
                    }
                }
            }
        }
    }

    pub(in crate::check) fn sum_variant_freshness(
        &self,
        sum_ty: &Ty,
        arg_spans: &[Span],
        args: &[(Mode, &Datum, bool)],
        packed_tuple: bool,
        variant_has_live: bool,
    ) -> (bool, bool) {
        if self.program.is_writable(sum_ty) == Some(false) {
            return (false, false);
        }
        if packed_tuple && !variant_has_live {
            return (false, true);
        }
        let all_payloads_non_writable = arg_spans
            .iter()
            .all(|&s| self.program.is_writable(self.ty(s)) == Some(false));
        if all_payloads_non_writable {
            return (false, true);
        }
        let any_writable_fresh = args
            .iter()
            .zip(arg_spans)
            .any(|(&(mode, d, was_fresh), &s)| {
                self.program.is_writable(self.ty(s)) != Some(false)
                    && (matches!(mode, Mode::New | Mode::Ref | Mode::Mut | Mode::Shared)
                        || d.requires_new
                        || was_fresh)
            });
        if any_writable_fresh {
            return (true, false);
        }
        let all_trivially_fresh = args.iter().zip(arg_spans).all(|(&(_, d, _), &s)| {
            self.program.is_writable(self.ty(s)) == Some(false) || d.trivially_fresh
        });
        if all_trivially_fresh {
            return (false, true);
        }
        (false, false)
    }

    pub(in crate::check) fn wrap(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        _path: &lang_syntax::syntax::Path,
        args: &[Argument],
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let target_ty = self.ty(span).clone();
        let is_non_writable_target = self.program.is_writable(&target_ty) == Some(false);
        match args {
            [] => Datum::default(),
            [arg] => {
                let node = ast.expr(arg.value);
                let value = if matches!(node.value, Expr::Closure { .. }) {
                    self.closure(ctx, ledger, arg.value, false)
                } else {
                    self.expr(ctx, ledger, arg.value)
                };
                let mut value = if is_non_writable_target {
                    let mut val =
                        self.prepare_argument(ctx, ledger, arg, value, node.span, Mode::Plain);
                    for (conflict, held_span) in ledger.hold_conflicts_with_span(&val, Mode::Plain)
                    {
                        self.check_conflict_with_guidance(
                            ctx,
                            conflict,
                            None,
                            node.span,
                            "argument authority overlaps an active handler hold",
                            Some((held_span, "active handler hold starts here")),
                            Some("narrow the `with` handler to a smaller block so it does not overlap this access"),
                        );
                    }
                    val.requires_new = false;
                    val.trivially_fresh = false;
                    val.transform(&mut |origin| {
                        origin.new = false;
                        origin.mode = Access::Immutable;
                    });
                    val
                } else {
                    match arg.mode {
                        Mode::Plain if value.requires_new => value,
                        Mode::Plain if Self::forwards_via(ctx, &value) => {
                            self.prepare_argument(ctx, ledger, arg, value, node.span, Mode::Via)
                        }
                        mode => {
                            let value =
                                self.prepare_argument(ctx, ledger, arg, value, node.span, mode);
                            for (conflict, held_span) in
                                ledger.hold_conflicts_with_span(&value, mode)
                            {
                                self.check_conflict_with_guidance(
                                    ctx,
                                    conflict,
                                    None,
                                    node.span,
                                    "argument authority overlaps an active handler hold",
                                    Some((held_span, "active handler hold starts here")),
                                    Some("narrow the `with` handler to a smaller block so it does not overlap this access"),
                                );
                            }
                            value
                        }
                    }
                };
                if self.program.is_must_consume(self.ty(node.span))
                    && !matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                {
                    self.consume_linear(ctx, ledger, &mut value);
                }
                if value.roots.is_empty() && self.program.is_must_consume(self.ty(span)) {
                    let mut source = if is_non_writable_target {
                        Datum::immutable_alloc(span, ctx.active_region)
                    } else {
                        Datum::source(span, Access::Mut, true)
                    };
                    source.linear = value.into_inner().linear;
                    value = source;
                }
                value
            }
            many => {
                let mut tuple = if is_non_writable_target {
                    Datum::immutable_alloc(span, ctx.active_region)
                } else {
                    Datum::source(span, Access::Mut, true)
                };
                let mut pending = places::MemberHandoff::new(ctx);
                for (index, arg) in many.iter().enumerate() {
                    let node = ast.expr(arg.value);
                    let mut value = if matches!(node.value, Expr::Closure { .. }) {
                        self.closure(ctx, ledger, arg.value, false)
                    } else {
                        self.expr(ctx, ledger, arg.value)
                    };
                    self.reserve_member(ctx, &mut value, node.span, &mut pending);
                    let value =
                        self.receive_member(ctx, ledger, value, Access::Immutable, node.span);
                    tuple
                        .members
                        .insert(Coordinate::Index(index.to_string()), value);
                }
                pending.finish(ctx, ledger);
                tuple
            }
        }
    }

    pub(super) fn call_value(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        callee_id: ExprId,
        args: &[Argument],
        span: Span,
        id: Option<DefinitionId>,
    ) -> Datum {
        let callee = self.ast(ctx.file).expr(callee_id);
        let def = id.map(|id| self.program.hir.definition(id));
        let name = def.map_or("", |def| def.name.value.as_str());
        let primitive = def.is_some_and(|def| matches!(def.kind, DefinitionKind::Primitive(_)));
        let module = id.and_then(|id| self.program.hir.primitive_module(id));
        let join = self.program.effects.joins.get(&span);
        let args = join
            .and_then(|plan| plan.literal.as_deref())
            .unwrap_or(args);
        let sig = join
            .and_then(|plan| {
                if plan.literal.is_some() {
                    Some(plan.branches.as_ref())
                } else {
                    // A destructive array worker requires a fresh input.
                    plan.worker.and_then(|worker| {
                        self.program.callables.get(&worker).map(|sig| sig.as_ref())
                    })
                }
            })
            .or_else(|| id.and_then(|id| self.program.callables.get(&id).map(|s| s.as_ref())))
            .or_else(|| match self.ty(callee.span) {
                Ty::Callable(sig) => Some(sig.as_ref()),
                _ => None,
            });
        let mut target = (id.is_none() || def.is_some_and(|def| def.kind == DefinitionKind::Local))
            .then(|| self.expr(ctx, ledger, callee_id));
        let is_linear_callee = sig.is_some_and(|sig| sig.is_linear)
            || self.program.is_must_consume(self.ty(callee.span));
        let closures = target
            .as_ref()
            .map_or_else(BTreeMap::new, |receiver| self.known_closures(receiver));
        let has_via_closures = closures
            .values()
            .any(|modes| !modes.via.is_empty() || !modes.member_axes.is_empty());
        let all_closures_known = target.as_ref().is_some_and(|target| {
            !target.roots.is_empty()
                && target
                    .roots
                    .iter()
                    .all(|root| Self::known_closure(&closures, root).is_some())
        });
        let checked_local = all_closures_known
            && closures.values().all(|m| {
                m.local_effects
                    .as_ref()
                    .is_some_and(|(owner, _)| *owner == ctx.owner)
            });
        let aliases = self.collect_callable_aliases(target.as_ref());
        let all_aliases_known = !aliases.is_empty()
            && target.as_ref().is_some_and(|target| {
                target.roots.iter().all(|root| {
                    Self::known_closure(&closures, root).is_some()
                        || root.storage_read.is_none()
                            && root.region.selection.is_empty()
                            && aliases
                                .contains_key(&root.function_instance.unwrap_or(root.region.source))
                })
            });
        if let Some(target) = &target {
            let requires_writer = sig.is_some_and(|sig| sig.has_writable_up()) && !is_linear_callee;
            if requires_writer && target.invocations.is_empty() {
                self.mutate(ctx, ledger, target, callee.span);
            } else if requires_writer && !target.writers() {
                let mut diag = Diagnostic::error(
                    Code::E0520,
                    callee.span,
                    "callable requires a writable path",
                );
                if let Some(root) = target.roots.iter().find(|r| !r.mode.writes())
                    && root.region.source != callee.span
                {
                    let mode_desc = match root.mode {
                        Access::Ref => "read-only 'ref'",
                        Access::Immutable => "deeply immutable",
                        _ => "non-writable",
                    };
                    diag = diag.with_label(
                        root.region.source,
                        format!("callable path has {mode_desc} access here"),
                    );
                }
                diag = diag.with_help("bind or pass the stateful callable with 'mut' or '^mut'");
                self.diagnostics.push(diag);
            }
            if checked_local {
                self.record_invocation(ctx, target, span);
                self.link_closure_effects(ctx, ledger, &closures, span);
            } else {
                self.invoke_callable_obligations(ctx, ledger, target, span);
            }
        }
        let syntax = id
            .filter(|_| join.is_none())
            .and_then(|id| self.function_syntax(id));
        let indirect_template = target.as_ref().is_some_and(|target| {
            target.roots.iter().any(|root| {
                ctx.formals.contains(&Some(root.region.source))
                    || root.region.selection.is_empty()
                        && self.definition(root.region.source).is_some_and(|id| {
                            self.program.hir.definition(id).kind == DefinitionKind::Function
                        })
            })
        });
        let is_constructor = def.is_some_and(data_constructor);
        let packed_tuple = self.program.packed_tuple_payloads.contains(&span);
        let mut evaluated = self.evaluate_call_arguments(
            ctx,
            ledger,
            &CallTargetMeta {
                id,
                def,
                name,
                primitive,
                sig,
                syntax,
                has_via_closures,
                all_aliases_known,
                indirect_template,
                is_constructor,
            },
            args,
            packed_tuple,
            span,
        );

        // A stored structure is evaluated and consumed once as a whole.
        // Its slots still need independent detachment and effect checks.
        if let Some(plan) = join.filter(|p| p.literal.is_none()) {
            evaluated.project_jobs(self.program, ctx.file, ledger, plan);
        }
        let sig = join.map(|p| p.branches.as_ref()).or(sig);
        let EvaluatedCallArgs {
            mut values,
            value_spans,
            arg_fresh,
            arg_was_shared,
            choices,
        } = evaluated;

        // Constructors store identities. Materialize the argument graph for
        // overlap checks, but keep the original edges in the constructed value.
        let fields = is_constructor.then(|| values.clone());
        for (_, _, value) in &mut values {
            *value = ledger.snapshot(value);
        }
        self.check_capture_overlap(
            ctx,
            syntax,
            target.as_ref(),
            &CallEntry {
                arguments: &values,
                spans: &value_spans,
                ledger,
                span,
                invocation: &[],
                environment: None,
            },
        );
        let is_resume_ctl = id.and_then(|id| self.program.hir.intrinsic(id))
            == Some(lang_hir::Intrinsic::ResumeCtl);
        let downgrade_sig = if is_resume_ctl {
            args.first().and_then(|k_arg| {
                self.program
                    .extract_ctl_callable(self.ty(self.ast(ctx.file).expr(k_arg.value).span))
            })
        } else {
            sig
        };
        let downgrade_target = if is_resume_ctl {
            values.first().map(|(_, _, v)| v)
        } else {
            target.as_ref()
        };
        self.check_unhandled_effect_downgrades(
            ctx,
            ledger,
            DowngradeCheckCtx {
                sig: downgrade_sig,
                target: downgrade_target,
                id,
                callee_expr: &callee.value,
                values: &values,
                value_spans: &value_spans,
                arg_was_shared: &arg_was_shared,
                span,
            },
        );
        self.check_argument_authority_conflicts(ctx, ledger, &values, &value_spans);
        if let Some(sig) = sig {
            self.check_detach_call_arguments(ctx, ledger, sig, &values, &value_spans, span);
        }

        if !choices.is_empty() {
            if all_aliases_known {
                self.mode_uses
                    .extend(aliases.values().map(|&(callee, _)| ModeUse {
                        span,
                        callee,
                        choices: choices.clone(),
                    }));
            } else if let Some(callee) = id {
                self.mode_uses.push(ModeUse {
                    span,
                    callee,
                    choices,
                });
            }
        }
        if let Some(target) = &target {
            self.check_live(
                ctx,
                ledger,
                target,
                callee.span,
                "argument handoff ended the callable path",
            );
        }
        if !all_aliases_known && let (Some(target), Some(signature)) = (&target, sig) {
            self.record_snapshot_invocation(ctx, ledger, target, (&values, &value_spans), span);
            self.record_indirect_modes(
                ctx,
                target,
                signature,
                &values,
                &value_spans,
                (span, ledger),
            );
        }
        if is_linear_callee && let Some(target) = &mut target {
            self.consume_linear(ctx, ledger, target);
        }
        for (&owner, modes) in &closures {
            self.record_snapshot_call(
                ctx,
                (owner, &modes.formals),
                (span, ledger),
                (&values, &value_spans),
            );
            if let Some(signature) = sig {
                self.record_callable_arguments(
                    ctx,
                    (owner, &modes.formals),
                    signature,
                    &values,
                    &value_spans,
                    (span, ledger),
                );
            }
            for ((index, mode, argument), &argument_span) in values.iter().zip(&value_spans) {
                for (_, axis) in modes
                    .member_axes
                    .iter()
                    .filter(|(position, _)| position == index)
                {
                    self.link_schema_argument(ctx, owner, axis.clone(), argument, argument_span);
                }
                if let Some(formal) = modes.formals.get(*index).copied().flatten() {
                    let formal_open_effects = sig
                        .and_then(|s| s.parameters.get(*index))
                        .is_some_and(|p| p.ty.contains_any_open_effect_callable());
                    let start = self.rules.len();
                    self.apply_closure_input(
                        ctx,
                        ledger,
                        (owner, formal),
                        (*mode, argument, argument_span),
                        (
                            modes.via.contains(&formal),
                            (all_closures_known || all_aliases_known) && modes.models_publication,
                            formal_open_effects,
                        ),
                    );
                    self.condition_range(start, span, &Default::default());
                }
            }
        }
        if let Some(mut fields) = fields {
            if def.is_some_and(|def| matches!(def.kind, DefinitionKind::Variant(_))) {
                for ((idx, _, d), &arg_span) in fields.iter().zip(&value_spans) {
                    if self
                        .program
                        .sum_variant_slot_mode(self.ty(span), name, *idx)
                        .mode
                        == Mode::Mut
                        && Self::has_unpromoted_writable_capture(d)
                    {
                        self.error(
                            Code::E0510,
                            arg_span,
                            "a closure retaining a writer needs shared writable storage",
                        );
                    }
                }
            }
            let variant_has_live = def
                .is_some_and(|def| matches!(def.kind, DefinitionKind::Variant(_)))
                && self.program.sum_variant_has_live_slot(self.ty(span), name);
            let arg_refs: Vec<(Mode, &Datum, bool)> = fields
                .iter()
                .zip(&arg_fresh)
                .map(|((_, m, d), &f)| (*m, d, f))
                .collect();
            let (req_new, triv_fresh) = self.sum_variant_freshness(
                self.ty(span),
                &value_spans,
                &arg_refs,
                packed_tuple,
                variant_has_live,
            );
            if self.program.is_writable(self.ty(span)) == Some(false) {
                for ((_, _, d), &arg_span) in fields.iter_mut().zip(&value_spans) {
                    if d.requires_new
                        || (self.program.is_must_consume(self.ty(arg_span))
                            && d.roots.iter().all(|r| r.new))
                    {
                        d.freeze();
                    }
                }
            }
            let has_via_arg = (!packed_tuple || variant_has_live)
                && self.program.is_writable(self.ty(span)) != Some(false)
                && fields.iter().any(|&(_, m, _)| m == Mode::Via);
            let has_live_slot_arg = variant_has_live
                && fields.iter().any(|(_, m, d)| {
                    matches!(
                        m,
                        Mode::Ref | Mode::Shared | Mode::Mut | Mode::New | Mode::Via
                    ) || d.requires_new
                        || d.origins().any(|o| o.mode != Access::Immutable)
                });
            let fields = if packed_tuple {
                let mut tuple = constructor(span, fields, !req_new && !has_live_slot_arg);
                if !req_new {
                    tuple.requires_new = false;
                }
                vec![(0, Mode::Plain, tuple)]
            } else {
                fields
            };
            let mut result =
                constructor(span, fields, !req_new && !has_via_arg && !has_live_slot_arg);
            if !req_new {
                result.requires_new = false;
                result.set_trivially_fresh(triv_fresh);
            }
            for root in &mut result.roots {
                root.alloc_region = ctx.active_region;
            }
            if def.is_some_and(|def| matches!(def.kind, DefinitionKind::Variant(_))) {
                result.set_variant(name);
            }
            return result;
        }
        if primitive {
            if self.dispatch_primitive_insertion(
                ctx,
                ledger,
                (module, name),
                (&values, &value_spans),
                span,
            ) {
                return Datum::default();
            }
            let intrinsic = id.and_then(|id| self.program.hir.intrinsic(id));
            return self.primitive(ctx, ledger, (intrinsic, sig), &values, args, span);
        }
        for (i, (_, mode, target)) in values.iter().enumerate() {
            if *mode == Mode::Mut && target.roots.iter().any(|r| r.draft.is_some()) {
                for (j, ((_, _, other), &other_span)) in values.iter().zip(&value_spans).enumerate()
                {
                    if i != j {
                        self.check_draft_insertion(ctx, ledger, target, other, other_span);
                    }
                }
            }
        }
        if let (Some(id), Expr::Path(path)) = (id, &callee.value)
            && let Some(operation) = self.operation(id, path.span)
        {
            self.use_effect(
                ctx,
                ledger,
                Obligation::Operation(operation.clone()),
                span,
                None,
            );
            for (_, mode, value) in &values {
                if *mode == Mode::Shared {
                    ledger.mark_retained(value);
                }
                if !value.invocations.is_empty() {
                    self.link_invocation(ctx, value);
                }
            }
            if let Some(handler) = ctx.handlers.get(&operation) {
                let closures = self.known_closures(handler);
                let entry = CallEntry {
                    arguments: &values,
                    spans: &value_spans,
                    ledger,
                    span,
                    invocation: &[],
                    environment: None,
                };
                if let Some(after) = self.closure_storage(ctx, &closures, handler, &entry, false) {
                    *ledger = after;
                }
            }
        }
        if syntax.is_none()
            && !checked_local
            && !all_aliases_known
            && let Some(sig) = sig
        {
            self.charge_call_effects(ctx, ledger, sig, None, true, span);
            if sig.open_effects
                && !ctx.probing_defer
                && let Ty::Callable(actual) = self.ty(callee.span)
            {
                for effect in &actual.effects {
                    self.effect(ctx, ledger, effect, span);
                }
            }
        }
        if let Some(fun) = syntax {
            return self.named_call(ctx, ledger, fun, sig, (&values, &value_spans), (span, &[]));
        }
        let carries_callable =
            crate::check::higher_order::carries_callable(self.program, self.ty(span));
        if all_aliases_known && let Some(receiver) = &target {
            return self.dispatch_known_aliases(
                ctx,
                ledger,
                KnownAliasCall {
                    sig,
                    receiver,
                    receiver_span: callee.span,
                    aliases: &aliases,
                    closures: &closures,
                    values: &values,
                    value_spans: &value_spans,
                    carries_callable,
                    span,
                },
            );
        }
        self.resolve_indirect_call_return(
            ctx,
            ledger,
            IndirectCallReturn {
                sig,
                target,
                closures: &closures,
                values,
                value_spans,
                has_via_closures,
                all_closures_known,
                carries_callable,
                span,
            },
        )
    }

    // The same closure can be called with different arguments. Reference
    // its obligations instead of charging the union stored on the value.
    fn link_closure_effects(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        closures: &ClosureMap,
        span: Span,
    ) {
        for fact in closures
            .values()
            .filter_map(|m| m.local_effects.as_ref())
            .flat_map(|(_, effects)| effects.iter().cloned())
        {
            match &fact.obligation {
                Obligation::Effect(_) | Obligation::DirectEffect(_) | Obligation::Operation(_) => {
                    self.use_effect(ctx, ledger, fact.obligation.clone(), span, Some(fact));
                }
                Obligation::EffectVar(v) | Obligation::DirectEffectVar(v) => {
                    self.use_row_if(
                        ctx,
                        ledger,
                        Some(*v),
                        matches!(fact.obligation, Obligation::DirectEffectVar(_)),
                        span,
                        Some(fact),
                    );
                }
                Obligation::OpenEffect | Obligation::DirectOpenEffect => {
                    self.use_row_if(
                        ctx,
                        ledger,
                        None,
                        matches!(fact.obligation, Obligation::DirectOpenEffect),
                        span,
                        Some(fact),
                    );
                }
                _ => {}
            }
        }
    }

    fn collect_callable_aliases(&self, target: Option<&Datum>) -> AliasMap<'p> {
        target
            .iter()
            .flat_map(|target| &target.roots)
            .filter(|root| root.region.selection.is_empty() && root.storage_read.is_none())
            .filter_map(|root| {
                let owner = root.region.source;
                let id = self.definition(owner)?;
                if self.program.hir.definition(id).kind != DefinitionKind::Function {
                    return None;
                }
                let fun = self.function_syntax(id)?;
                // The body can be replayed without resolving a captured environment.
                ((fun.body.is_some() || self.imports.functions.contains_key(&id))
                    && !fun.is_meta
                    && fun
                        .signature
                        .obligations
                        .state
                        .iter()
                        .all(|clause| clause.kind != StateKind::Environment))
                .then_some((root.function_instance.unwrap_or(owner), (id, fun)))
            })
            .collect()
    }

    fn evaluate_call_arguments(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        meta: &CallTargetMeta<'_>,
        args: &[Argument],
        packed_tuple: bool,
        call_span: Span,
    ) -> EvaluatedCallArgs {
        let ast = self.ast(ctx.file);
        let mut given = vec![
            false;
            if packed_tuple {
                args.len()
            } else {
                meta.sig
                    .map_or(args.len(), |signature| signature.parameters.len())
            }
        ];
        let mut values: Vec<CallArgument> = Vec::new();
        let reserved = ctx.reserved_inputs.len();
        let mut handoffs = Vec::new();
        let mut inspections = Vec::new();
        let mut value_spans = Vec::new();
        let mut arg_fresh = Vec::new();
        let mut arg_was_shared = Vec::new();
        let mut choices = Vec::new();
        let refining_assert = meta.sig.is_some_and(|sig| sig.asserts_param_true(0))
            && args
                .get(1)
                .is_none_or(|arg| matches!(ast.expr(arg.value).value, Expr::Literal(_)));
        for (position, arg) in args.iter().enumerate() {
            let node = ast.expr(arg.value);
            let Some(index) = arg
                .name
                .as_ref()
                .and_then(|name| {
                    meta.sig.and_then(|sig| {
                        sig.parameters
                            .iter()
                            .position(|p| p.label.as_deref() == Some(&name.value))
                    })
                })
                .or_else(|| given.iter().position(|given| !given))
            else {
                continue;
            };
            if let Some(given) = given.get_mut(index) {
                *given = true;
            }
            let intrinsic = meta.id.and_then(|id| self.program.hir.intrinsic(id));
            let parameter = if packed_tuple {
                None
            } else if intrinsic == Some(lang_hir::Intrinsic::ResumeCtl) && index == 1 {
                args.first()
                    .and_then(|k_arg| {
                        self.program
                            .extract_ctl_callable(self.ty(ast.expr(k_arg.value).span))
                    })
                    .and_then(|cb| cb.parameters.first())
            } else {
                meta.sig.and_then(|sig| sig.parameters.get(index))
            };
            let value = if matches!(node.value, Expr::Closure { .. }) {
                let mut arg_ctx = ctx.clone();
                if index == 1
                    && matches!(
                        intrinsic,
                        Some(
                            lang_hir::Intrinsic::SysArenaFixed
                                | lang_hir::Intrinsic::SysArenaFrame
                                | lang_hir::Intrinsic::SysArenaScoped
                        )
                    )
                {
                    let depth = (arg_ctx.arena_stack.len() as u32) + 1;
                    arg_ctx.parent_token_region = Some(ctx.active_region);
                    arg_ctx.arena_stack.push(ArenaFrame {
                        scope: call_span,
                        depth,
                        is_fixed: intrinsic == Some(lang_hir::Intrinsic::SysArenaFixed),
                    });
                    arg_ctx.active_region = AllocRegion::Local {
                        scope: call_span,
                        depth,
                    };
                } else if index == 1 && intrinsic == Some(lang_hir::Intrinsic::SysArenaInRegion) {
                    let target_region = values
                        .iter()
                        .find(|(pos, _, _)| *pos == 0)
                        .and_then(|(_, _, tok)| tok.token_region)
                        .unwrap_or(AllocRegion::CallerAlloc);
                    arg_ctx.active_region = target_region;
                } else if index == 2
                    && matches!(
                        intrinsic,
                        Some(
                            lang_hir::Intrinsic::ArraySplitMut
                                | lang_hir::Intrinsic::SysBufSplitMut
                        )
                    )
                {
                    let xs_region = values
                        .iter()
                        .find(|(pos, _, _)| *pos == 0)
                        .and_then(|(_, _, xs)| xs.roots.first().map(|r| r.alloc_region))
                        .unwrap_or(ctx.active_region);
                    arg_ctx.split_slice_region = Some(xs_region);
                } else if parameter.is_some_and(|p| {
                    Self::param_detach_kind(&p.ty) == Some(DetachParamKind::Detach)
                }) {
                    arg_ctx.arena_stack.clear();
                    arg_ctx.active_region = AllocRegion::StaticOrGc;
                } else if parameter.is_some_and(|p| p.mode == Mode::New) {
                    arg_ctx.expected = Mode::New;
                }
                self.closure(&arg_ctx, ledger, arg.value, true)
            } else if refining_assert && position == 0 {
                self.expr_with_truth(ctx, ledger, arg.value, Some(true))
            } else {
                self.expr(ctx, ledger, arg.value)
            };
            let inferred = parameter.is_some_and(lang_ty::Parameter::is_via_like);
            let mode = if inferred {
                let mode = match arg.mode {
                    Mode::Plain if value.requires_new => Mode::New,
                    Mode::Plain
                        if (meta.syntax.is_some_and(|fun| fun.body.is_some())
                            || (meta.primitive && meta.name != "derive")
                            || meta.is_constructor
                            || meta
                                .id
                                .is_some_and(|id| self.imports.functions.contains_key(&id))
                            || meta.has_via_closures
                            || meta.all_aliases_known
                            || meta.indirect_template)
                            && Self::forwards_via(ctx, &value) =>
                    {
                        Mode::Via
                    }
                    Mode::Plain
                        if meta.indirect_template
                            && !value.roots.is_empty()
                            && value.roots.iter().all(|root| root.inherits_mode) =>
                    {
                        Mode::Via
                    }
                    mode => mode,
                };
                if mode != Mode::Via {
                    choices.push((
                        index,
                        Input::from_mode(mode).unwrap_or(Input::Plain),
                        node.span,
                    ));
                }
                mode
            } else {
                parameter.map_or(arg.mode, |p| p.mode)
            };
            let was_fresh = value.requires_new;
            let was_shared = ledger.snapshot(&value).roots.iter().any(|root| {
                root.mode == Access::Shared
                    || ledger.slots.values().any(|slot| {
                        slot.mode == Mode::Shared
                            && slot
                                .value
                                .roots
                                .iter()
                                .any(|sroot| sroot.region.overlaps(&root.region))
                    })
            });
            let mut value = self.prepare_argument(ctx, ledger, arg, value, node.span, mode);
            // Packing preserves inspection in the payload; passing a must-consume value
            // by value (plain/new/via) consumes its linear binding (constructors mint a new
            // LinearOccurrence on the constructed composite in expr.rs).
            let arg_is_linear = self.program.is_must_consume(self.ty(node.span));
            if arg_is_linear
                && !matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared)
                && !(meta.primitive && matches!(meta.name, "len" | "repr"))
            {
                if position + 1 < args.len() {
                    // An early exit from a later input still owns this value.
                    // Keep its original occurrence (and any defer? guard)
                    // live, but forbid using it again in a later argument.
                    ctx.reserved_inputs.extend(value.all_linear());
                    handoffs.push(values.len());
                } else {
                    self.consume_linear(ctx, ledger, &mut value);
                }
            }
            if !meta.is_constructor {
                let callee_scope = meta.def.map_or_else(|| self.hir_scope(ctx), |d| d.scope);
                if parameter.is_some_and(|p| {
                    crate::check::results::carries_result(self.program, callee_scope, &p.ty)
                }) {
                    // The callee cannot inspect an input if another input
                    // exits before invocation.
                    inspections.push(values.len());
                } else if !value.results().is_empty()
                    && !meta.id.is_some_and(|id| {
                        matches!(
                            self.program.hir.intrinsic(id),
                            Some(
                                lang_hir::Intrinsic::Len
                                    | lang_hir::Intrinsic::MapEntries
                                    | lang_hir::Intrinsic::SetToArray
                            )
                        )
                    })
                {
                    self.discard(ledger, &value);
                }
            }
            if parameter.is_some_and(|p| p.is_meta) && !ctx.probing_defer {
                ledger.inspect(&value);
            }
            for (_, _, previous) in &values {
                self.check_live(
                    ctx,
                    ledger,
                    previous,
                    node.span,
                    "argument handoff ended an earlier argument path",
                );
            }
            values.push((index, mode, value));
            value_spans.push(node.span);
            arg_fresh.push(was_fresh);
            arg_was_shared.push(was_shared);
        }
        ctx.reserved_inputs.truncate(reserved);
        for index in inspections {
            if let Some((_, _, value)) = values.get(index) {
                ledger.inspect(value);
            }
        }
        for index in handoffs {
            if let Some((_, _, value)) = values.get_mut(index) {
                self.consume_linear(ctx, ledger, value);
            }
        }
        EvaluatedCallArgs {
            values,
            value_spans,
            arg_fresh,
            arg_was_shared,
            choices,
        }
    }

    fn ty_may_perform_unhandled_effect(
        &self,
        ty: &lang_ty::Ty,
        has_unhandled: &impl Fn(&str) -> bool,
        seen: &mut BTreeSet<lang_hir::DefinitionId>,
    ) -> bool {
        match ty.base_ty() {
            lang_ty::Ty::Unknown | lang_ty::Ty::Infer(_) => true,
            lang_ty::Ty::Callable(cb) => {
                cb.open_effects
                    || !cb.effect_vars.is_empty()
                    || cb.effects.iter().any(|eff| has_unhandled(eff))
                    || cb
                        .parameters
                        .iter()
                        .any(|p| self.ty_may_perform_unhandled_effect(&p.ty, has_unhandled, seen))
            }
            lang_ty::Ty::Array(m) => {
                self.ty_may_perform_unhandled_effect(&m.ty, has_unhandled, seen)
            }
            lang_ty::Ty::Map(k, v) => {
                self.ty_may_perform_unhandled_effect(k, has_unhandled, seen)
                    || self.ty_may_perform_unhandled_effect(&v.ty, has_unhandled, seen)
            }
            lang_ty::Ty::Set(e) => self.ty_may_perform_unhandled_effect(e, has_unhandled, seen),
            lang_ty::Ty::Tuple(items) => items
                .iter()
                .any(|m| self.ty_may_perform_unhandled_effect(&m.ty, has_unhandled, seen)),
            lang_ty::Ty::Record(fields, _) => fields
                .values()
                .any(|m| self.ty_may_perform_unhandled_effect(&m.ty, has_unhandled, seen)),
            lang_ty::Ty::Domain(items) => items
                .iter()
                .any(|t| self.ty_may_perform_unhandled_effect(t, has_unhandled, seen)),
            lang_ty::Ty::Adt(adt) => {
                if !seen.insert(adt.definition) {
                    return false;
                }
                adt.arguments.iter().any(|arg| match arg {
                    lang_ty::GenericValue::Type(t) => {
                        self.ty_may_perform_unhandled_effect(t, has_unhandled, seen)
                    }
                    lang_ty::GenericValue::Effects(row) => {
                        row.open
                            || !row.vars.is_empty()
                            || row.concrete.iter().any(|eff| has_unhandled(eff))
                    }
                    _ => false,
                })
            }
            _ => false,
        }
    }

    fn check_unhandled_effect_downgrades(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        info: DowngradeCheckCtx<'_>,
    ) {
        let DowngradeCheckCtx {
            sig,
            target,
            id,
            callee_expr,
            values,
            value_spans,
            arg_was_shared,
            span,
        } = info;
        let has_unhandled = |eff: &str| {
            eff != "io"
                && self
                    .effect_operations(eff)
                    .iter()
                    .any(|op| !ctx.handlers.contains_key(op))
        };
        let open_cb_param_has_unhandled_effect = sig.is_some_and(|sig| {
            sig.parameters.iter().enumerate().any(|(param_idx, p)| {
                if !p.ty.contains_any_open_effect_callable() {
                    return false;
                }
                let matched: Vec<_> = values
                    .iter()
                    .zip(value_spans)
                    .filter(|((idx, _, _), _)| *idx == param_idx)
                    .collect();
                if matched.is_empty() {
                    return true;
                }
                matched.into_iter().any(|((_, _, arg_datum), &arg_span)| {
                    arg_datum
                        .latent_effects
                        .iter()
                        .any(|eff| has_unhandled(eff))
                        || arg_datum.latent_operations.iter().any(|(op_id, eff)| {
                            !ctx.handlers.contains_key(&crate::check::Operation {
                                id: *op_id,
                                effect: eff.clone(),
                            })
                        })
                        || self.ty_may_perform_unhandled_effect(
                            self.ty(arg_span),
                            &has_unhandled,
                            &mut BTreeSet::new(),
                        )
                })
            })
        });
        let may_perform_unhandled_effect = sig.is_some_and(|sig| {
            sig.open_effects
                || !sig.effect_vars.is_empty()
                || sig.effects.iter().any(|eff| has_unhandled(eff))
        }) || open_cb_param_has_unhandled_effect
            || self
                .program
                .effects
                .effect_applications
                .get(&span)
                .is_some_and(|effects| effects.iter().any(|eff| has_unhandled(eff)))
            || self
                .program
                .effects
                .effect_var_applications
                .get(&span)
                .is_some_and(|vars| !vars.is_empty())
            || target.is_some_and(|t| {
                t.latent_effects.iter().any(|eff| has_unhandled(eff))
                    || t.latent_operations.iter().any(|(op_id, eff)| {
                        !ctx.handlers.contains_key(&crate::check::Operation {
                            id: *op_id,
                            effect: eff.clone(),
                        })
                    })
            })
            || id.is_some_and(|id| {
                if let Expr::Path(path) = callee_expr
                    && let Some(op) = self.operation(id, path.span)
                {
                    !ctx.handlers.contains_key(&op)
                } else {
                    false
                }
            });
        if may_perform_unhandled_effect && ctx.reachable && !ctx.probing_defer {
            for (((_, mode, value), &argument_span), &was_shared) in
                values.iter().zip(value_spans).zip(arg_was_shared)
            {
                if matches!(mode, Mode::Mut | Mode::Ref) {
                    let code = if *mode == Mode::Mut {
                        Code::E0523
                    } else {
                        Code::E0524
                    };
                    if was_shared || value.roots.iter().any(|root| root.mode == Access::Shared) {
                        self.error(
                            code,
                            argument_span,
                            "shared writable source cannot downgrade to mut/ref across an unhandled effect or open @..",
                        );
                    }
                    self.record_non_shared_downgrade(ctx, value, code, Vec::new(), argument_span);
                }
            }
            for (kind, held_mode, held, held_span) in &ledger.holds {
                if matches!(held_mode, Mode::Mut | Mode::Ref) {
                    let code = if *held_mode == Mode::Mut {
                        Code::E0523
                    } else {
                        Code::E0524
                    };
                    if held.roots.iter().any(|root| root.mode == Access::Shared) {
                        let mut diag = Diagnostic::error(
                            code,
                            span,
                            "shared writable source cannot downgrade to mut/ref across an unhandled effect or open @..",
                        );
                        if *held_span != span {
                            let label = match kind {
                                HoldKind::Handler => "handler hold starts here",
                                HoldKind::Iteration => "iteration hold starts here",
                            };
                            diag = diag.with_label(*held_span, label);
                        }
                        self.error_diag(diag);
                    }
                    self.record_non_shared_downgrade(ctx, held, code, Vec::new(), span);
                }
            }
        }
    }

    pub(super) fn record_non_shared_downgrade(
        &mut self,
        ctx: &Context,
        value: &Datum,
        code: Code,
        conditions: Vec<(Fact, bool)>,
        span: Span,
    ) {
        let mut by_owner = BTreeMap::<Span, BTreeSet<_>>::new();
        for root in &value.roots {
            let expr = root.forwarded_mode().or_else(|| {
                (root.region.selection.is_empty() && ctx.via.contains(&root.region.source))
                    .then(|| crate::ModeExpression::Axis(Region::root(root.region.source)))
            });
            if let Some(expr) = expr {
                let owner = root.entry_callable().unwrap_or(ctx.owner);
                by_owner.entry(owner).or_default().insert(expr);
            }
        }
        for (owner, expressions) in by_owner {
            self.mode_constraints.push(super::super::domains::ModeConstraint {
                owner,
                conditions: conditions.clone(),
                test: super::super::domains::ModeTest::NonShared(expressions, code),
                span,
                message: "shared writable source cannot downgrade to mut/ref across an unhandled effect or open @..",
                secondary: None,
                help: None,
            });
        }
    }

    fn check_argument_authority_conflicts(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        values: &[(usize, Mode, Datum)],
        value_spans: &[Span],
    ) {
        for (i, ((_, mode, value), &argument_span)) in values.iter().zip(value_spans).enumerate() {
            for (conflict, kind, held_span) in ledger.hold_conflicts_with_kind(value, *mode) {
                match kind {
                    HoldKind::Iteration if matches!(mode, Mode::Mut | Mode::Shared) => {
                        let mut diag = Diagnostic::error(
                            Code::E0537,
                            argument_span,
                            "collection mutation overlaps an active iteration",
                        );
                        if held_span != argument_span {
                            diag = diag.with_label(
                                held_span,
                                "iteration over this collection starts here",
                            );
                        }
                        self.error_diag(diag);
                    }
                    HoldKind::Iteration => {
                        self.check_conflict(
                            ctx,
                            conflict,
                            None,
                            argument_span,
                            "argument authority overlaps an active iteration",
                        );
                    }
                    HoldKind::Handler => {
                        self.check_conflict_with_guidance(
                            ctx,
                            conflict,
                            None,
                            argument_span,
                            "argument authority overlaps an active handler hold",
                            Some((held_span, "active handler hold starts here")),
                            Some("narrow the `with` handler to a smaller block so it does not overlap this access"),
                        );
                    }
                }
            }
            for (prev_idx, (_, previous_mode, previous)) in values.iter().take(i).enumerate() {
                let prev_span = value_spans.get(prev_idx).copied();
                let strictly_exclusive_mut = |datum: &Datum| {
                    !datum.roots.is_empty()
                        && datum.roots.iter().all(|o| {
                            o.mode == Access::Mut
                                && !o.has_shared_boundary()
                                && o.forwarded_mode().is_none()
                        })
                };
                let skip_region = *mode == Mode::Mut
                    && *previous_mode == Mode::Mut
                    && prev_span.is_some_and(|ps| {
                        self.program
                            .proofs
                            .disjoint_index_pairs
                            .contains(&(argument_span, ps))
                    })
                    && strictly_exclusive_mut(value)
                    && strictly_exclusive_mut(previous);
                for conflict in super::super::super::flow::conflicts_with_disjoint_region(
                    value,
                    *mode,
                    previous,
                    *previous_mode,
                    skip_region,
                ) {
                    self.check_conflict(
                        ctx,
                        conflict,
                        None,
                        argument_span,
                        "argument source overlaps incompatible live authority",
                    );
                }
                for (closure_arg, other_mode, other_arg) in
                    [(value, *previous_mode, previous), (previous, *mode, value)]
                {
                    for (&owner, captures) in &closure_arg.invocations {
                        for &source in captures.keys() {
                            let Some(slot) = ledger.slots.get(&source) else {
                                continue;
                            };
                            let captured = ledger.snapshot(&slot.value);
                            if !captured.writers() {
                                continue;
                            }
                            let writable = if captured
                                .roots
                                .iter()
                                .all(|root| root.mode == Access::Shared)
                            {
                                Mode::Shared
                            } else {
                                Mode::Mut
                            };
                            for conflict in conflicts(other_arg, other_mode, &captured, writable) {
                                self.check_conflict(
                                    ctx,
                                    conflict,
                                    Some((
                                        Fact {
                                            owner,
                                            obligation: Obligation::Write(source),
                                        },
                                        true,
                                    )),
                                    argument_span,
                                    "argument source overlaps incompatible live authority",
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// Handles element insertion semantics for `Array::push`, `Array::insert`, and `Map::replace`.
    /// Returns `true` when the call is completely handled (`Array::push`).
    fn dispatch_primitive_insertion(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        (module, name): (Option<&str>, &str),
        (values, value_spans): (&[(usize, Mode, Datum)], &[Span]),
        span: Span,
    ) -> bool {
        let inserted = match (module, name) {
            (Some("Array"), "push") => Some(1),
            (Some("Array"), "insert") | (Some("Map"), "replace") => Some(2),
            _ => None,
        };
        let Some(inserted) = inserted else {
            return false;
        };
        let Some(((.., mode, value), &value_span)) = values
            .iter()
            .zip(value_spans)
            .find(|((index, _, _), _)| *index == inserted)
        else {
            return false;
        };
        self.check_stored_views(value, *mode == Mode::Ref, value_span);
        let Some(((.., target), &target_span)) = values
            .iter()
            .zip(value_spans)
            .find(|((index, ..), _)| *index == 0)
        else {
            return false;
        };
        self.check_draft_insertion(ctx, ledger, target, value, value_span);
        self.check_collection_growth(ctx, target, span);
        if self.program.is_must_consume(self.ty(value_span)) {
            for decl in target.root_dependencies().collect::<BTreeSet<_>>() {
                if let Some(slot) = ledger.slots.get(&decl).cloned()
                    && (!ctx.formals.contains(&Some(decl))
                        || !matches!(slot.mode, Mode::Mut | Mode::Ref))
                    && slot
                        .value
                        .all_linear()
                        .iter()
                        .all(|occ| ledger.linear_consumed.contains(occ))
                {
                    let mut updated = slot.value;
                    ledger.record_linear(&mut updated, target_span, true);
                    if let Some(slot_mut) = ledger.slots.get_mut(&decl) {
                        slot_mut.value = updated;
                    }
                }
            }
        }
        let is_array_push = module == Some("Array") && name == "push";
        if is_array_push {
            self.mutate(ctx, ledger, target, span);
        }
        if ctx.reachable
            && let Some(member) = self.schema_member(self.ty(target_span), &Coordinate::Dynamic)
            && !self.program.is_must_consume(&member.ty)
        {
            let coordinate = if is_array_push {
                ledger.append_coordinate(target, true)
            } else {
                Coordinate::Dynamic
            };
            let place = target.slot_projection(coordinate);
            let mut stored = value.clone();
            if *mode == Mode::Shared {
                for root in &mut stored.roots {
                    root.explicit_share = true;
                }
            }
            if member.mode.mode == Mode::Mut && *mode == Mode::New {
                stored.requires_new = true;
            }
            self.store_member((ctx, ledger), &place, stored, member.mode.mode, value_span);
        }
        is_array_push
    }

    fn dispatch_known_aliases(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        info: KnownAliasCall<'_>,
    ) -> Datum {
        let KnownAliasCall {
            sig,
            receiver,
            receiver_span,
            aliases,
            closures,
            values,
            value_spans,
            carries_callable,
            span,
        } = info;
        let before = ledger.clone();
        let mut alternatives = Vec::new();
        let mut outputs = Vec::new();
        for (&instance, &(id, fun)) in aliases {
            let mut after = before.clone();
            let actual = self
                .program
                .callables
                .get(&id)
                .map(|signature| signature.as_ref());
            let saved = ctx.alias_instance;
            if self.program.has_generic_arguments(instance) {
                ctx.alias_instance = Some(crate::check::AliasInstance {
                    invocation: span,
                    value: instance,
                    receiver: receiver_span,
                });
            }
            let mut result = self.named_call(
                ctx,
                &mut after,
                fun,
                actual,
                (values, value_spans),
                (span, &[]),
            );
            ctx.alias_instance = saved;
            if !after.no_continuation {
                if sig.is_some_and(|signature| signature.result_mode == Mode::Plain)
                    && fun.signature.result_mode == Mode::New
                {
                    if carries_callable {
                        self.freeze_value(ctx, &after, &mut result, span);
                    } else {
                        result = self.snapshot_value(span);
                    }
                }
                outputs.push(result);
                alternatives.push(after);
            }
        }
        if !closures.is_empty() {
            let entry = CallEntry {
                arguments: values,
                spans: value_spans,
                ledger: &before,
                span,
                invocation: &[],
                environment: None,
            };
            let mut receiver = receiver.clone();
            receiver
                .roots
                .retain(|root| Self::known_closure(closures, root).is_some());
            let after = self
                .closure_storage(ctx, closures, &receiver, &entry, false)
                .unwrap_or_else(|| before.clone());
            let observed = before.with_storage_samples(&after);
            let entry = CallEntry {
                ledger: &observed,
                ..entry
            };
            let mut result = self
                .callback_return(&receiver, &entry)
                .unwrap_or_else(|| self.snapshot_value(span));
            if sig.is_some_and(|signature| signature.result_mode == Mode::Plain)
                && result.requires_new
            {
                if carries_callable {
                    self.freeze_value(ctx, &before, &mut result, span);
                } else {
                    result = self.snapshot_value(span);
                }
            }
            outputs.push(result);
            alternatives.push(after);
        }
        ledger.merge(&before, &alternatives);
        outputs
            .into_iter()
            .reduce(Datum::joined)
            .unwrap_or_default()
    }

    fn resolve_indirect_call_return(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        info: IndirectCallReturn<'_>,
    ) -> Datum {
        let IndirectCallReturn {
            sig,
            target,
            closures,
            values,
            value_spans,
            has_via_closures,
            all_closures_known,
            carries_callable,
            span,
        } = info;
        let before_updates = if let Some(receiver) = &target {
            self.closure_storage(
                ctx,
                closures,
                receiver,
                &CallEntry {
                    arguments: &values,
                    spans: &value_spans,
                    ledger,
                    span,
                    invocation: &[],
                    environment: None,
                },
                sig.is_some_and(|signature| {
                    signature.open_state
                        || signature.has_shared_param()
                        || signature.has_writable_up()
                        || signature
                            .parameters
                            .iter()
                            .any(|p| matches!(p.mode, Mode::Mut | Mode::Shared))
                }) || receiver
                    .roots
                    .iter()
                    .any(|root| root.storage_read.is_some()),
            )
        } else {
            None
        }
        .map(|after| {
            std::mem::replace(ledger, after)
                .with_storage_samples(ledger)
                .into_owned()
        });
        if (has_via_closures || carries_callable)
            && all_closures_known
            && let Some(target) = &target
        {
            let entry = CallEntry {
                arguments: &values,
                spans: &value_spans,
                ledger: before_updates.as_ref().unwrap_or(ledger),
                span,
                invocation: &[],
                environment: None,
            };
            if let Some(result) = self.callback_return(target, &entry) {
                return result;
            }
        }
        if let Some(sig) = sig {
            for (_, mode, value) in &values {
                if matches!(mode, Mode::Mut | Mode::Shared) {
                    self.mutate(ctx, ledger, value, span);
                }
                if *mode == Mode::Shared {
                    ledger.mark_retained(value);
                }
            }
            if (sig.result_mode == Mode::Via || carries_callable)
                && let Some(receiver) = target
                && !receiver.roots.is_empty()
                && !self.program.is_value(self.ty(span))
            {
                let entry = CallEntry {
                    arguments: &values,
                    spans: &value_spans,
                    ledger: before_updates.as_ref().unwrap_or(ledger),
                    span,
                    invocation: &[],
                    environment: None,
                };
                if let Some(result) = self.callback_return(&receiver, &entry) {
                    return result;
                }
                let mut result = self.defer_callback_result(
                    CallbackResult {
                        receiver,
                        arguments: values,
                        spans: value_spans,
                        site: vec![InvocationSite { span, ordinal: 0 }],
                        ordinal: 0,
                    },
                    span,
                );
                match sig.result_mode {
                    Mode::Plain => result.freeze(),
                    Mode::New => {
                        for root in &mut result.roots {
                            root.mode = Access::Mut;
                            root.new = true;
                            root.opaque_new = true;
                        }
                        result.requires_new = true;
                    }
                    Mode::Ref => {
                        for root in &mut result.roots {
                            root.fix_mode(root.mode.project(Access::Ref));
                        }
                    }
                    Mode::Shared => {
                        for root in &mut result.roots {
                            root.fix_mode(Access::Shared);
                        }
                    }
                    _ => {}
                }
                if sig.has_env() {
                    result.live_callable_state = true;
                }
                return result;
            }
            if sig.result_mode == Mode::New {
                let mut result = Datum::opaque_new(span);
                if sig.has_env() && !self.program.is_value(self.ty(span)) {
                    result.live_callable_state = true;
                }
                return result;
            }
            if sig.has_env() && !self.program.is_value(self.ty(span)) {
                let mut result = self.snapshot_value(span);
                result.live_callable_state = true;
                return result;
            }
        }
        self.snapshot_value(span)
    }

    pub(in crate::check) fn tail_jump(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        target: &lang_syntax::syntax::Path,
        args: &[Argument],
        span: Span,
    ) {
        let id = self.definition(target.span);
        let def = id.map(|id| self.program.hir.definition(id));
        let name = def.map_or("", |def| def.name.value.as_str());
        let sig = id.and_then(|id| self.program.callables.get(&id).map(|s| s.as_ref()));
        let syntax = id.and_then(|id| self.function_syntax(id));
        let EvaluatedCallArgs {
            mut values,
            value_spans,
            arg_fresh: _,
            arg_was_shared: _,
            choices,
        } = self.evaluate_call_arguments(
            ctx,
            ledger,
            &CallTargetMeta {
                id,
                def,
                name,
                primitive: false,
                sig,
                syntax,
                has_via_closures: false,
                all_aliases_known: false,
                indirect_template: false,
                is_constructor: false,
            },
            args,
            false,
            span,
        );
        for (_, _, value) in &mut values {
            *value = ledger.snapshot(value);
        }
        self.check_capture_overlap(
            ctx,
            syntax,
            None,
            &CallEntry {
                arguments: &values,
                spans: &value_spans,
                ledger,
                span,
                invocation: &[],
                environment: None,
            },
        );
        self.check_argument_authority_conflicts(ctx, ledger, &values, &value_spans);
        if let Some(sig) = sig {
            self.check_detach_call_arguments(ctx, ledger, sig, &values, &value_spans, span);
        }
        if !choices.is_empty()
            && let Some(callee) = id
        {
            self.mode_uses.push(ModeUse {
                span,
                callee,
                choices,
            });
        }
        let prior_slots = ctx.caller_slots.clone();
        if ctx.reachable {
            let mut outer_sources: BTreeSet<Span> = prior_slots.clone();
            for formal in ctx.formals.iter().flatten() {
                outer_sources.insert(*formal);
            }
            for (decl, slot) in &ledger.slots {
                if prior_slots.contains(decl) || ctx.formals.contains(&Some(*decl)) {
                    for origin in slot.value.origins() {
                        outer_sources.insert(origin.region.source);
                    }
                }
            }
            for ((_, mode, val), &arg_span) in values.iter().zip(&value_spans) {
                if matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared | Mode::Via) {
                    let borrows_local = val.origins().any(|origin| {
                        origin.mode != Access::Immutable
                            && !outer_sources.contains(&origin.region.source)
                    });
                    if borrows_local {
                        self.error(
                            Code::E0604,
                            arg_span,
                            "tail-jump argument cannot reference a local binding from the exiting function frame",
                        );
                    }
                }
            }
            {
                let arg_refs: Vec<&Datum> = values.iter().map(|(_, _, v)| v).collect();
                self.run_defers_with_escaping(ctx, ledger, 0, &arg_refs);
            }
            for ((_, _, v), &arg_span) in values.iter().zip(&value_spans) {
                self.check_live(
                    ctx,
                    ledger,
                    v,
                    arg_span,
                    "tail-jump argument was consumed by defer",
                );
            }
            ledger.holds.clear();
            for (_, _, v) in &mut values {
                self.try_promote_exit_new(ctx, ledger, v, &prior_slots, 0, true);
            }
            let ret_val = if let Some(fun) = syntax {
                self.named_call(ctx, ledger, fun, sig, (&values, &value_spans), (span, &[]))
            } else {
                Datum::default()
            };
            if ctx.reachable {
                self.record_via_callable_coercion(ctx, span, &ret_val);
                self.returned(ctx, ledger, ret_val, span);
                self.check_results(ledger, &BTreeSet::new());
                self.check_linear(ledger, &BTreeSet::new());
            }
        }
        ledger.no_continuation = true;
    }
}

struct CallTargetMeta<'a> {
    id: Option<DefinitionId>,
    def: Option<&'a lang_hir::Definition>,
    name: &'a str,
    primitive: bool,
    sig: Option<&'a Callable>,
    syntax: Option<&'a Function>,
    has_via_closures: bool,
    all_aliases_known: bool,
    indirect_template: bool,
    is_constructor: bool,
}

struct EvaluatedCallArgs {
    values: Vec<(usize, Mode, Datum)>,
    value_spans: Vec<Span>,
    arg_fresh: Vec<bool>,
    arg_was_shared: Vec<bool>,
    choices: Vec<(usize, Input, Span)>,
}

impl EvaluatedCallArgs {
    fn project_jobs(
        &mut self,
        program: &lang_ty::TypedProgram,
        file: lang_source::span::FileId,
        ledger: &Ledger,
        plan: &lang_ty::JoinCall,
    ) {
        let Some((_, _, input)) = self.values.pop() else {
            return;
        };
        let ast = &program.hir.file(file).ast;
        let site = ast.expr(plan.input).span;
        let shared = self.arg_was_shared.pop().unwrap_or(false);
        self.arg_fresh.clear();
        self.value_spans.clear();
        let count = plan
            .origins
            .as_ref()
            .map_or(plan.branches.parameters.len(), Vec::len);
        for index in 0..count {
            let pos = if plan.shape == lang_ty::JoinShape::Array {
                0
            } else {
                index
            };
            let value = ledger.project(
                &input,
                super::join_coordinate(plan, index),
                Access::Immutable,
            );
            let span = plan
                .origins
                .as_ref()
                .and_then(|items| items.get(index))
                .map_or(site, |&expr| ast.expr(expr).span);
            self.arg_fresh.push(value.requires_new);
            self.arg_was_shared.push(shared);
            self.value_spans.push(span);
            self.values.push((pos, Mode::Plain, value));
        }
    }
}
