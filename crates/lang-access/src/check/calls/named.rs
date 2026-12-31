use super::*;

pub(super) struct OpenCallbackArg<'a> {
    pub(super) formal_ty: &'a Ty,
    pub(super) arg_ty: &'a Ty,
    pub(super) value: &'a Datum,
    pub(super) arg_span: Span,
    pub(super) invocation: Option<&'a Fact>,
    pub(super) charge: bool,
}

pub(super) enum RowSource<'a> {
    Local(Span),
    Imported(Span, &'a crate::Summary),
    Signature { indirect: bool, direct_only: bool },
}

impl<'program> Analyzer<'program> {
    pub(super) fn callback_parameter(
        &self,
        site: Span,
        name: Span,
        index: usize,
        signature: Option<&Callable>,
    ) -> Option<Ty> {
        self.definition(name)
            .and_then(|id| self.program.effects.callback_types.get(&(site, id, index)))
            .or_else(|| signature?.parameters.get(index).map(|p| &p.ty))
            .cloned()
    }

    pub(super) fn charge_open_callback_arg(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        arg: OpenCallbackArg<'_>,
    ) -> bool {
        let OpenCallbackArg {
            formal_ty,
            arg_ty,
            value,
            arg_span,
            invocation,
            charge,
        } = arg;
        match formal_ty {
            Ty::Callable(formal_cb) if formal_cb.open_effects => {
                let formal_covered: &[String] = formal_cb.effects.as_slice();
                let formal_direct_only =
                    formal_cb.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl);
                if formal_direct_only
                    && self.has_unhandled_ctl_filtered(ctx, value, arg_ty, formal_covered)
                {
                    self.error(
                        Code::E0616,
                        arg_span,
                        "callable using unhandled ctl effect cannot be passed to a '@no(ctl)' parameter",
                    );
                }
                if !charge {
                    return false;
                }
                self.charge_latent_effects_filtered_if(
                    ctx,
                    ledger,
                    value,
                    formal_covered,
                    arg_span,
                    invocation,
                );
                if let Ty::Callable(actual) = arg_ty {
                    for effect in &actual.effects {
                        if formal_covered
                            .iter()
                            .any(|cov| self.program.effect_covers(cov, effect))
                        {
                            continue;
                        }
                        self.use_effect(
                            ctx,
                            ledger,
                            Obligation::Effect(effect.clone()),
                            arg_span,
                            invocation.cloned(),
                        );
                    }
                    let actual_direct =
                        actual.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl);
                    for &var in &actual.effect_vars {
                        self.use_row_if(
                            ctx,
                            ledger,
                            Some(var),
                            actual_direct,
                            arg_span,
                            invocation.cloned(),
                        );
                    }
                    if actual.open_effects {
                        self.use_row_if(
                            ctx,
                            ledger,
                            None,
                            actual_direct,
                            arg_span,
                            invocation.cloned(),
                        );
                    }
                }
                let is_covered = |eff: &str| {
                    formal_covered
                        .iter()
                        .any(|cov| self.program.effect_covers(cov, eff))
                };
                value.latent_open_effect
                    || value.latent_direct_open_effect
                    || !value.latent_effect_vars.is_empty()
                    || !value.latent_direct_effect_vars.is_empty()
                    || value.latent_effects.iter().any(|eff| {
                        eff != "io"
                            && !is_covered(eff)
                            && self
                                .effect_operations(eff)
                                .iter()
                                .any(|op| !ctx.handlers.contains_key(op))
                    })
                    || value.latent_operations.iter().any(|(op_id, eff)| {
                        !is_covered(eff)
                            && !ctx.handlers.contains_key(&crate::check::Operation {
                                id: *op_id,
                                effect: eff.clone(),
                            })
                    })
                    || matches!(arg_ty, Ty::Callable(actual) if actual.open_effects
                    || !actual.effect_vars.is_empty()
                    || actual.effects.iter().any(|eff| {
                        eff != "io"
                            && !is_covered(eff)
                            && self
                                .effect_operations(eff)
                                .iter()
                                .any(|op| !ctx.handlers.contains_key(op))
                    }))
            }
            Ty::Array(fm) if fm.ty.contains_any_open_effect_callable() => {
                let elem_ty = match arg_ty {
                    Ty::Array(am) => &am.ty,
                    _ => &Ty::Unknown,
                };
                let mut unhandled = false;
                if value.members.is_empty() {
                    unhandled |= self.charge_open_callback_arg(
                        ctx,
                        ledger,
                        OpenCallbackArg {
                            formal_ty: &fm.ty,
                            arg_ty: elem_ty,
                            value,
                            arg_span,
                            invocation,
                            charge,
                        },
                    );
                } else {
                    for member in value.members.values() {
                        unhandled |= self.charge_open_callback_arg(
                            ctx,
                            ledger,
                            OpenCallbackArg {
                                formal_ty: &fm.ty,
                                arg_ty: elem_ty,
                                value: member,
                                arg_span,
                                invocation,
                                charge,
                            },
                        );
                    }
                }
                unhandled
            }
            Ty::Map(_, fv) if fv.ty.contains_any_open_effect_callable() => {
                let val_ty = match arg_ty {
                    Ty::Map(_, av) => &av.ty,
                    _ => &Ty::Unknown,
                };
                let mut unhandled = false;
                if value.members.is_empty() {
                    unhandled |= self.charge_open_callback_arg(
                        ctx,
                        ledger,
                        OpenCallbackArg {
                            formal_ty: &fv.ty,
                            arg_ty: val_ty,
                            value,
                            arg_span,
                            invocation,
                            charge,
                        },
                    );
                } else {
                    for member in value.members.values() {
                        unhandled |= self.charge_open_callback_arg(
                            ctx,
                            ledger,
                            OpenCallbackArg {
                                formal_ty: &fv.ty,
                                arg_ty: val_ty,
                                value: member,
                                arg_span,
                                invocation,
                                charge,
                            },
                        );
                    }
                }
                unhandled
            }
            Ty::Tuple(fs) => {
                let mut unhandled = false;
                for (i, fm) in fs.iter().enumerate() {
                    if !fm.ty.contains_any_open_effect_callable() {
                        continue;
                    }
                    let elem_ty = match arg_ty {
                        Ty::Tuple(as_) => as_.get(i).map_or(&Ty::Unknown, |m| &m.ty),
                        _ => &Ty::Unknown,
                    };
                    let coord = Coordinate::Index(i.to_string());
                    let target_val = value.members.get(&coord).unwrap_or(value);
                    unhandled |= self.charge_open_callback_arg(
                        ctx,
                        ledger,
                        OpenCallbackArg {
                            formal_ty: &fm.ty,
                            arg_ty: elem_ty,
                            value: target_val,
                            arg_span,
                            invocation,
                            charge,
                        },
                    );
                }
                unhandled
            }
            Ty::Record(ff, _) => {
                let mut unhandled = false;
                for (k, fm) in ff {
                    if !fm.ty.contains_any_open_effect_callable() {
                        continue;
                    }
                    let field_ty = match arg_ty {
                        Ty::Record(af, _) => af.get(k).map_or(&Ty::Unknown, |m| &m.ty),
                        _ => &Ty::Unknown,
                    };
                    let coord = Coordinate::Field(k.clone());
                    let target_val = value.members.get(&coord).unwrap_or(value);
                    unhandled |= self.charge_open_callback_arg(
                        ctx,
                        ledger,
                        OpenCallbackArg {
                            formal_ty: &fm.ty,
                            arg_ty: field_ty,
                            value: target_val,
                            arg_span,
                            invocation,
                            charge,
                        },
                    );
                }
                unhandled
            }
            Ty::Adt(fa) => {
                let mut unhandled = false;
                for (idx, fg) in fa.arguments.iter().enumerate() {
                    if let lang_ty::GenericValue::Type(ft) = fg
                        && ft.contains_any_open_effect_callable()
                    {
                        let at = match arg_ty {
                            Ty::Adt(aa) => match aa.arguments.get(idx) {
                                Some(lang_ty::GenericValue::Type(t)) => t,
                                _ => &Ty::Unknown,
                            },
                            _ => &Ty::Unknown,
                        };
                        if value.members.is_empty() {
                            unhandled |= self.charge_open_callback_arg(
                                ctx,
                                ledger,
                                OpenCallbackArg {
                                    formal_ty: ft,
                                    arg_ty: at,
                                    value,
                                    arg_span,
                                    invocation,
                                    charge,
                                },
                            );
                        } else {
                            for member in value.members.values() {
                                unhandled |= self.charge_open_callback_arg(
                                    ctx,
                                    ledger,
                                    OpenCallbackArg {
                                        formal_ty: ft,
                                        arg_ty: at,
                                        value: member,
                                        arg_span,
                                        invocation,
                                        charge,
                                    },
                                );
                            }
                        }
                    }
                }
                unhandled
            }
            _ => false,
        }
    }

    pub(super) fn named_call(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        fun: &Function,
        sig: Option<&'program Callable>,
        (values, value_spans): (&[(usize, Mode, Datum)], &[Span]),
        (span, invocation): (Span, &[InvocationSite]),
    ) -> Datum {
        if let Some(id) = self.definition(fun.name.span) {
            if !fun.generics.is_empty() && ctx.reachable && !ctx.probing_defer {
                let arg_modes: Vec<(usize, Mode)> =
                    values.iter().map(|&(idx, mode, _)| (idx, mode)).collect();
                let caller_id = self.definition(ctx.owner);
                self.generic_linear_calls
                    .push((caller_id, id, span, arg_modes));
            }
            if fun.body.is_none() {
                if let Some(export) = self.imports.functions.get(&id) {
                    return self.imported_call(
                        ctx,
                        ledger,
                        fun,
                        sig,
                        export,
                        (values, value_spans, span, invocation),
                    );
                }
                if self.program.hir.file(fun.name.span.file).is_interface()
                    && self.program.hir.operation_effect(id).is_none()
                {
                    self.error(
                        Code::E0552,
                        span,
                        "imported function has no published call summary",
                    );
                    return self.snapshot_value(span);
                }
            }
        }
        // A storage replay specializes the callback's writes at the outer
        // call site. Its effects were already checked at the invocation,
        // inside the callee's handlers and with its own effect arguments.
        if invocation.is_empty()
            && let Some(sig) = sig
        {
            self.charge_call_effects(
                ctx,
                ledger,
                sig,
                fun.body.map(|_| fun.name.span),
                false,
                span,
            );
        }
        let lexical = fun
            .signature
            .obligations
            .state
            .iter()
            .filter(|clause| clause.kind == StateKind::Environment)
            .flat_map(|clause| &clause.bindings)
            .filter_map(|(_, path)| self.declaration(path.span))
            .map(|decl| (decl, BTreeSet::from([decl])))
            .collect();
        let mut enclosing = Datum::default();
        enclosing.invocations.insert(fun.name.span, lexical);
        self.link_invocation(ctx, &enclosing);
        if ctx.in_function
            && let Some(callee_id) = self.definition(fun.name.span)
        {
            let outer_caps = self.named_outer_captures(callee_id, ledger);
            for decl in outer_caps.into_keys() {
                if ctx.caller_slots.contains(&decl) && !ctx.formals.contains(&Some(decl)) {
                    let is_draft = ledger
                        .slots
                        .get(&decl)
                        .is_some_and(|s| s.value.origins().any(|o| o.draft.is_some()));
                    if ctx.capture_modes.is_none() || is_draft {
                        self.seed(ctx, Obligation::ReadUp(decl));
                    }
                }
            }
        }
        let has_body = fun.body.is_some();
        let formals: Vec<_> = fun
            .signature
            .params
            .iter()
            .map(|param| param.name.as_ref().map(|name| name.span))
            .collect();
        if has_body {
            self.record_snapshot_call(
                ctx,
                (fun.name.span, &formals),
                (span, ledger),
                (values, value_spans),
            );
        }
        let mut before_updates = None;
        let mut modeled_stores = false;
        let mut normal_exit = true;
        if has_body && ctx.reachable && !ctx.probing_defer && ctx.in_function {
            self.call_edges.push(crate::check::CallEdge {
                caller_owner: ctx.owner,
                callee_owner: fun.name.span,
                handled_ops: ctx.handlers.keys().cloned().collect(),
            });
        }
        if has_body && ctx.reachable && !ctx.probing_defer {
            self.function(fun, ledger);
            let checked = self
                .functions
                .iter()
                .find(|checked| checked.owner == fun.name.span)
                .map(CallStorage::updates_of);
            let is_checked = checked.is_some();
            let storage = checked.or_else(|| {
                let needs_recursive_storage = !fun.is_meta
                    && sig.is_none_or(|s| {
                        s.result_mode == Mode::Via
                            || !s.state.is_empty()
                            || s.parameters
                                .iter()
                                .any(|p| p.mode != Mode::Plain || !self.program.is_value(&p.ty))
                    });
                if needs_recursive_storage {
                    self.recursive_calls.insert(fun.name.span);
                }
                self.recursive_storage.get(&fun.name.span).cloned()
            });
            if let Some(storage) = storage {
                normal_exit = (!is_checked && self.recursive_storage.is_empty())
                    || fun.is_meta
                    || storage.normal_exit;
                modeled_stores = true;
                if !storage.updates.is_empty() || storage.flow.is_some() {
                    let frozen = ledger.clone();
                    modeled_stores = self.apply_callable_storage(
                        ctx,
                        storage,
                        &CallEntry {
                            arguments: values,
                            spans: value_spans,
                            ledger: &frozen,
                            span,
                            invocation,
                            environment: Some(CallEnvironment {
                                owner: fun.name.span,
                                bindings: None,
                            }),
                        },
                        ledger,
                        false,
                    );
                    before_updates = Some(frozen.with_storage_samples(ledger).into_owned());
                }
            }
        }
        if has_body && let Some(signature) = sig {
            self.record_callable_arguments(
                ctx,
                (fun.name.span, &formals),
                signature,
                values,
                value_spans,
                (span, ledger),
            );
            for (index, axis) in member_axes(signature, &formals) {
                if let Some(((.., argument), &argument_span)) = values
                    .iter()
                    .zip(value_spans)
                    .find(|((position, ..), _)| *position == index)
                {
                    self.link_schema_argument(ctx, fun.name.span, axis, argument, argument_span);
                }
            }
        }
        for ((index, mode, value), &arg_span) in values.iter().zip(value_spans) {
            let formal = fun
                .signature
                .params
                .get(*index)
                .and_then(|param| param.name.as_ref())
                .map(|name| name.span);
            if let Some(formal) = formal.filter(|_| has_body) {
                if matches!(*mode, Mode::Mut | Mode::Shared | Mode::Via)
                    && ctx.reachable
                    && !ctx.probing_defer
                {
                    let growth_escape = value.roots.iter().any(|origin| {
                        !ctx.region_dominates(ctx.active_region, origin.alloc_region)
                            && !ctx.region_dominates_decl(ctx.active_region, origin.region.source)
                    });
                    if growth_escape {
                        self.deferred_errors.push((
                            vec![Fact {
                                owner: fun.name.span,
                                obligation: Obligation::AllocIntoMut(formal),
                            }],
                            Diagnostic::error(
                                Code::E0608,
                                span,
                                "cannot grow outer collection inside inner Arena scope without `Arena::in_region`",
                            ),
                        ));
                    }
                    if ctx.active_region == AllocRegion::CallerAlloc {
                        for origin in &value.roots {
                            if ctx.formals.contains(&Some(origin.region.source)) {
                                self.rules.push(Rule {
                                    premises: vec![Fact {
                                        owner: fun.name.span,
                                        obligation: Obligation::AllocIntoMut(formal),
                                    }],
                                    conclusion: Fact {
                                        owner: ctx.owner,
                                        obligation: Obligation::AllocIntoMut(origin.region.source),
                                    },
                                });
                            }
                        }
                    }
                }
                let invocation = Fact {
                    owner: fun.name.span,
                    obligation: Obligation::Invoke(formal),
                };
                if *mode == Mode::Via {
                    self.forward_via_input(ctx, ledger, value, (fun.name.span, formal), span);
                }
                self.link_invocation_if(ctx, value, Some(&invocation));
                let formal_param_ty =
                    self.callback_parameter(ctx.application(span), fun.name.span, *index, sig);
                if ctx.reachable
                    && !ctx.probing_defer
                    && let Some(formal_ty) = &formal_param_ty
                    && formal_ty.contains_any_open_effect_callable()
                {
                    let arg_ty = self.ty(arg_span).clone();
                    let first = self.rules.len();
                    let cb_unhandled = self.charge_open_callback_arg(
                        ctx,
                        ledger,
                        OpenCallbackArg {
                            formal_ty,
                            arg_ty: &arg_ty,
                            value,
                            arg_span,
                            invocation: Some(&invocation),
                            charge: true,
                        },
                    );
                    self.condition_range(first, span, &Default::default());
                    if cb_unhandled {
                        for ((_, other_mode, other_val), &other_span) in
                            values.iter().zip(value_spans)
                        {
                            if matches!(other_mode, Mode::Mut | Mode::Ref) {
                                let code = if *other_mode == Mode::Mut {
                                    Code::E0523
                                } else {
                                    Code::E0524
                                };
                                if other_val
                                    .roots
                                    .iter()
                                    .any(|root| root.mode == Access::Shared)
                                {
                                    self.deferred_errors.push((
                                        vec![invocation.clone()],
                                        Diagnostic::error(
                                            code,
                                            other_span,
                                            "shared writable source cannot downgrade to mut/ref across an unhandled effect or open @..",
                                        ),
                                    ));
                                }
                                self.record_non_shared_downgrade(
                                    ctx,
                                    other_val,
                                    code,
                                    vec![(invocation.clone(), true)],
                                    other_span,
                                );
                            }
                        }
                    }
                }
                if ctx.reachable && !ctx.probing_defer {
                    for source in value.root_dependencies() {
                        self.condition_at(span);
                        self.rules.push(Rule {
                            premises: vec![invocation.clone()],
                            conclusion: Fact {
                                owner: ctx.owner,
                                obligation: Obligation::Invoke(source),
                            },
                        });
                    }
                    if matches!(mode, Mode::Mut | Mode::Shared | Mode::New | Mode::Via) {
                        let existing: BTreeSet<_> = value
                            .origins()
                            .filter(|origin| {
                                origin.mode.writes()
                                    && (!origin.new
                                        || *mode == Mode::New
                                            && ctx.formals.contains(&Some(origin.region.source)))
                            })
                            .flat_map(|origin| {
                                std::iter::once(Obligation::WriteExisting(origin.region.source))
                                    .chain(origin.dependency_spans().map(Obligation::Write))
                            })
                            .collect();
                        for obligation in existing {
                            self.rules.push(Rule {
                                premises: vec![Fact {
                                    owner: fun.name.span,
                                    obligation: Obligation::WriteExisting(formal),
                                }],
                                conclusion: Fact {
                                    owner: ctx.owner,
                                    obligation,
                                },
                            });
                        }
                    }
                }
            }
            if matches!(mode, Mode::Mut | Mode::Shared | Mode::New | Mode::Via) {
                if *mode == Mode::Shared
                    && (!has_body
                        || !modeled_stores
                        || sig.is_some_and(|s| {
                            !s.effects.is_empty()
                                || s.open_effects
                                || !s.effect_vars.is_empty()
                                || !s.state.is_empty()
                                || s.open_state
                        }))
                {
                    ledger.mark_retained(value);
                }
                let origins: BTreeSet<_> = value.root_dependencies().collect();
                for source in origins {
                    if let Some(formal) = formal
                        && has_body
                        && ctx.reachable
                        && !ctx.probing_defer
                    {
                        self.rules.push(Rule {
                            premises: vec![Fact {
                                owner: fun.name.span,
                                obligation: Obligation::Write(formal),
                            }],
                            conclusion: Fact {
                                owner: ctx.owner,
                                obligation: Obligation::Write(source),
                            },
                        });
                        if matches!(mode, Mode::Shared | Mode::Via) {
                            let causes = [
                                Some(Obligation::Share(formal)),
                                (!modeled_stores).then_some(Obligation::StoreShare(formal)),
                            ];
                            for cause in causes.into_iter().flatten() {
                                for obligation in
                                    [Obligation::Retain(source), Obligation::Share(source)]
                                {
                                    self.rules.push(Rule {
                                        premises: vec![Fact {
                                            owner: fun.name.span,
                                            obligation: cause.clone(),
                                        }],
                                        conclusion: Fact {
                                            owner: ctx.owner,
                                            obligation,
                                        },
                                    });
                                }
                            }
                        }
                    } else if matches!(mode, Mode::Mut | Mode::Shared) {
                        self.seed(ctx, Obligation::Write(source));
                        let is_decl = self
                            .definition(fun.name.span)
                            .is_some_and(|def_id| self.program.hir.is_decl_fn(def_id));
                        if *mode == Mode::Shared && is_decl {
                            self.seed(ctx, Obligation::Retain(source));
                            self.seed(ctx, Obligation::Share(source));
                            if let Some(slot) = ledger.slots.get_mut(&source) {
                                for root in &mut slot.value.roots {
                                    if root.mode.writes() {
                                        root.mode = Access::Shared;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let is_decl = self
                .definition(fun.name.span)
                .is_some_and(|def_id| self.program.hir.is_decl_fn(def_id));
            if !has_body && is_decl && ctx.reachable && !ctx.probing_defer {
                let is_cb = sig
                    .and_then(|s| s.parameters.get(*index))
                    .is_some_and(|p| matches!(p.ty, Ty::Callable(_)));
                if is_cb {
                    self.link_invocation_if(ctx, value, None);
                }
            }
        }
        ledger.no_continuation |= !normal_exit;
        if fun.is_meta {
            return self.snapshot_value(span);
        }
        if matches!(
            fun.signature.result_mode,
            Mode::New | Mode::Via | Mode::Ref | Mode::Shared | Mode::Mut
        ) || crate::check::results::carries_result(
            self.program,
            self.hir_scope(ctx),
            self.program
                .propagation_inputs
                .get(&span)
                .unwrap_or_else(|| self.ty(span)),
        ) || crate::check::higher_order::carries_callable(self.program, self.ty(span))
        {
            self.function(fun, ledger);
            let entry = CallEntry {
                arguments: values,
                spans: value_spans,
                ledger: before_updates.as_ref().unwrap_or(ledger),
                span,
                invocation,
                environment: Some(CallEnvironment {
                    owner: fun.name.span,
                    bindings: None,
                }),
            };
            if let Some(mut result) = self.return_template(fun, &entry) {
                if !fun.generics.is_empty() {
                    let result_ty = self
                        .program
                        .propagation_inputs
                        .get(&span)
                        .unwrap_or_else(|| self.ty(span))
                        .clone();
                    self.prune_immutable_members(&result_ty, &mut result);
                }
                if fun.signature.result_mode == Mode::Ref && !fun.is_with {
                    result.requires_new = false;
                    result.trivially_fresh = false;
                    for member in result.members.values_mut() {
                        member.requires_new = false;
                        member.trivially_fresh = false;
                        member.transform(&mut |origin| {
                            origin.fix_mode(origin.mode.project(Access::Ref));
                            origin.new = false;
                        });
                    }
                    let has_live_member = result
                        .members
                        .values()
                        .flat_map(Datum::origins)
                        .any(|o| o.mode != Access::Immutable);
                    let all_fresh_or_immutable_roots = !result.roots.is_empty()
                        && result
                            .roots
                            .iter()
                            .all(|root| root.new || root.mode == Access::Immutable);
                    for root in &mut result.roots {
                        let next = if all_fresh_or_immutable_roots {
                            if has_live_member {
                                Access::Ref
                            } else {
                                Access::Immutable
                            }
                        } else {
                            root.mode.project(Access::Ref)
                        };
                        root.fix_mode(next);
                        root.new = false;
                    }
                } else if matches!(
                    fun.signature.result_mode,
                    Mode::Ref | Mode::Shared | Mode::Mut
                ) {
                    let access = Access::from_mode(fun.signature.result_mode);
                    result.requires_new = false;
                    result.trivially_fresh = false;
                    if result.roots.is_empty() && fun.is_with {
                        result = Datum::source_in(span, access, false, ctx.active_region);
                    }
                    for root in &mut result.roots {
                        root.fix_mode(access);
                        root.new = false;
                        if fun.is_with && matches!(access, Access::Mut | Access::Ref) {
                            root.call_scoped_access = true;
                            root.anchor_scopes.insert(ctx.scope);
                        }
                    }
                    if fun.is_with && matches!(access, Access::Mut | Access::Ref) {
                        for member in result.members.values_mut() {
                            member.requires_new = false;
                            member.trivially_fresh = false;
                            for root in &mut member.roots {
                                root.new = false;
                                root.call_scoped_access = true;
                                root.anchor_scopes.insert(ctx.scope);
                            }
                        }
                    }
                }
                self.instantiate_call_regions(ctx, fun.name.span, values, &mut result);
                return result;
            }
        }
        let sources = self.declared_sources(&fun.signature);
        let mut result = match fun.signature.result_mode {
            Mode::New => {
                let mut d = Datum::opaque_new(span);
                for root in &mut d.roots {
                    root.alloc_region = ctx.active_region;
                }
                d
            }
            Mode::Mut if fun.is_with => {
                let mut d = Datum::source_in(span, Access::Mut, false, ctx.active_region);
                d.requires_new = false;
                for root in &mut d.roots {
                    root.call_scoped_access = true;
                    root.anchor_scopes.insert(ctx.scope);
                }
                d
            }
            Mode::Ref | Mode::Shared => {
                let selected = fun
                    .signature
                    .result_sources
                    .iter()
                    .filter_map(|name| self.declaration(name.span));
                let mut result = self
                    .source_args(fun, values, selected)
                    .reduce(Datum::joined)
                    .unwrap_or_default();
                if result.roots.is_empty() && fun.is_with {
                    result = Datum::source_in(
                        span,
                        Access::from_mode(fun.signature.result_mode),
                        false,
                        ctx.active_region,
                    );
                }
                result.transform(&mut |origin| {
                    if fun.signature.result_mode == Mode::Ref && !fun.is_with {
                        origin.fix_mode(origin.mode.project(Access::Ref));
                    } else {
                        origin.fix_mode(Access::from_mode(fun.signature.result_mode));
                    }
                    origin.new = false;
                    if fun.is_with && fun.signature.result_mode == Mode::Ref {
                        origin.call_scoped_access = true;
                        origin.anchor_scopes.insert(ctx.scope);
                    }
                });
                result.requires_new = false;
                result
            }
            Mode::Via => self.inferred_forwarding(fun, values, span),
            _ => self.snapshot_value(span),
        };
        for (index, (mode, source)) in sources.into_iter().enumerate() {
            if let Some(mut value) = self
                .source_args(fun, values, std::iter::once(source))
                .next()
            {
                value.transform(&mut |origin| {
                    origin.fix_mode(mode);
                    origin.new = false;
                });
                result
                    .members
                    .insert(Coordinate::Index(index.to_string()), value);
            }
        }
        self.instantiate_call_regions(ctx, fun.name.span, values, &mut result);
        if fun
            .signature
            .obligations
            .state
            .iter()
            .any(|c| c.kind == StateKind::Env)
            && !self.program.is_value(self.ty(span))
        {
            result.live_callable_state = true;
        }
        result
    }

    fn instantiate_call_regions(
        &self,
        ctx: &Context,
        callee_owner: Span,
        values: &[(usize, Mode, Datum)],
        result: &mut Datum,
    ) {
        let checked = self.functions.iter().find(|f| f.owner == callee_owner);
        result.transform(&mut |origin| {
            if origin.alloc_region == AllocRegion::CallerAlloc {
                origin.alloc_region = ctx.active_region;
            }
        });
        if let Some(checked) = checked {
            if checked.returns_caller_alloc {
                for root in &mut result.roots {
                    if root.alloc_region == AllocRegion::StaticOrGc {
                        root.alloc_region = ctx.active_region;
                    }
                }
            }
            let mut local_arg_regions = Vec::new();
            for &param_idx in &checked.region_to_return {
                if let Some((_, _, arg_datum)) = values.iter().find(|(pos, _, _)| *pos == param_idx)
                {
                    for origin in arg_datum.origins() {
                        if matches!(origin.alloc_region, AllocRegion::Local { .. })
                            && !local_arg_regions.contains(&origin.alloc_region)
                        {
                            local_arg_regions.push(origin.alloc_region);
                        }
                    }
                }
            }
            if !local_arg_regions.is_empty() {
                for region in local_arg_regions {
                    let mut extra =
                        Datum::source_in(callee_owner, Access::Immutable, false, region);
                    if result.roots.is_empty() {
                        result.roots.append(&mut extra.roots);
                    } else {
                        let key = Coordinate::Field(format!("__region_{}", result.members.len()));
                        result.members.insert(key, extra);
                    }
                }
            }
        }
    }

    fn alias_receiver(&self, ctx: &Context, site: Span) -> Option<&Callable> {
        let alias = ctx.alias_instance.filter(|a| a.invocation == site)?;
        if let Ty::Callable(call) = self.ty(alias.receiver).base_ty() {
            Some(call)
        } else {
            None
        }
    }

    /// A returned function may have been specialized more than once.
    /// Keep declaration slots while matching any remaining type parameters
    /// against the applied arrow at the invocation.
    pub(super) fn applied_labels(
        &self,
        ctx: &Context,
        sig: &Callable,
        site: Span,
    ) -> Vec<(usize, String)> {
        let labels = self
            .program
            .effects
            .instantiated_labels
            .get(&ctx.application(site))
            .unwrap_or(&sig.effects);
        let receiver = self.alias_receiver(ctx, site);
        let mut resolved = Vec::with_capacity(labels.len());
        for (index, label) in labels.iter().enumerate() {
            if let Some(receiver) = receiver
                && !receiver.effects.contains(label)
            {
                let original = resolved.len();
                resolved.extend(
                    receiver
                        .effects
                        .iter()
                        .filter(|actual| self.program.effect_may_instantiate_as(label, actual))
                        .map(|actual| (index, actual.clone())),
                );
                if original != resolved.len() {
                    continue;
                }
            }
            resolved.push((index, label.clone()));
        }
        resolved
    }

    fn applied_row(
        &self,
        ctx: &Context,
        site: Span,
        parameter: DefinitionId,
    ) -> Option<lang_ty::EffectRow> {
        let mut row = self
            .program
            .effect_argument(ctx.application(site), parameter)?
            .clone();
        if let Some(receiver) = self.alias_receiver(ctx, site)
            && row.vars.iter().any(|v| !receiver.effect_vars.contains(v))
        {
            // The factory's row variable is out of scope. The applied
            // receiver bounds its possible values, including open rows.
            row.vars.clear();
            row.merge(&lang_ty::EffectRow {
                concrete: receiver.effects.clone(),
                vars: receiver.effect_vars.clone(),
                infers: receiver.effect_infers.clone(),
                open: receiver.open_effects,
            });
        }
        Some(row)
    }

    /// Row substitutions are additional obligations even when a concrete
    /// declaration with the same effect covers only some of its operations.
    pub(super) fn charge_row_arguments(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        signature: &Callable,
        span: Span,
        source: RowSource<'_>,
    ) {
        use lang_syntax::syntax::ForbiddenBehavior;
        let mut assigned = lang_ty::EffectRow::default();
        let direct_only = matches!(
            source,
            RowSource::Signature {
                direct_only: true,
                ..
            }
        );
        let indirect = matches!(source, RowSource::Signature { indirect: true, .. });
        let direct = direct_only || signature.forbids_behavior(ForbiddenBehavior::Ctl);
        for (index, &var) in signature.effect_vars.iter().enumerate() {
            let Some(row) = self.applied_row(ctx, span, var) else {
                if indirect {
                    self.use_effect_var(ctx, ledger, var, direct, span);
                }
                continue;
            };
            assigned.merge(&row);
            let projection = |direct_row| match source {
                RowSource::Local(owner) => Some(Some(Fact {
                    owner,
                    obligation: if direct_row {
                        Obligation::DirectEffectVar(var)
                    } else {
                        Obligation::EffectVar(var)
                    },
                })),
                RowSource::Imported(_, summary)
                    if direct_row || !summary.direct_effect_rows.contains(&index) =>
                {
                    Some(None)
                }
                RowSource::Signature { .. } if !direct_row => Some(None),
                _ => None,
            };
            for direct_row in [false, true] {
                let Some(condition) = projection(direct_row) else {
                    continue;
                };
                let guard = if let RowSource::Imported(owner, summary) = source {
                    let subject = if direct_row {
                        crate::EffectSubject::DirectRow(index)
                    } else {
                        crate::EffectSubject::Row(index)
                    };
                    let when = self.published_guard(owner, subject);
                    if direct_row && when.is_none() && !summary.direct_effect_rows.contains(&index)
                    {
                        continue;
                    }
                    when
                } else {
                    None
                };
                let start = self.rules.len();
                for label in &row.concrete {
                    if direct_row {
                        self.charge_cleanup_effect(ctx, ledger, label, span, condition.clone());
                    } else {
                        let op = if direct_only {
                            Obligation::DirectEffect(label.clone())
                        } else {
                            Obligation::Effect(label.clone())
                        };
                        self.use_effect(ctx, ledger, op, span, condition.clone());
                    }
                }
                for output in row
                    .vars
                    .iter()
                    .copied()
                    .map(Some)
                    .chain(row.open.then_some(None))
                {
                    self.use_row_if(
                        ctx,
                        ledger,
                        output,
                        direct || direct_row,
                        span,
                        condition.clone(),
                    );
                }
                if let Some(guard) = guard {
                    self.condition_range(start, span, &guard);
                }
            }
        }
        if let Some(effects) = self.program.effects.effect_applications.get(&span) {
            for effect in effects {
                if !self
                    .applied_labels(ctx, signature, span)
                    .iter()
                    .any(|(_, applied)| applied == effect)
                    && !assigned.concrete.contains(effect)
                {
                    let obligation = if direct_only {
                        Obligation::DirectEffect(effect.clone())
                    } else {
                        Obligation::Effect(effect.clone())
                    };
                    self.use_effect(ctx, ledger, obligation, span, None);
                }
            }
        }
        if let Some(vars) = self.program.effects.effect_var_applications.get(&span) {
            for &var in vars {
                if !assigned.vars.contains(&var)
                    && !(indirect && signature.effect_vars.contains(&var))
                {
                    self.use_effect_var(ctx, ledger, var, direct, span);
                }
            }
        }
        if indirect && signature.open_effects {
            self.use_open_effect(ctx, ledger, direct, span);
        }
    }

    pub(super) fn charge_call_effects(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        signature: &Callable,
        owner: Option<Span>,
        indirect: bool,
        span: Span,
    ) {
        self.charge_call_effects_mode(ctx, ledger, signature, owner, indirect, false, span);
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn charge_call_effects_mode(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        signature: &Callable,
        owner: Option<Span>,
        indirect: bool,
        direct_only: bool,
        span: Span,
    ) {
        for (position, applied) in self.applied_labels(ctx, signature, span) {
            let Some(template) = signature.effects.get(position) else {
                continue;
            };
            if let Some(owner) = owner {
                self.link_effects(ctx, ledger, owner, template, &applied, span);
            } else if direct_only {
                self.use_effect(ctx, ledger, Obligation::DirectEffect(applied), span, None);
            } else {
                self.effect(ctx, ledger, &applied, span);
            }
        }
        self.charge_row_arguments(
            ctx,
            ledger,
            signature,
            span,
            owner.map_or(
                RowSource::Signature {
                    indirect,
                    direct_only,
                },
                RowSource::Local,
            ),
        );
    }

    pub(in crate::check) fn link_invocation(&mut self, ctx: &Context, target: &Datum) {
        self.link_invocation_if(ctx, target, None);
    }

    pub(super) fn invoke_callable_obligations(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        target: &Datum,
        span: Span,
    ) {
        self.record_invocation(ctx, target, span);
        self.charge_latent_effects(ctx, ledger, target, span);
    }

    pub(super) fn record_invocation(&mut self, ctx: &Context, target: &Datum, span: Span) {
        self.link_invocation(ctx, target);
        for source in target.root_dependencies() {
            if ctx.reachable && !ctx.probing_defer {
                self.condition_at(span);
            }
            self.seed(ctx, Obligation::Invoke(source));
        }
    }

    pub(super) fn check_capture_overlap(
        &mut self,
        ctx: &Context,
        function: Option<&lang_syntax::syntax::Function>,
        target: Option<&Datum>,
        entry: &CallEntry<'_>,
    ) {
        let declared = function
            .into_iter()
            .flat_map(|function| &function.signature.obligations.state)
            .filter(|clause| clause.kind == StateKind::Environment)
            .flat_map(|clause| &clause.bindings);
        for (storage, path) in declared {
            let Some(slot) = self
                .declaration(path.span)
                .and_then(|decl| entry.ledger.slots.get(&decl))
            else {
                continue;
            };
            let mut captured = entry.ledger.snapshot(&slot.value);
            ctx.mark_capture(slot, &mut captured);
            self.check_live(
                ctx,
                entry.ledger,
                &captured,
                entry.span,
                "argument handoff ended a captured path",
            );
            if captured
                .origins()
                .all(|root| root.mode == Access::Immutable)
            {
                continue;
            }
            let access = if storage.mode == Mode::Plain {
                Mode::Ref
            } else {
                storage.mode
            };
            for ((_, mode, argument), &span) in entry.arguments.iter().zip(entry.spans) {
                for conflict in conflicts(argument, *mode, &captured, access) {
                    self.check_conflict(
                        ctx,
                        conflict,
                        None,
                        span,
                        "argument authority overlaps a callable capture",
                    );
                }
            }
        }
        if let Some(target) = target {
            for (&owner, captures) in &target.invocations {
                for (index, &source) in captures.keys().enumerate() {
                    let Some(captured) = target.members.get(&Coordinate::Index(index.to_string()))
                    else {
                        continue;
                    };
                    let captured = entry.ledger.snapshot(captured);
                    if captured
                        .origins()
                        .all(|root| root.mode == Access::Immutable)
                    {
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
                    for ((_, mode, argument), &span) in entry.arguments.iter().zip(entry.spans) {
                        for (access, written) in [(Mode::Ref, false), (writable, true)] {
                            for conflict in conflicts(argument, *mode, &captured, access) {
                                self.check_conflict(
                                    ctx,
                                    conflict,
                                    Some((
                                        Fact {
                                            owner,
                                            obligation: Obligation::Write(source),
                                        },
                                        written,
                                    )),
                                    span,
                                    "argument authority overlaps a callable capture",
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    pub(in crate::check) fn link_invocation_if(
        &mut self,
        ctx: &Context,
        target: &Datum,
        if_exercised: Option<&Fact>,
    ) {
        if !ctx.reachable || ctx.probing_defer {
            return;
        }
        let receiver: BTreeSet<_> = if target.writers() {
            target.root_dependencies().collect()
        } else {
            BTreeSet::new()
        };
        for (&owner, captures) in &target.invocations {
            for (&source, writes) in captures {
                for (obligation, targets) in [
                    (Obligation::Write(source), writes),
                    (Obligation::Replace(source), &BTreeSet::from([source])),
                    (Obligation::Share(source), &BTreeSet::from([source])),
                    (Obligation::StoreShare(source), &BTreeSet::from([source])),
                    (Obligation::NeedsSharing(source), &BTreeSet::from([source])),
                    (
                        Obligation::SharedReception(source),
                        &BTreeSet::from([source]),
                    ),
                    (Obligation::Invoke(source), writes),
                ] {
                    let premises = std::iter::once(Fact {
                        owner,
                        obligation: obligation.clone(),
                    })
                    .chain(if_exercised.cloned())
                    .collect::<Vec<_>>();
                    let receiver_writes = matches!(
                        obligation,
                        Obligation::Write(_)
                            | Obligation::Replace(_)
                            | Obligation::Share(_)
                            | Obligation::StoreShare(_)
                            | Obligation::NeedsSharing(_)
                    );
                    let conclusions = targets
                        .iter()
                        .map(|&decl| match obligation {
                            Obligation::Replace(_) => Obligation::Replace(decl),
                            Obligation::Share(_) => Obligation::Share(decl),
                            Obligation::StoreShare(_) => Obligation::StoreShare(decl),
                            Obligation::NeedsSharing(_) => Obligation::NeedsSharing(decl),
                            Obligation::SharedReception(_) => Obligation::SharedReception(decl),
                            Obligation::Write(_) => Obligation::Write(decl),
                            _ => Obligation::Invoke(decl),
                        })
                        .chain(
                            receiver
                                .iter()
                                .copied()
                                .filter(|_| receiver_writes)
                                .map(Obligation::Write),
                        );
                    for obligation in conclusions {
                        self.rules.push(Rule {
                            premises: premises.clone(),
                            conclusion: Fact {
                                owner: ctx.owner,
                                obligation,
                            },
                        });
                    }
                }
            }
        }
    }

    pub(super) fn link_effects(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        owner: Span,
        template: &str,
        applied: &str,
        span: Span,
    ) {
        self.use_effect(
            ctx,
            ledger,
            Obligation::Effect(applied.into()),
            span,
            Some(Fact {
                owner,
                obligation: Obligation::Effect(template.into()),
            }),
        );
        self.use_effect(
            ctx,
            ledger,
            Obligation::DirectEffect(applied.into()),
            span,
            Some(Fact {
                owner,
                obligation: Obligation::DirectEffect(template.into()),
            }),
        );
        let applied = self.effect_operations(applied);
        for from in self.effect_operations(template) {
            if let Some(to) = applied.iter().find(|op| op.id == from.id) {
                self.use_effect(
                    ctx,
                    ledger,
                    Obligation::Operation(to.clone()),
                    span,
                    Some(Fact {
                        owner,
                        obligation: Obligation::Operation(from),
                    }),
                );
            }
        }
    }
}
