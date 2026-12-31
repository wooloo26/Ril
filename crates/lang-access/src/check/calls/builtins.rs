use super::*;

impl Analyzer<'_> {
    fn apply_primitive_signature(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        intrinsic: Option<lang_hir::Intrinsic>,
        sig: Option<&lang_ty::Callable>,
        args: &[(usize, Mode, Datum)],
        span: Span,
    ) {
        let Some(sig) = sig else {
            return;
        };
        let direct_only = matches!(
            intrinsic,
            Some(lang_hir::Intrinsic::ConcScopeEnter | lang_hir::Intrinsic::ConcSpawn)
        );
        self.charge_call_effects_mode(ctx, ledger, sig, None, false, direct_only, span);
        for (index, _, value) in args {
            if sig
                .parameters
                .get(*index)
                .is_some_and(|p| matches!(p.mode, Mode::Mut | Mode::Shared))
            {
                self.mutate(ctx, ledger, value, span);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_callback_return(
        &mut self,
        ctx: &Context,
        sig: Option<&lang_ty::Callable>,
        args: &[(usize, Mode, Datum)],
        syntax: &[Argument],
        param_idx: usize,
        fresh_region: AllocRegion,
        span: Span,
    ) -> Datum {
        let Some((_, _, callback)) = args.iter().find(|(i, _, _)| *i == param_idx) else {
            return self.snapshot_value(span);
        };
        if let Some(arg) = syntax.get(param_idx) {
            let arg_span = self.ast(ctx.file).expr(arg.value).span;
            if let Some(modes) = self.closure_modes.get(&arg_span).cloned()
                && let Some(combined) = modes.returns.into_iter().reduce(Datum::joined)
            {
                return combined;
            }
        }
        if callback.result_fresh {
            Datum::source_in(span, Access::Mut, true, fresh_region)
        } else if sig.is_some_and(|s| s.result_mode == Mode::Via)
            && callback
                .roots
                .iter()
                .any(|r| ctx.via_callback_formals.contains(&r.region.source))
            && !self.program.is_value(self.ty(span))
        {
            self.defer_callback_result(
                CallbackResult {
                    receiver: callback.clone(),
                    arguments: Vec::new(),
                    spans: Vec::new(),
                    site: vec![InvocationSite { span, ordinal: 0 }],
                    ordinal: 0,
                },
                span,
            )
        } else {
            self.snapshot_value(span)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn forward_scoped_callback_call(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        sig: Option<&lang_ty::Callable>,
        args: &[(usize, Mode, Datum)],
        syntax: &[Argument],
        param_idx: usize,
        fresh_region: AllocRegion,
        api_name: &str,
        span: Span,
    ) -> Datum {
        if let Some((_, _, callback)) = args.iter().find(|(i, _, _)| *i == param_idx) {
            self.invoke_callable_obligations(ctx, ledger, callback, span);
            let forbids_ctl = sig
                .and_then(|s| s.parameters.get(param_idx))
                .is_none_or(|p| {
                    matches!(
                        p.ty.base_ty(),
                        Ty::Callable(cb) if cb.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
                    )
                });
            if forbids_ctl
                && (callback.uses_ctl_handler
                    || callback
                        .latent_operations
                        .iter()
                        .any(|op| self.program.hir.is_ctl_operation(op.0)))
            {
                self.error(
                    Code::E0616,
                    span,
                    format!("ctl cannot be performed across {api_name}"),
                );
            }
        }
        self.extract_callback_return(ctx, sig, args, syntax, param_idx, fresh_region, span)
    }

    pub(super) fn primitive(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        (intrinsic, sig): (Option<lang_hir::Intrinsic>, Option<&lang_ty::Callable>),
        args: &[(usize, Mode, Datum)],
        syntax: &[Argument],
        span: Span,
    ) -> Datum {
        use lang_hir::Intrinsic;
        self.apply_primitive_signature(ctx, ledger, intrinsic, sig, args, span);
        let first = args
            .iter()
            .find(|(index, _, _)| *index == 0)
            .map(|(_, _, v)| v);
        match intrinsic {
            Some(Intrinsic::Panic) => {
                if !ctx.defers.is_empty() && ctx.reachable && !ctx.probing_defer {
                    let mut unwind_ledger = ledger.clone();
                    let mut unwind_ctx = ctx.clone();
                    self.run_defers(&mut unwind_ctx, &mut unwind_ledger, 0);
                }
                self.publish_at_exit(ctx, ledger, false);
            }
            Some(Intrinsic::ResumeCtl) => {
                if let Some(k) = first {
                    self.invoke_callable_obligations(ctx, ledger, k, span);
                    ledger.consume_datum_linear(k);
                }
                if let Some(arg) = syntax.first()
                    && let Some(c) = self
                        .program
                        .extract_ctl_callable(self.ty(self.ast(ctx.file).expr(arg.value).span))
                {
                    self.charge_call_effects(ctx, ledger, c, None, true, span);
                    if c.result_mode == Mode::New {
                        return Datum::opaque_new(span);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(Intrinsic::UnwindCtl) => {
                if let Some(k) = first {
                    self.link_invocation(ctx, k);
                    ledger.consume_datum_linear(k);
                }
                if let Some(arg) = syntax.first()
                    && let Some(c) = self
                        .program
                        .extract_ctl_callable(self.ty(self.ast(ctx.file).expr(arg.value).span))
                {
                    for effect in &c.effects {
                        self.charge_cleanup_effect(ctx, ledger, effect, span, None);
                    }
                    for &var in &c.effect_vars {
                        self.use_effect_var(ctx, ledger, var, true, span);
                    }
                    if c.open_effects {
                        self.use_open_effect(ctx, ledger, true, span);
                    }
                }
                return Datum::default();
            }
            Some(Intrinsic::Clone) => {
                if let Some(value) = first {
                    return self.clone_storage(
                        ctx,
                        ledger,
                        value,
                        (span, &[]),
                        crate::check::storage::ReadSite::Clone(span),
                    );
                }
                return Datum::source(span, Access::Mut, true);
            }
            Some(
                intr @ (Intrinsic::SysArenaFixed
                | Intrinsic::SysArenaFrame
                | Intrinsic::SysArenaScoped),
            ) => {
                let boundary_name = match intr {
                    Intrinsic::SysArenaFixed => "Sys::Arena::fixed",
                    Intrinsic::SysArenaFrame => "Sys::Arena::frame",
                    _ => "Sys::Arena::scoped",
                };
                let mut payload = self.snapshot_value(span);
                if let Some((_, _, callback)) = args.iter().find(|(i, _, _)| *i == 1) {
                    self.invoke_callable_obligations(ctx, ledger, callback, span);
                    if callback.uses_ctl_handler
                        || callback
                            .latent_operations
                            .iter()
                            .any(|op| self.program.hir.is_ctl_operation(op.0))
                    {
                        self.error(
                            Code::E0616,
                            span,
                            format!("ctl cannot be performed across {boundary_name}"),
                        );
                    }
                    let ok_ty = self
                        .ty(span)
                        .as_result(&self.program.hir)
                        .map(|(ok, _)| ok.clone())
                        .unwrap_or(Ty::Unknown);
                    let can_evacuate_flat = self.program.is_immediate_nogc_scalar(&ok_ty)
                        || self.program.flat_sret_bytes(&ok_ty).is_some();
                    if let Some(action_arg) = syntax.get(1) {
                        let action_span = self.ast(ctx.file).expr(action_arg.value).span;
                        if let Some(modes) = self.closure_modes.get(&action_span).cloned() {
                            let mut combined: Option<Datum> = None;
                            let mut arena_escape = false;
                            for ret in &modes.returns {
                                if !can_evacuate_flat
                                    && ret.origins().any(|o| {
                                        matches!(
                                            o.alloc_region,
                                            AllocRegion::Local { scope, .. } if scope == span
                                        )
                                    })
                                {
                                    arena_escape = true;
                                }
                                combined = Some(match combined {
                                    Some(prev) => prev.joined(ret.clone()),
                                    None => ret.clone(),
                                });
                            }
                            if arena_escape {
                                self.error(
                                    Code::E0608,
                                    span,
                                    format!("arena-allocated value cannot escape {boundary_name}"),
                                );
                            }
                            if let Some(mut ret_datum) = combined {
                                ret_datum.transform(&mut |o| {
                                    if matches!(
                                        o.alloc_region,
                                        AllocRegion::Local { scope, .. } if scope == span
                                    ) {
                                        o.alloc_region = ctx.active_region;
                                    }
                                });
                                payload = ret_datum;
                            }
                        } else if !can_evacuate_flat && callback.result_fresh {
                            self.error(
                                Code::E0608,
                                span,
                                format!("arena-allocated value cannot escape {boundary_name}"),
                            );
                        } else if callback.result_fresh {
                            payload = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                        }
                    }
                }
                let mut result = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                result
                    .members
                    .insert(Coordinate::Index("0".into()), payload);
                return result;
            }
            Some(Intrinsic::SysArenaInRegion) => {
                let target_region = first
                    .and_then(|t| t.token_region)
                    .unwrap_or(AllocRegion::CallerAlloc);
                return self.forward_scoped_callback_call(
                    ctx,
                    ledger,
                    sig,
                    args,
                    syntax,
                    1,
                    target_region,
                    "Sys::Arena::in_region",
                    span,
                );
            }
            Some(intr @ (Intrinsic::ArraySplitMut | Intrinsic::SysBufSplitMut)) => {
                let api_name = if intr == Intrinsic::ArraySplitMut {
                    "Array::split_mut"
                } else {
                    "Sys::Buffer::split_mut"
                };
                if let (Some(xs), Some((_, _, callback))) =
                    (first, args.iter().find(|(i, _, _)| *i == 2))
                {
                    let aliases_xs = callback.members.values().any(|cap| {
                        conflicts(cap, Mode::Ref, xs, Mode::Mut).next().is_some()
                            || cap.origins().any(|co| {
                                xs.origins().any(|xo| co.region.source == xo.region.source)
                            })
                    });
                    if aliases_xs {
                        self.error(
                            Code::E0523,
                            span,
                            format!("cannot access container inside {api_name} while it is split"),
                        );
                    }
                }
                return self.forward_scoped_callback_call(
                    ctx,
                    ledger,
                    sig,
                    args,
                    syntax,
                    2,
                    ctx.active_region,
                    api_name,
                    span,
                );
            }
            Some(intr @ (Intrinsic::AtomicScoped | Intrinsic::StaticLock)) => {
                let api_name = if intr == Intrinsic::AtomicScoped {
                    "Sys::Atomic::scoped"
                } else {
                    "Sys::Static::lock"
                };
                return self.forward_scoped_callback_call(
                    ctx,
                    ledger,
                    sig,
                    args,
                    syntax,
                    1,
                    ctx.active_region,
                    api_name,
                    span,
                );
            }
            Some(Intrinsic::TaskJoin) => {
                let Some(plan) = self.program.effects.joins.get(&span) else {
                    return self.snapshot_value(span);
                };
                if plan.shape == lang_ty::JoinShape::Unit {
                    return Datum::default();
                }
                let writable = self.program.is_writable(self.ty(span)) == Some(true);
                let mut result = if writable {
                    Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc)
                } else {
                    Datum::immutable_alloc(span, AllocRegion::StaticOrGc)
                };
                for (index, (_, _, callback)) in args.iter().enumerate() {
                    // Each slot is a distinct call, even when several
                    // slots name the same function. Rebase the callback's
                    // local paths and allocations at this invocation.
                    let invocation = [InvocationSite {
                        span,
                        ordinal: index,
                    }];
                    let entry = CallEntry {
                        arguments: &[],
                        spans: &[],
                        ledger,
                        span,
                        invocation: &invocation,
                        environment: None,
                    };
                    let payload = self.callback_return(callback, &entry).unwrap_or_else(|| {
                        let mut value = if callback.result_fresh {
                            Datum::opaque_new(span)
                        } else {
                            self.snapshot_value(span)
                        };
                        value.transform(&mut |root| root.region.set_invocation(&invocation));
                        value
                    });
                    let coordinate = super::join_coordinate(plan, index);
                    let mode = self.member_schema(span, &coordinate).0;
                    let mut payload = self.receive_member(ctx, ledger, payload, mode, span);
                    if !writable && payload.requires_new {
                        payload.freeze();
                    }
                    result.members.insert(coordinate, payload);
                }
                if plan.shape == lang_ty::JoinShape::Array {
                    result.array_len = plan.origins.as_ref().map(Vec::len);
                }
                return result;
            }
            Some(Intrinsic::ParJoin) => {
                let left_payload = self.extract_callback_return(
                    ctx,
                    sig,
                    args,
                    syntax,
                    0,
                    AllocRegion::StaticOrGc,
                    span,
                );
                let right_payload = self.extract_callback_return(
                    ctx,
                    sig,
                    args,
                    syntax,
                    1,
                    AllocRegion::StaticOrGc,
                    span,
                );
                let mut tuple = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                tuple
                    .members
                    .insert(Coordinate::Index("0".into()), left_payload);
                tuple
                    .members
                    .insert(Coordinate::Index("1".into()), right_payload);
                return tuple;
            }
            Some(
                intr @ (Intrinsic::MutexCreate
                | Intrinsic::MutexScoped
                | Intrinsic::MutexSet
                | Intrinsic::ChanSend
                | Intrinsic::ChanSendNew
                | Intrinsic::ChanTrySend
                | Intrinsic::ChanTrySendNew
                | Intrinsic::SharedCellCreate
                | Intrinsic::SharedCellStore
                | Intrinsic::SharedCellCas),
            ) => {
                if intr == Intrinsic::MutexScoped {
                    let payload = self.forward_scoped_callback_call(
                        ctx,
                        ledger,
                        sig,
                        args,
                        syntax,
                        1,
                        ctx.active_region,
                        "Sync::Mutex::scoped",
                        span,
                    );
                    let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    res.members.insert(Coordinate::Index("0".into()), payload);
                    return res;
                }
                if intr == Intrinsic::MutexCreate {
                    let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    res.members.insert(
                        Coordinate::Index("0".into()),
                        Datum::source_in(span, Access::Mut, true, AllocRegion::OwnedHeap),
                    );
                    return res;
                }
                if matches!(
                    intr,
                    Intrinsic::MutexSet
                        | Intrinsic::SharedCellCreate
                        | Intrinsic::SharedCellStore
                        | Intrinsic::SharedCellCas
                ) {
                    return Datum::default();
                }
                return Datum::source_in(span, Access::Mut, true, ctx.active_region);
            }
            Some(
                intr @ (Intrinsic::ConcSpawn
                | Intrinsic::ConcRace
                | Intrinsic::ConcRaceAny
                | Intrinsic::ConcBlocking),
            ) => {
                if intr == Intrinsic::ConcBlocking {
                    return self.extract_callback_return(
                        ctx,
                        sig,
                        args,
                        syntax,
                        0,
                        AllocRegion::StaticOrGc,
                        span,
                    );
                }
                if intr == Intrinsic::ConcSpawn {
                    return Datum::default();
                }
                return self.snapshot_value(span);
            }
            Some(intr @ (Intrinsic::MutexLock | Intrinsic::MutexTryLock)) => {
                let api_name = if intr == Intrinsic::MutexLock {
                    "Sync::Mutex::lock"
                } else {
                    "Sync::Mutex::try_lock"
                };
                let payload = self.forward_scoped_callback_call(
                    ctx,
                    ledger,
                    sig,
                    args,
                    syntax,
                    1,
                    ctx.active_region,
                    api_name,
                    span,
                );
                if intr == Intrinsic::MutexTryLock {
                    let mut opt = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    opt.members.insert(Coordinate::Index("0".into()), payload);
                    return opt;
                }
                return payload;
            }
            Some(Intrinsic::ChanBounded) => {
                let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                let mut pair = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                pair.members.insert(
                    Coordinate::Index("0".into()),
                    Datum::source_in(span, Access::Immutable, false, AllocRegion::OwnedHeap),
                );
                pair.members.insert(
                    Coordinate::Index("1".into()),
                    Datum::source_in(span, Access::Immutable, false, AllocRegion::OwnedHeap),
                );
                res.members.insert(Coordinate::Index("0".into()), pair);
                return res;
            }
            Some(
                intr @ (Intrinsic::ChanRecv | Intrinsic::ChanRecvNew | Intrinsic::ChanTryRecv),
            ) => {
                let ok_ty = self
                    .ty(span)
                    .as_result(&self.program.hir)
                    .map(|(ok, _)| ok.clone())
                    .unwrap_or(Ty::Unknown);
                let payload = if intr == Intrinsic::ChanRecvNew {
                    Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc)
                } else if self.program.is_linear_root(&ok_ty) {
                    Datum::source_in(span, Access::Mut, true, AllocRegion::OwnedHeap)
                } else {
                    self.snapshot_value(span)
                };
                let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                res.members.insert(Coordinate::Index("0".into()), payload);
                return res;
            }
            Some(Intrinsic::ArrayTruncate) => {
                if let Some(arg) = syntax.first() {
                    let arg_span = self.ast(ctx.file).expr(arg.value).span;
                    if let Ty::Array(member) = self.ty(arg_span).erased_base()
                        && self.program.is_must_consume(&member.ty)
                    {
                        self.error(
                            Code::E0625,
                            span,
                            "cannot truncate or clear an array holding must-consume linear elements (extract elements with Array::pop instead)",
                        );
                    }
                }
                return Datum::default();
            }
            Some(Intrinsic::ArrayWithCapacity) => {
                return Datum::source_in(span, Access::Mut, true, ctx.active_region);
            }
            Some(Intrinsic::SysBufAlloc) => {
                let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                res.members.insert(
                    Coordinate::Index("0".into()),
                    Datum::source_in(span, Access::Mut, true, AllocRegion::OwnedHeap),
                );
                return res;
            }
            Some(Intrinsic::SysArenaNew) => {
                return Datum::source_in(span, Access::Mut, true, AllocRegion::OwnedHeap);
            }
            Some(Intrinsic::RecoverPanic) => {
                // `&detach`, `@no(ctl, io)`, and non-linear callback checks are enforced directly
                // from `Panic::recover`'s signature via `check_detach_call_arguments` and `lang-ty`.
                let payload = self.extract_callback_return(
                    ctx,
                    sig,
                    args,
                    syntax,
                    0,
                    AllocRegion::StaticOrGc,
                    span,
                );
                let mut result = Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                result
                    .members
                    .insert(Coordinate::Index("0".into()), payload);
                return result;
            }
            Some(Intrinsic::SetEmpty | Intrinsic::SetWithCapacity | Intrinsic::MapWithCapacity) => {
                return Datum::source(span, Access::Mut, true);
            }
            Some(Intrinsic::MapKeys | Intrinsic::SetToArray) => {
                let mut out = Datum::source(span, Access::Mut, true);
                if let Some(map_datum) = first {
                    let mut key_datum =
                        ledger.project_schema(map_datum, Coordinate::MapKey, Mode::Plain);
                    key_datum.freeze();
                    key_datum.clear_linear();
                    out.members.insert(Coordinate::Dynamic, key_datum);
                    if intrinsic == Some(Intrinsic::SetToArray) {
                        out.results.extend(map_datum.results.clone());
                    }
                }
                let out_ty = self.ty(span).clone();
                self.prune_immutable_members(&out_ty, &mut out);
                return out;
            }
            Some(Intrinsic::MapEntries) => {
                let mut out = Datum::source(span, Access::Mut, true);
                if let Some(map_datum) = first {
                    let mut key_datum =
                        ledger.project_schema(map_datum, Coordinate::MapKey, Mode::Plain);
                    key_datum.freeze();
                    key_datum.clear_linear();
                    if let Some(keys) = &map_datum.map_keys {
                        out.array_len = Some(keys.len());
                        for (idx, coord) in keys.iter().enumerate() {
                            let mut entry_val =
                                ledger.project_schema(map_datum, coord.clone(), Mode::Plain);
                            entry_val.freeze();
                            let mut pair = Datum::source(span, Access::Mut, true);
                            pair.members
                                .insert(Coordinate::Index("0".into()), key_datum.clone());
                            pair.members
                                .insert(Coordinate::Index("1".into()), entry_val);
                            out.members.insert(Coordinate::Index(idx.to_string()), pair);
                        }
                    } else {
                        let mut val_datum =
                            ledger.project_schema(map_datum, Coordinate::Dynamic, Mode::Plain);
                        val_datum.freeze();
                        let mut pair = Datum::source(span, Access::Mut, true);
                        pair.members
                            .insert(Coordinate::Index("0".into()), key_datum);
                        pair.members
                            .insert(Coordinate::Index("1".into()), val_datum);
                        out.members.insert(Coordinate::Dynamic, pair);
                    }
                    out.results.extend(map_datum.results.clone());
                }
                let out_ty = self.ty(span).clone();
                self.prune_immutable_members(&out_ty, &mut out);
                return out;
            }
            Some(
                intr @ (Intrinsic::ArrayPop
                | Intrinsic::MapRemove
                | Intrinsic::MapReplace
                | Intrinsic::MapPopEntry),
            ) => {
                if self.program.is_value(self.ty(span))
                    && !self.program.is_must_consume(self.ty(span))
                {
                    return Datum::default();
                }
                let container_ty = syntax
                    .first()
                    .map(|arg| self.ty(self.ast(ctx.file).expr(arg.value).span).clone())
                    .unwrap_or(Ty::Unknown);
                let elem_member = self.schema_member(&container_ty, &Coordinate::Dynamic);
                let elem_mode = elem_member.as_ref().map_or(Mode::Plain, |m| m.mode.mode);
                let elem_ty = elem_member.map_or(Ty::Unknown, |m| m.ty);
                let val_datum = match elem_mode {
                    Mode::Mut => Datum::source_in(span, Access::Mut, true, ctx.active_region),
                    Mode::Shared => {
                        if let Some(c) = first {
                            self.project_observed(
                                ctx,
                                ledger,
                                c,
                                (Coordinate::Dynamic, Mode::Shared, span),
                            )
                        } else {
                            self.snapshot_value(span)
                        }
                    }
                    Mode::Ref => {
                        if let Some(c) = first {
                            self.project_observed(
                                ctx,
                                ledger,
                                c,
                                (Coordinate::Dynamic, Mode::Ref, span),
                            )
                        } else {
                            self.snapshot_value(span)
                        }
                    }
                    Mode::Via => {
                        let mut d = if let Some(c) = first {
                            self.project_observed(
                                ctx,
                                ledger,
                                c,
                                (Coordinate::Dynamic, Mode::Via, span),
                            )
                        } else {
                            self.snapshot_value(span)
                        };
                        for root in &mut d.roots {
                            root.detached_member = true;
                            root.call_scoped_access = false;
                        }
                        d
                    }
                    Mode::Plain | Mode::New => {
                        if self.program.is_must_consume(&elem_ty) {
                            Datum::source_in(span, Access::Mut, true, ctx.active_region)
                        } else {
                            let mut d = if let Some(c) = first {
                                self.project_observed(
                                    ctx,
                                    ledger,
                                    c,
                                    (Coordinate::Dynamic, Mode::Plain, span),
                                )
                            } else {
                                self.snapshot_value(span)
                            };
                            d.freeze();
                            d
                        }
                    }
                };
                let make_shell = |val_req_new: bool| {
                    if val_req_new {
                        Datum::source_in(span, Access::Mut, true, ctx.active_region)
                    } else if matches!(elem_mode, Mode::Via | Mode::Ref | Mode::Shared) {
                        let mut d = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                        d.requires_new = false;
                        d.set_trivially_fresh(elem_mode == Mode::Via);
                        d
                    } else {
                        let mut d = Datum::immutable_alloc(span, ctx.active_region);
                        d.set_trivially_fresh(true);
                        d
                    }
                };
                if intr == Intrinsic::MapPopEntry {
                    let mut key_datum = first.map_or_else(Datum::default, |c| {
                        let mut k = ledger.project_schema(c, Coordinate::MapKey, Mode::Plain);
                        k.freeze();
                        k.clear_linear();
                        k
                    });
                    if self.program.is_value(match &container_ty {
                        Ty::Map(k, _) => k.as_ref(),
                        _ => &Ty::Unknown,
                    }) {
                        key_datum = Datum::default();
                    }
                    let mut pair = make_shell(val_datum.requires_new);
                    pair.members
                        .insert(Coordinate::Index("0".into()), key_datum);
                    pair.members
                        .insert(Coordinate::Index("1".into()), val_datum);
                    let mut out = make_shell(pair.requires_new);
                    out.members.insert(Coordinate::Index("0".into()), pair);
                    return out;
                }
                let mut out = make_shell(val_datum.requires_new);
                out.members.insert(Coordinate::Index("0".into()), val_datum);
                return out;
            }
            _ => {}
        }
        if sig.is_some_and(|sig| sig.result_mode == Mode::New)
            && (!self.program.is_value(self.ty(span))
                || self.program.is_must_consume(self.ty(span)))
        {
            return Datum::opaque_new(span);
        }
        self.snapshot_value(span)
    }
}
