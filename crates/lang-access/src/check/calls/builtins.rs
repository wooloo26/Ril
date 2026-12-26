use super::*;

impl Analyzer<'_> {
    fn apply_primitive_signature(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        sig: Option<&lang_ty::Callable>,
        args: &[(usize, Mode, Datum)],
        span: Span,
    ) {
        let Some(sig) = sig else {
            return;
        };
        self.charge_call_effects(ctx, ledger, sig, None, false, span);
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
        self.apply_primitive_signature(ctx, ledger, sig, args, span);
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
                        if effect == "io" {
                            self.effect(ctx, ledger, "io", span);
                        } else {
                            for op in self.effect_operations(effect) {
                                if !self.program.hir.is_ctl_operation(op.id) {
                                    self.use_effect(
                                        ctx,
                                        ledger,
                                        crate::check::Obligation::Operation(op),
                                        span,
                                        None,
                                    );
                                }
                            }
                        }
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
                            let mut token_escape = false;
                            let mut arena_escape = false;
                            for ret in &modes.returns {
                                if ret.origins().any(|o| {
                                    o.region_token_scope
                                        .is_some_and(|s| ContextInner::span_encloses(span, s))
                                }) {
                                    token_escape = true;
                                }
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
                            if token_escape {
                                self.error(
                                    Code::E0607,
                                    span,
                                    "region token cannot escape its Arena scope",
                                );
                            }
                            if arena_escape {
                                self.error(
                                    Code::E0607,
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
                                Code::E0607,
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
            Some(Intrinsic::SysArenaCurrent) => {
                let mut token =
                    Datum::source_in(span, Access::Immutable, false, AllocRegion::StaticOrGc);
                let token_scope = ctx
                    .arena_stack
                    .last()
                    .map_or(ctx.scope, |frame| frame.scope);
                for root in &mut token.roots {
                    root.region_token_scope = Some(token_scope);
                }
                token.token_region = Some(ctx.active_region);
                return token;
            }
            Some(Intrinsic::SysArenaInRegion) => {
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
                            "ctl cannot be performed across Sys::Arena::in_region",
                        );
                    }
                    if let Some(action_arg) = syntax.get(1) {
                        let action_span = self.ast(ctx.file).expr(action_arg.value).span;
                        if let Some(modes) = self.closure_modes.get(&action_span).cloned()
                            && let Some(combined) = modes.returns.into_iter().reduce(Datum::joined)
                        {
                            return combined;
                        }
                    }
                    if callback.result_fresh {
                        let target_region = first
                            .and_then(|t| t.token_region)
                            .unwrap_or(AllocRegion::CallerAlloc);
                        return Datum::source_in(span, Access::Mut, true, target_region);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(Intrinsic::ArrayWithSplitMut) => {
                if let (Some(xs), Some((_, _, callback))) =
                    (first, args.iter().find(|(i, _, _)| *i == 2))
                {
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
                            "ctl cannot be performed across Array::with_split_mut",
                        );
                    }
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
                            "cannot access array inside Array::with_split_mut while it is split",
                        );
                    }
                    if let Some(body_arg) = syntax.get(2) {
                        let body_span = self.ast(ctx.file).expr(body_arg.value).span;
                        if let Some(modes) = self.closure_modes.get(&body_span).cloned()
                            && let Some(combined) = modes.returns.into_iter().reduce(Datum::joined)
                        {
                            return combined;
                        }
                    }
                    if callback.result_fresh {
                        return Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(intr @ (Intrinsic::AtomicWithCell | Intrinsic::StaticWithCritical)) => {
                let api_name = if intr == Intrinsic::AtomicWithCell {
                    "Sys::Atomic::with_cell"
                } else {
                    "Sys::Static::with_critical"
                };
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
                            format!("ctl cannot be performed across {api_name}"),
                        );
                    }
                    if let Some(action_arg) = syntax.get(1) {
                        let action_span = self.ast(ctx.file).expr(action_arg.value).span;
                        if let Some(modes) = self.closure_modes.get(&action_span).cloned() {
                            let mut combined: Option<Datum> = None;
                            let mut escaped = false;
                            for ret in &modes.returns {
                                if ret.origins().any(|o| {
                                    o.region_token_scope
                                        .is_some_and(|s| ContextInner::span_encloses(span, s))
                                }) {
                                    escaped = true;
                                }
                                combined = Some(match combined {
                                    Some(prev) => prev.joined(ret.clone()),
                                    None => ret.clone(),
                                });
                            }
                            if escaped {
                                self.error(
                                    Code::E0607,
                                    span,
                                    format!("scoped handle cannot escape {api_name}"),
                                );
                            }
                            if let Some(ret_datum) = combined {
                                return ret_datum;
                            }
                        }
                    }
                    if callback.result_fresh {
                        return Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(Intrinsic::ParJoin) => {
                let left_arg = args.iter().find(|(i, _, _)| *i == 0).map(|(_, _, d)| d);
                let right_arg = args.iter().find(|(i, _, _)| *i == 1).map(|(_, _, d)| d);
                let left_span = syntax
                    .first()
                    .map(|a| self.ast(ctx.file).expr(a.value).span);
                let right_span = syntax.get(1).map(|a| self.ast(ctx.file).expr(a.value).span);
                let mut left_payload = self.snapshot_value(span);
                let mut right_payload = self.snapshot_value(span);
                for (cb_opt, cb_span_opt, payload_slot) in [
                    (left_arg, left_span, &mut left_payload),
                    (right_arg, right_span, &mut right_payload),
                ] {
                    let Some(cb) = cb_opt else {
                        continue;
                    };
                    self.invoke_callable_obligations(ctx, ledger, cb, span);
                    if cb.uses_ctl_handler
                        || cb
                            .latent_operations
                            .iter()
                            .any(|op| self.program.hir.is_ctl_operation(op.0))
                    {
                        self.error(
                            Code::E0616,
                            span,
                            "ctl cannot be performed inside Par::join",
                        );
                    }
                    for (op_id, eff) in &cb.latent_operations {
                        let op_key = crate::check::Operation {
                            id: *op_id,
                            effect: eff.clone(),
                        };
                        if let Some(handler_datum) = ctx.handlers.get(&op_key)
                            && (handler_datum.contains_live_callable_environment()
                                || handler_datum
                                    .members
                                    .values()
                                    .flat_map(Datum::origins)
                                    .any(|o| o.mode != Access::Immutable))
                        {
                            self.error(
                                Code::E0523,
                                span,
                                "Par::join cannot invoke stateful outer effect handler across parallel threads",
                            );
                            break;
                        }
                    }
                    if let Some(cb_span) = cb_span_opt {
                        if let Some(caps) = self.closure_captures.get(&cb_span).cloned() {
                            for (decl, mode) in &caps {
                                if *mode == Mode::Shared {
                                    self.error(
                                        Code::E0301,
                                        cb_span,
                                        "Par::join cannot capture ^mut shared-mutable binding",
                                    );
                                }
                                if let Some(ty) = self
                                    .definition(*decl)
                                    .and_then(|id| self.program.bindings.get(&id))
                                    && self.program.is_thread_local(ty) == Some(true)
                                {
                                    self.error(
                                        Code::E0301,
                                        cb_span,
                                        "Par::join cannot capture thread-local value",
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
                                Code::E0301,
                                cb_span,
                                "Par::join cannot capture ^mut shared-mutable state",
                            );
                        }
                        if let Some(modes) = self.closure_modes.get(&cb_span).cloned()
                            && let Some(combined) = modes.returns.into_iter().reduce(Datum::joined)
                        {
                            *payload_slot = combined;
                        } else if cb.result_fresh {
                            *payload_slot =
                                Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                        }
                    }
                }
                // Cross-closure capture disjointness check (`E0523`).
                if let (Some(l_span), Some(r_span)) = (left_span, right_span)
                    && let (Some(l_caps), Some(r_caps)) = (
                        self.closure_captures.get(&l_span).cloned(),
                        self.closure_captures.get(&r_span).cloned(),
                    )
                {
                    let mut reported = false;
                    for (l_decl, l_mode) in &l_caps {
                        for (r_decl, r_mode) in &r_caps {
                            if l_decl == r_decl
                                && (matches!(l_mode, Mode::Mut | Mode::Shared)
                                    || matches!(r_mode, Mode::Mut | Mode::Shared))
                            {
                                self.error(
                                    Code::E0523,
                                    span,
                                    "Par::join branches cannot share mutable binding",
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
                if let (Some(l_cb), Some(r_cb)) = (left_arg, right_arg) {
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
                                    span,
                                    "Par::join branches capture overlapping mutable regions",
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
                | Intrinsic::MutexWith
                | Intrinsic::MutexSet
                | Intrinsic::ChanSend
                | Intrinsic::ChanSendNew
                | Intrinsic::ChanTrySend
                | Intrinsic::ChanTrySendNew
                | Intrinsic::ConcChanSend
                | Intrinsic::ConcChanSendNew
                | Intrinsic::ConcChanTrySend
                | Intrinsic::ConcChanTrySendNew
                | Intrinsic::ConcWatchCreate
                | Intrinsic::ConcWatchSend
                | Intrinsic::SharedCellCreate
                | Intrinsic::SharedCellStore
                | Intrinsic::SharedCellCas),
            ) => {
                let val_idx = match intr {
                    Intrinsic::MutexCreate
                    | Intrinsic::MutexWith
                    | Intrinsic::SharedCellCreate
                    | Intrinsic::ConcWatchCreate => 0,
                    Intrinsic::SharedCellCas => 2,
                    _ => 1,
                };
                if let Some((_, _, val_datum)) = args.iter().find(|(i, _, _)| *i == val_idx) {
                    let val_span = syntax
                        .get(val_idx)
                        .map_or(span, |a| self.ast(ctx.file).expr(a.value).span);
                    let val_ty = self.ty(val_span);
                    let is_flat_copy = self.program.is_immediate_nogc_scalar(val_ty)
                        || self.program.flat_sret_bytes(val_ty).is_some();
                    if val_datum.origins().any(|o| o.region_token_scope.is_some()) {
                        self.error(
                            Code::E0607,
                            val_span,
                            "scoped handle or region token cannot escape into Mutex or Channel",
                        );
                    }
                    if !is_flat_copy
                        && val_datum.origins().any(|o| {
                            matches!(o.alloc_region, AllocRegion::Local { .. })
                                || (self.no.gc && o.alloc_region == AllocRegion::CallerAlloc)
                        })
                    {
                        self.error(
                            Code::E0607,
                            val_span,
                            "arena-allocated value cannot be sent across threads via Mutex or Channel",
                        );
                    }
                }
                if intr == Intrinsic::MutexWith {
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
                                "ctl cannot be performed across Sync::Mutex::scoped",
                            );
                        }
                        if let Some(body_arg) = syntax.get(1) {
                            let body_span = self.ast(ctx.file).expr(body_arg.value).span;
                            if let Some(modes) = self.closure_modes.get(&body_span).cloned() {
                                let mut combined: Option<Datum> = None;
                                let mut escaped = false;
                                for ret in &modes.returns {
                                    if ret.origins().any(|o| {
                                        o.region_token_scope
                                            .is_some_and(|s| ContextInner::span_encloses(span, s))
                                    }) {
                                        escaped = true;
                                    }
                                    combined = Some(match combined {
                                        Some(prev) => prev.joined(ret.clone()),
                                        None => ret.clone(),
                                    });
                                }
                                if escaped {
                                    self.error(
                                        Code::E0607,
                                        span,
                                        "scoped mutex handle cannot escape Sync::Mutex::scoped",
                                    );
                                }
                                if let Some(ret_datum) = combined {
                                    payload = ret_datum;
                                }
                            } else if callback.result_fresh {
                                payload =
                                    Datum::source_in(span, Access::Mut, true, ctx.active_region);
                            }
                        }
                    }
                    let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    res.members.insert(Coordinate::Index("0".into()), payload);
                    return res;
                }
                if intr == Intrinsic::MutexCreate {
                    let mut res = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                    res.members.insert(
                        Coordinate::Index("0".into()),
                        Datum::source_in(span, Access::Immutable, false, AllocRegion::OwnedHeap),
                    );
                    return res;
                }
                if intr == Intrinsic::ConcWatchCreate {
                    let mut pair =
                        Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                    pair.members.insert(
                        Coordinate::Index("0".into()),
                        Datum::source_in(span, Access::Immutable, false, AllocRegion::StaticOrGc),
                    );
                    pair.members.insert(
                        Coordinate::Index("1".into()),
                        Datum::source_in(span, Access::Immutable, false, AllocRegion::StaticOrGc),
                    );
                    return pair;
                }
                if matches!(
                    intr,
                    Intrinsic::MutexSet
                        | Intrinsic::SharedCellCreate
                        | Intrinsic::SharedCellStore
                        | Intrinsic::SharedCellCas
                        | Intrinsic::ConcWatchSend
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
                if intr == Intrinsic::ConcRaceAny {
                    if let Some((_, _, tasks_datum)) = args.iter().find(|(i, _, _)| *i == 0) {
                        for member in tasks_datum.members.values() {
                            self.check_conc_task_datum(
                                ctx,
                                ledger,
                                member,
                                syntax
                                    .first()
                                    .map(|a| self.ast(ctx.file).expr(a.value).span),
                                "Conc::race_any",
                                false,
                                span,
                            );
                        }
                    }
                    return Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                }
                let cb_indices: &[usize] = match intr {
                    Intrinsic::ConcSpawn => &[1],
                    Intrinsic::ConcRace => &[0, 1],
                    Intrinsic::ConcBlocking => &[0],
                    _ => &[],
                };
                let op_name = match intr {
                    Intrinsic::ConcSpawn => "Conc::spawn",
                    Intrinsic::ConcRace => "Conc::race",
                    Intrinsic::ConcBlocking => "Conc::blocking",
                    _ => "Conc",
                };
                let mut ret_payload = self.snapshot_value(span);
                for &cb_idx in cb_indices {
                    let Some((_, _, cb)) = args.iter().find(|(i, _, _)| *i == cb_idx) else {
                        continue;
                    };
                    let cb_span = syntax
                        .get(cb_idx)
                        .map(|a| self.ast(ctx.file).expr(a.value).span);
                    self.check_conc_task_datum(
                        ctx,
                        ledger,
                        cb,
                        cb_span,
                        op_name,
                        intr == Intrinsic::ConcBlocking,
                        span,
                    );
                    if intr == Intrinsic::ConcBlocking
                        && let Some(cb_span) = cb_span
                    {
                        if let Some(modes) = self.closure_modes.get(&cb_span).cloned()
                            && let Some(combined) = modes.returns.into_iter().reduce(Datum::joined)
                        {
                            ret_payload = combined;
                        } else if cb.result_fresh {
                            ret_payload =
                                Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                        }
                    }
                }
                if intr == Intrinsic::ConcRace {
                    return Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                }
                if intr == Intrinsic::ConcSpawn {
                    return Datum::default();
                }
                return ret_payload;
            }
            Some(intr @ (Intrinsic::MutexLock | Intrinsic::MutexTryLock)) => {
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
                            "ctl cannot be performed inside Sync::Mutex::lock",
                        );
                    }
                    if let Some(body_arg) = syntax.get(1) {
                        let body_span = self.ast(ctx.file).expr(body_arg.value).span;
                        if let Some(modes) = self.closure_modes.get(&body_span).cloned()
                            && let Some(combined) = modes.returns.into_iter().reduce(Datum::joined)
                        {
                            payload = combined;
                        } else if callback.result_fresh {
                            payload = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                        }
                    }
                }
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
                    Datum::source_in(span, Access::Mut, true, AllocRegion::OwnedHeap),
                );
                res.members.insert(Coordinate::Index("0".into()), pair);
                return res;
            }
            Some(Intrinsic::ConcChanBounded) => {
                let mut pair = Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
                pair.members.insert(
                    Coordinate::Index("0".into()),
                    Datum::source_in(span, Access::Immutable, false, AllocRegion::StaticOrGc),
                );
                pair.members.insert(
                    Coordinate::Index("1".into()),
                    Datum::source_in(span, Access::Immutable, false, AllocRegion::StaticOrGc),
                );
                return pair;
            }
            Some(
                intr @ (Intrinsic::ChanRecv
                | Intrinsic::ChanRecvNew
                | Intrinsic::ChanTryRecv
                | Intrinsic::ConcChanRecv
                | Intrinsic::ConcChanRecvNew
                | Intrinsic::ConcChanTryRecv),
            ) => {
                let ok_ty = self
                    .ty(span)
                    .as_result(&self.program.hir)
                    .map(|(ok, _)| ok.clone())
                    .unwrap_or(Ty::Unknown);
                let payload = if matches!(intr, Intrinsic::ChanRecvNew | Intrinsic::ConcChanRecvNew)
                {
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
            Some(Intrinsic::ConcWatchLatest | Intrinsic::ConcWatchChanged) => {
                return Datum::source_in(span, Access::Mut, true, AllocRegion::StaticOrGc);
            }
            Some(Intrinsic::ArrayWithCapacity) => {
                return Datum::source_in(span, Access::Mut, true, ctx.active_region);
            }
            Some(Intrinsic::SysBufAlloc | Intrinsic::SysArenaNew) => {
                return Datum::source_in(span, Access::Mut, true, AllocRegion::OwnedHeap);
            }
            Some(Intrinsic::MetaDispatch) => {
                if let Some(val_arg) = syntax.first() {
                    let val_span = self.ast(ctx.file).expr(val_arg.value).span;
                    if let Some(val_datum) = first
                        && self.program.is_must_consume(self.ty(val_span))
                    {
                        ledger.consume_datum_linear(val_datum);
                    }
                }
                if let Some((_, _, callback)) = args.iter().find(|(i, _, _)| *i == 1) {
                    self.invoke_callable_obligations(ctx, ledger, callback, span);
                    if callback.result_fresh {
                        return Datum::source(span, Access::Mut, true);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(Intrinsic::RecoverPanic) => {
                let has_forbidden_outer_handle = syntax.first().is_some_and(|arg| {
                    let arg_span = self.ast(ctx.file).expr(arg.value).span;
                    self.program
                        .hir
                        .references_within(arg_span)
                        .any(|(ref_span, def_id)| {
                            let def = self.program.hir.definition(def_id);
                            let is_outer = def.name.span.start < arg_span.start
                                || def.name.span.end > arg_span.end;
                            is_outer
                                && self.program.is_must_consume(
                                    self.program
                                        .types
                                        .get(&ref_span)
                                        .or_else(|| self.program.bindings.get(&def_id))
                                        .unwrap_or(&Ty::Unknown),
                                )
                        })
                });
                let is_zero_op_direct_effect = |analyzer: &Self, eff: &str| {
                    eff != "io"
                        && analyzer.effect_operations(eff).is_empty()
                        && !analyzer.program.effect_has_ctl(eff)
                };
                let mut propagated: BTreeSet<String> = BTreeSet::new();
                if let Some(value) = first {
                    for eff in &value.latent_effects {
                        if is_zero_op_direct_effect(self, eff) {
                            propagated.insert(eff.clone());
                        }
                    }
                }
                if let Some(arg) = syntax.first()
                    && let Ty::Callable(sig) = self.ty(self.ast(ctx.file).expr(arg.value).span)
                {
                    for eff in &sig.effects {
                        if is_zero_op_direct_effect(self, eff) {
                            propagated.insert(eff.clone());
                        }
                    }
                }
                if has_forbidden_outer_handle
                    || first.is_some_and(|value| {
                        value
                            .latent_effects
                            .iter()
                            .any(|eff| !is_zero_op_direct_effect(self, eff))
                            || !value.latent_operations.is_empty()
                            || !value.latent_effect_vars.is_empty()
                            || !value.latent_direct_effect_vars.is_empty()
                            || value.latent_open_effect
                            || value.latent_direct_open_effect
                            || value.live_callable_state
                            || value.uses_ctl_handler
                            || value.roots.iter().any(|origin| {
                                origin.mode != Access::Immutable
                                    && (!origin.new || !origin.dependencies.is_empty())
                            })
                            || value
                                .members
                                .values()
                                .flat_map(Datum::origins)
                                .any(|origin| origin.mode != Access::Immutable)
                    })
                {
                    self.error(
                        Code::E0608,
                        span,
                        "panic containment cannot capture live state, outer ctl/must-consume handles, invoke ctl handlers, or emit an outward effect",
                    );
                }
                for eff in propagated {
                    self.use_effect(ctx, ledger, Obligation::Effect(eff), span, None);
                }
                let mut result = Datum::source(span, Access::Mut, true);
                let known_fresh = first.is_some_and(|value| value.result_fresh);
                let sig_fresh = syntax.first().is_some_and(|arg| {
                    matches!(
                        self.ty(self.ast(ctx.file).expr(arg.value).span),
                        Ty::Callable(sig) if sig.result_mode == Mode::New
                    )
                });
                let payload = if known_fresh {
                    Datum::source(span, Access::Mut, true)
                } else if sig_fresh {
                    Datum::opaque_new(span)
                } else {
                    self.snapshot_value(span)
                };
                result
                    .members
                    .insert(Coordinate::Index("0".into()), payload);
                return result;
            }
            Some(Intrinsic::MapKeys) => {
                let mut out = Datum::source(span, Access::Mut, true);
                if let Some(map_datum) = first {
                    let mut key_datum =
                        ledger.project_schema(map_datum, Coordinate::MapKey, Mode::Plain);
                    key_datum.freeze();
                    key_datum.clear_linear();
                    out.members.insert(Coordinate::Dynamic, key_datum);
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
            _ => {}
        }
        if sig.is_some_and(|sig| sig.result_mode == Mode::New)
            && (!self.program.is_value(self.ty(span))
                || self.program.is_must_consume(self.ty(span)))
        {
            let extracts_writable_member = matches!(
                intrinsic,
                Some(
                    Intrinsic::ArrayPop
                        | Intrinsic::MapRemove
                        | Intrinsic::MapReplace
                        | Intrinsic::MapPopEntry,
                )
            ) && syntax.first().is_some_and(|arg| {
                let container_ty = self.ty(self.ast(ctx.file).expr(arg.value).span);
                matches!(
                    self.schema_mode(container_ty, &Coordinate::Dynamic).0,
                    Mode::Mut | Mode::Shared
                )
            });
            return if extracts_writable_member {
                Datum::source(span, Access::Mut, true)
            } else {
                Datum::opaque_new(span)
            };
        }
        self.snapshot_value(span)
    }

    pub(super) fn check_conc_timeout_arg(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        args: &[(usize, Mode, Datum)],
        syntax: &[Argument],
        span: Span,
    ) {
        if let Some((_, _, cb)) = args.iter().find(|(i, _, _)| *i == 1) {
            let cb_span = syntax.get(1).map(|a| self.ast(ctx.file).expr(a.value).span);
            self.check_conc_task_datum(ctx, ledger, cb, cb_span, "Conc::timeout", false, span);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_conc_task_datum(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        cb: &Datum,
        cb_span: Option<Span>,
        op_name: &str,
        forbid_ctl: bool,
        span: Span,
    ) {
        self.invoke_callable_obligations(ctx, ledger, cb, span);
        if forbid_ctl
            && (cb.uses_ctl_handler
                || cb
                    .latent_operations
                    .iter()
                    .any(|op| self.program.hir.is_ctl_operation(op.0)))
        {
            self.error(
                Code::E0616,
                span,
                format!("ctl cannot be performed inside {op_name}"),
            );
        }
        for (op_id, eff) in &cb.latent_operations {
            let op_key = crate::check::Operation {
                id: *op_id,
                effect: eff.clone(),
            };
            if let Some(handler_datum) = ctx.handlers.get(&op_key)
                && (handler_datum.contains_live_callable_environment()
                    || handler_datum
                        .members
                        .values()
                        .flat_map(Datum::origins)
                        .any(|o| o.mode != Access::Immutable))
            {
                self.error(
                    Code::E0523,
                    span,
                    format!(
                        "{op_name} cannot invoke stateful local outer effect handler across concurrent tasks"
                    ),
                );
                break;
            }
        }
        let err_span = cb_span.unwrap_or(span);
        if let Some(cb_span) = cb_span
            && let Some(caps) = self.closure_captures.get(&cb_span).cloned()
        {
            for (decl, mode) in &caps {
                if matches!(mode, Mode::Mut | Mode::Shared) {
                    self.error(
                        Code::E0523,
                        cb_span,
                        format!("{op_name} cannot capture mutable or ^mut binding"),
                    );
                }
                if let Some(ty) = self
                    .definition(*decl)
                    .and_then(|id| self.program.bindings.get(&id))
                    && self.program.is_thread_local(ty) == Some(true)
                {
                    self.error(
                        Code::E0301,
                        cb_span,
                        format!("{op_name} cannot capture thread-local value"),
                    );
                }
            }
        }
        if cb
            .members
            .values()
            .flat_map(Datum::origins)
            .any(|o| matches!(o.mode, Access::Mut | Access::Shared))
        {
            self.error(
                Code::E0523,
                err_span,
                format!("{op_name} cannot capture live mutable state"),
            );
        }
        if cb.members.values().flat_map(Datum::origins).any(|o| {
            o.region_token_scope.is_some() || matches!(o.alloc_region, AllocRegion::Local { .. })
        }) {
            self.error(
                Code::E0607,
                err_span,
                format!("{op_name} cannot capture scoped or arena-allocated value"),
            );
        }
    }
}
