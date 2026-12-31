use super::*;
use crate::flow::HoldKind;

impl Analyzer<'_> {
    pub(in crate::check) fn handlers(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        handlers: &[Handler],
    ) {
        let mut operations = BTreeSet::new();
        let mut zero_op_effects = BTreeSet::new();
        let mut installed = std::collections::BTreeMap::new();
        let mut installed_effects = BTreeSet::new();
        let mut new_holds: Vec<(usize, Mode, Datum, Span)> = Vec::new();
        for (arm_idx, handler) in handlers.iter().enumerate() {
            let span = handler.operation.span;
            if let Some(eff_def) = self.definition(span)
                && matches!(
                    self.program.hir.definition(eff_def).kind,
                    DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                )
            {
                self.whole_effect_handler_arm(
                    ctx,
                    ledger,
                    handler,
                    arm_idx,
                    eff_def,
                    &mut operations,
                    &mut zero_op_effects,
                    &mut installed,
                    &mut installed_effects,
                    &mut new_holds,
                );
                continue;
            }
            let operation = self
                .definition(span)
                .and_then(|id| self.operation(id, span));
            if let Some(operation) = &operation {
                if !operations.insert(operation.clone()) {
                    self.error(Code::E0622, span, "duplicate operation in handler group");
                }
            } else {
                self.error(
                    Code::E0620,
                    span,
                    "handler must target a user effect or effect operation",
                );
            }
            let rhs = self.ast(ctx.file).expr(handler.value);
            let inline = matches!(rhs.value, Expr::Closure { .. });
            let value = if inline {
                let mut local = ctx.clone();
                if handler.mode == Mode::New {
                    local.expected = Mode::New;
                }
                self.closure(&local, ledger, handler.value, true)
            } else {
                self.expr(ctx, ledger, handler.value)
            };
            let rhs_ty = self.ty(rhs.span).clone();
            self.charge_handler_callable(
                ctx,
                ledger,
                &value,
                &rhs_ty,
                handler.is_ctl,
                !inline,
                rhs.span,
            );
            let held_mode = match handler.mode {
                specified @ (Mode::Ref | Mode::Mut | Mode::Shared) => Some(specified),
                _ => match value
                    .members
                    .values()
                    .flat_map(Datum::origins)
                    .map(|origin| origin.mode)
                    .max()
                {
                    Some(Access::Shared) => Some(Mode::Shared),
                    Some(Access::Mut) => Some(Mode::Mut),
                    Some(Access::Ref) => Some(Mode::Ref),
                    _ => None,
                },
            };
            if let Some(mode) = held_mode {
                if handler.mode == Mode::Plain
                    && !inline
                    && !value.requires_new
                    && !matches!(&rhs.value, Expr::Path(path) if self.definition(path.span).is_some_and(|id| self.program.hir.definition(id).kind == DefinitionKind::Function))
                {
                    self.error(
                        Code::E0405,
                        rhs.span,
                        "a live handler variable requires an explicit access mode",
                    );
                }
                new_holds.push((arm_idx, mode, value.clone(), rhs.span));
            }
            if let Some(operation) = operation {
                installed.insert(operation, value);
            }
        }
        const HANDLER_OVERLAP_HELP: &str = "prefix sibling handlers sharing mutable state with '^mut' (e.g. 'Eff::op = ^mut \\... -> ...'), or bundle the operations into a record and bind with 'with Eff = ...'";
        for &(_, m2, ref v2, s2) in &new_holds {
            for (conflict, held_span) in ledger.hold_conflicts_with_span(v2, m2) {
                self.check_conflict_with_guidance(
                    ctx,
                    conflict,
                    None,
                    s2,
                    "handler overlaps an active lexical handler hold",
                    Some((held_span, "earlier handler hold starts here")),
                    Some(HANDLER_OVERLAP_HELP),
                );
            }
        }
        for (i, &(arm1, m1, ref v1, s1)) in new_holds.iter().enumerate() {
            for &(arm2, m2, ref v2, s2) in new_holds.iter().skip(i + 1) {
                if arm1 == arm2 || (m1 == Mode::Shared && m2 == Mode::Shared) {
                    continue;
                }
                for conflict in conflicts(v2, m2, v1, m1) {
                    self.check_conflict_with_guidance(
                        ctx,
                        conflict,
                        None,
                        s2,
                        "handler overlaps an active lexical handler hold",
                        Some((s1, "earlier handler hold starts here")),
                        Some(HANDLER_OVERLAP_HELP),
                    );
                }
            }
        }
        for (_, mode, val, hold_span) in new_holds {
            ledger.holds.push((HoldKind::Handler, mode, val, hold_span));
        }
        for op in installed.keys() {
            ctx.outer_ctl_handlers.remove(op);
        }
        ctx.handlers.extend(installed);
        ctx.handled_effects.extend(installed_effects);
    }

    #[allow(clippy::too_many_arguments)]
    fn charge_handler_callable(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        value: &Datum,
        ty: &Ty,
        is_ctl: bool,
        charge_sig_effects: bool,
        rhs_span: Span,
    ) -> (bool, bool) {
        let mut effect_ctx = ctx.clone();
        if !is_ctl {
            effect_ctx.no_ctl = Some(rhs_span);
        }
        let mut unwrapped = ty;
        while let Ty::Refined(inner, _) = unwrapped {
            unwrapped = inner;
        }
        let mut has_up = false;
        let mut requires_writer = false;
        if let Ty::Callable(sig) = unwrapped {
            if charge_sig_effects {
                let sig_direct = sig.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl);
                for effect in &sig.effects {
                    self.effect(&effect_ctx, ledger, effect, rhs_span);
                }
                for &var in &sig.effect_vars {
                    self.use_effect_var(&effect_ctx, ledger, var, sig_direct, rhs_span);
                }
                if sig.open_effects {
                    self.use_open_effect(&effect_ctx, ledger, sig_direct, rhs_span);
                }
            }
            has_up = sig.open_state || sig.has_live_up();
            requires_writer = sig.open_state || sig.has_writable_up();
        }
        self.charge_latent_effects(&effect_ctx, ledger, value, rhs_span);
        self.link_invocation(ctx, value);
        (has_up, requires_writer)
    }

    #[allow(clippy::too_many_arguments)]
    fn whole_effect_handler_arm(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        handler: &Handler,
        arm_idx: usize,
        eff_def: DefinitionId,
        operations: &mut BTreeSet<crate::check::Operation>,
        zero_op_effects: &mut BTreeSet<String>,
        installed: &mut std::collections::BTreeMap<crate::check::Operation, Datum>,
        installed_effects: &mut BTreeSet<String>,
        new_holds: &mut Vec<(usize, Mode, Datum, Span)>,
    ) {
        let span = handler.operation.span;
        let rhs_span = self.ast(ctx.file).expr(handler.value).span;
        let record_val = self.expr(ctx, ledger, handler.value);
        let record_ty = self.ty(rhs_span).clone();

        if matches!(handler.mode, Mode::Mut | Mode::Shared)
            && !self.mutable_argument_place(ctx, handler.value)
        {
            self.error(
                Code::E0410,
                rhs_span,
                "mutable handler mode requires an addressable place",
            );
        }
        if handler.mode == Mode::Shared && record_val.origins().any(|origin| origin.draft.is_some())
        {
            self.error(Code::E0607, rhs_span, "draft authority cannot be retained");
        }
        if matches!(handler.mode, Mode::Mut | Mode::Ref | Mode::Shared)
            && self.program.is_must_consume(&record_ty)
        {
            self.error(
                Code::E0553,
                rhs_span,
                "must-consume linear record cannot be held by a lexical handler",
            );
        }
        if matches!(handler.mode, Mode::Mut | Mode::Shared) {
            if !record_val.writers() {
                self.error(
                    Code::E0520,
                    rhs_span,
                    "mutable handler requires writable authority",
                );
            }
            self.require_schema(
                ctx,
                &record_val,
                if handler.mode == Mode::Mut {
                    SchemaRequirement::Exclusive
                } else {
                    SchemaRequirement::Writable
                },
            );
        }

        let mut projected_base = record_val.clone();
        if let Some(fixed) = match handler.mode {
            Mode::Ref => Some(Access::Ref),
            Mode::Shared => Some(Access::Shared),
            _ => None,
        } {
            for root in &mut projected_base.roots {
                root.fix_mode(fixed);
                root.new = false;
            }
            projected_base.requires_new = false;
        }

        let target_labels: Vec<String> = self
            .program
            .effects
            .effect_handler_labels
            .get(&span)
            .cloned()
            .unwrap_or_else(|| {
                if matches!(
                    self.program.hir.definition(eff_def).kind,
                    DefinitionKind::Effect(_)
                ) {
                    vec![
                        self.program
                            .effects
                            .operation_effects
                            .get(&span)
                            .cloned()
                            .unwrap_or_else(|| self.program.hir.effect_label(eff_def)),
                    ]
                } else {
                    Vec::new()
                }
            });
        for lbl in &target_labels {
            if self.effect_operations(lbl).is_empty() && !zero_op_effects.insert(lbl.clone()) {
                self.error(Code::E0622, span, "duplicate effect in handler group");
            }
            installed_effects.insert(lbl.clone());
        }

        let target_ops: Vec<crate::check::Operation> =
            if let Some(recorded) = self.program.effects.effect_handler_ops.get(&span) {
                recorded
                    .iter()
                    .map(|op| crate::check::Operation {
                        id: op.operation,
                        effect: op.effect_label.clone(),
                    })
                    .collect()
            } else {
                target_labels
                    .iter()
                    .flat_map(|lbl| self.effect_operations(lbl))
                    .collect()
            };

        let mut any_matched_ref = false;
        let mut any_matched_live = false;
        let mut matched_mut_fields = Vec::new();
        let mut fresh_matched_holds = Vec::new();

        for op in target_ops {
            if !operations.insert(op.clone()) {
                self.error(Code::E0622, span, "duplicate operation in handler group");
            }
            let op_name = self.program.hir.definition(op.id).name.value.clone();
            let coord = Coordinate::Field(op_name);
            let member = self.schema_member(&record_ty, &coord);
            let member_mode = member.as_ref().map_or(Mode::Plain, |m| m.mode.mode);
            let mut field_datum = ledger.project_schema(&projected_base, coord, member_mode);

            let field_ty = member.map_or(Ty::Unknown, |m| m.ty);
            let (field_sig_has_up, field_requires_writer) = self.charge_handler_callable(
                ctx,
                ledger,
                &field_datum,
                &field_ty,
                false,
                true,
                rhs_span,
            );
            if field_requires_writer {
                if !field_datum.writers() {
                    let mut diag = Diagnostic::error(
                        Code::E0520,
                        rhs_span,
                        "callable requires a writable path",
                    );
                    if let Some(root) = field_datum.roots.iter().find(|r| !r.mode.writes())
                        && root.region.source != rhs_span
                    {
                        let mode_desc = match root.mode {
                            Access::Ref => "read-only 'ref'",
                            Access::Immutable => "deeply immutable",
                            _ => "non-writable",
                        };
                        diag = diag.with_label(
                            root.region.source,
                            format!("handler record has {mode_desc} access here"),
                        );
                    }
                    diag = diag.with_help(
                        "pass the stateful handler record with 'mut' or '^mut' (e.g. `with Eff = mut handle`)",
                    );
                    self.diagnostics.push(diag);
                } else if field_datum.invocations.is_empty() {
                    self.require_schema(ctx, &field_datum, SchemaRequirement::Writable);
                    self.record_write(ctx, &field_datum);
                }
            }
            if field_sig_has_up {
                field_datum.live_callable_state = true;
            }

            let field_origin_mode = field_datum.origins().map(|o| o.mode).max();
            let field_member_mut = field_datum
                .members
                .values()
                .flat_map(Datum::origins)
                .any(|o| o.mode == Access::Mut);
            if member_mode == Mode::Ref || field_datum.origins().any(|o| o.mode == Access::Ref) {
                any_matched_ref = true;
            }
            if field_datum.live_callable_state
                || field_datum.origins().any(|o| o.mode != Access::Immutable)
            {
                any_matched_live = true;
            }
            if field_member_mut {
                matched_mut_fields.push(field_datum.clone());
            }
            if record_val.requires_new {
                let held = match (member_mode, field_origin_mode) {
                    (Mode::Shared, _) | (_, Some(Access::Shared)) => Some(Mode::Shared),
                    (Mode::Mut, _) | (_, Some(Access::Mut)) => Some(Mode::Mut),
                    (Mode::Ref, _) | (_, Some(Access::Ref)) => Some(Mode::Ref),
                    _ => None,
                };
                if let Some(m) = held {
                    fresh_matched_holds.push((m, field_datum.clone()));
                }
            }

            installed.insert(op, field_datum);
        }

        let root_live = record_val.roots.iter().any(|o| o.mode != Access::Immutable);
        if handler.mode == Mode::Plain
            && !record_val.requires_new
            && (root_live || any_matched_live)
        {
            self.error(
                Code::E0405,
                rhs_span,
                "a live handler variable requires an explicit access mode",
            );
        }

        if record_val.requires_new {
            for (m, val) in fresh_matched_holds {
                new_holds.push((arm_idx, m, val, rhs_span));
            }
            if any_matched_ref && matches!(handler.mode, Mode::Mut | Mode::Shared) {
                new_holds.push((arm_idx, Mode::Ref, record_val, rhs_span));
            }
        } else {
            let primary = match handler.mode {
                m @ (Mode::Mut | Mode::Shared | Mode::Ref) => Some(m),
                _ if root_live || any_matched_live => Some(if record_val.writers() {
                    Mode::Mut
                } else {
                    Mode::Ref
                }),
                _ => None,
            };
            if let Some(m) = primary {
                new_holds.push((arm_idx, m, record_val.clone(), rhs_span));
            }
            if any_matched_ref && matches!(handler.mode, Mode::Mut | Mode::Shared) {
                new_holds.push((arm_idx, Mode::Ref, record_val, rhs_span));
            }
            if handler.mode == Mode::Shared {
                for field_datum in matched_mut_fields {
                    new_holds.push((arm_idx, Mode::Mut, field_datum, rhs_span));
                }
            }
        }
    }

    pub(in crate::check) fn closure(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        id: ExprId,
        contextual: bool,
    ) -> Datum {
        let node = self.ast(ctx.file).expr(id);
        let Expr::Closure {
            params,
            body,
            obligations,
        } = &node.value
        else {
            return Datum::default();
        };
        let mut locals = ledger.clone();
        locals.clear_result_obligations();
        locals.clear_linear_obligations();
        locals.clear_array_extents();
        locals.no_continuation = false;
        let mut inner = crate::check::ContextInner::new(node.span);
        inner.hir_scope = Some(self.hir_scope(ctx));
        inner.in_function = true;
        inner.set_caller_storage(ledger);
        inner.expected = Mode::Via;
        inner.runtime = ctx.runtime;
        inner.probing_defer = ctx.probing_defer;
        inner.reachable = ctx.reachable;
        inner.arena_stack.clone_from(&ctx.arena_stack);
        inner.active_region = ctx.active_region;
        inner.via.clone_from(&ctx.via);
        inner.member_via = ctx.member_via;
        inner.formals = params
            .iter()
            .map(|param| param.name.as_ref().map(|name| name.span))
            .collect();
        locals.enter_capture_storage(node.span, &inner.formals, |_| true);
        let consumed_decls: BTreeSet<Span> = self
            .program
            .closure_consumed_linear
            .get(&node.span)
            .map(|ids| {
                ids.iter()
                    .map(|id| self.program.hir.definition(*id).name.span)
                    .collect()
            })
            .unwrap_or_default();
        let mut seeded_linear_occs = Vec::new();
        let mut need_record_linear = Vec::new();
        for (&decl, slot) in &mut locals.slots {
            let outer_ty = self
                .definition(decl)
                .and_then(|id| self.program.bindings.get(&id));
            let Some(ty) = outer_ty else {
                continue;
            };
            if !self.program.is_must_consume(ty) {
                continue;
            }
            if consumed_decls.contains(&decl) {
                if let Some(outer_slot) = ledger.slots.get(&decl) {
                    self.check_live(
                        ctx,
                        ledger,
                        &outer_slot.value,
                        node.span,
                        "must-consume linear value was already consumed",
                    );
                }
                let is_call_scoped =
                    slot.mode == Mode::Ref || slot.value.roots.iter().any(|r| r.call_scoped_access);
                if !slot.variable && !is_call_scoped {
                    let occs = slot.value.all_linear();
                    if occs.is_empty() {
                        need_record_linear.push((decl, matches!(ty, Ty::Array(_) | Ty::Map(..))));
                    } else {
                        seeded_linear_occs.extend(occs);
                    }
                }
            } else if !slot.variable && !self.program.is_no_borrow_ty(ty) {
                if slot.value.roots.is_empty() {
                    slot.value = Datum::source(decl, Access::from_mode(slot.mode), false);
                }
                slot.value.clear_linear();
                slot.value.transform(&mut |origin| {
                    origin.call_scoped_access = true;
                });
            }
        }
        for occ in seeded_linear_occs {
            locals.linear_obligations.insert(occ);
        }
        for (decl, is_coll) in need_record_linear {
            if let Some(mut slot_val) = locals.slots.get(&decl).map(|s| s.value.clone()) {
                locals.record_linear(&mut slot_val, decl, is_coll);
                if let Some(slot) = locals.slots.get_mut(&decl) {
                    slot.value = slot_val;
                }
            }
        }
        if let Ty::Callable(signature) = self.ty(node.span) {
            let axes = member_axes(signature, &inner.formals);
            inner.member_via |= !axes.is_empty();
            self.register_member_axes(&axes);
            let via = params
                .iter()
                .filter_map(|p| {
                    p.name
                        .as_ref()
                        .filter(|_| p.mode == Mode::Via)
                        .map(|name| name.span)
                })
                .collect();
            self.closure_modes.insert(
                node.span,
                ClosureModes {
                    local_effects: None,
                    formals: inner.formals.clone(),
                    via,
                    implicit_via: false,
                    member_axes: axes,
                    returns: Vec::new(),
                    updates: BTreeMap::new(),
                    storage_flow: None,
                    models_publication: false,
                    captures: Vec::new(),
                },
            );
        }
        if obligations.open_effects || obligations.open_state {
            self.error(
                Code::E0547,
                node.span,
                "closure definition cannot open its annotations",
            );
        }
        if obligations
            .state
            .iter()
            .any(|clause| clause.kind == StateKind::Environment && !clause.bindings.is_empty())
        {
            self.error(Code::E0538, node.span, "closure captures are inferred");
        }
        for (param_index, p) in params.iter().enumerate() {
            if let Some(name) = &p.name {
                self.binding_scopes.insert(name.span, inner.scope);
                if p.mode == Mode::New {
                    inner.new_formals.insert(name.span);
                }
                let mode = Access::from_mode(p.mode);
                let param_ty = self
                    .definition(name.span)
                    .and_then(|id| self.program.bindings.get(&id));
                let is_value = param_ty.is_some_and(|ty| self.program.is_value(ty));
                let is_must_consume = param_ty.is_some_and(|ty| self.program.is_must_consume(ty));
                let is_linear_root = param_ty.is_some_and(|ty| self.program.is_linear_root(ty));
                let is_non_writable =
                    param_ty.is_some_and(|ty| self.program.is_writable(ty) == Some(false));
                if matches!(p.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                    && is_non_writable
                    && !is_linear_root
                {
                    self.error(
                        Code::E0401,
                        name.span,
                        "non-writable parameter cannot carry live access",
                    );
                }
                if p.mode == Mode::New && (is_non_writable || is_linear_root) {
                    self.error(
                        if is_linear_root {
                            Code::E0553
                        } else {
                            Code::E0401
                        },
                        name.span,
                        "new parameter requires a non-linear writable type",
                    );
                }
                let mut value = if is_value
                    && !is_must_consume
                    && !(param_index == 0 && ctx.parent_token_region.is_some())
                {
                    Datum::default()
                } else {
                    let mut datum = Datum::source(name.span, mode, p.mode == Mode::New);
                    if p.mode == Mode::New {
                        datum.requires_new = false;
                    }
                    datum
                };
                if p.mode == Mode::Via {
                    inner.via.insert(name.span);
                    let is_callable =
                        param_ty.is_some_and(|ty| matches!(ty.erased_base(), Ty::Callable(_)));
                    if (is_non_writable && !is_callable) || is_linear_root {
                        self.error(
                            Code::E0550,
                            name.span,
                            "via is invalid on a non-writable or linear parameter",
                        );
                    }
                }
                if let Some(ty) = param_ty {
                    value = crate::check::results::receive_results(
                        self.program,
                        self.hir_scope(&inner),
                        &mut locals,
                        ty,
                        value,
                        name.span,
                    );
                    if matches!(p.mode, Mode::Plain | Mode::New)
                        && name.value != "_"
                        && self.program.is_must_consume(ty)
                    {
                        locals.record_linear(
                            &mut value,
                            name.span,
                            matches!(ty, Ty::Array(_) | Ty::Map(..)),
                        );
                    }
                }
                if param_index == 0
                    && let Some(parent_region) = ctx.parent_token_region
                {
                    value.token_region = Some(parent_region);
                }
                value.transform(&mut |origin| {
                    origin.dependencies.insert(name.span.into());
                    origin.enter_formal(inner.owner, p.mode);
                    if param_index < 2
                        && let Some(region) = ctx.split_slice_region
                    {
                        origin.alloc_region = region;
                    }
                });
                locals.slots.insert(
                    name.span,
                    Slot {
                        decl: name.span,
                        variable: false,
                        mode: p.mode,
                        value,
                    },
                );
                let exempt = contextual && name.value.starts_with('_');
                if p.mode == Mode::Via && !exempt {
                    let body_span = self.ast(inner.file).expr(*body).span;
                    let used = name.value != "_"
                        && self.definition(name.span).is_some_and(|def_id| {
                            self.program
                                .hir
                                .references_within(body_span)
                                .any(|(_, id)| id == def_id)
                        });
                    if !used {
                        self.error(
                            Code::E0550,
                            name.span,
                            "via is redundant on an unused closure parameter",
                        );
                    }
                }
                if matches!(p.mode, Mode::Mut | Mode::Shared) && !exempt {
                    self.requirement(
                        &inner,
                        name.span,
                        if p.mode == Mode::Shared {
                            Obligation::Retain(name.span)
                        } else {
                            Obligation::Write(name.span)
                        },
                        "closure parameter authority is unused",
                    );
                }
            }
        }
        let before = self.rules.len();
        let prior_slots = inner.caller_slots.clone();
        let prior_holds = locals.holds.len();
        let mut output = self.eval_exit_expr(
            &mut inner,
            &mut locals,
            *body,
            crate::check::ExitContext {
                prior_slots: &prior_slots,
                prior_holds,
                prior_defers: 0,
                exiting_function: true,
                tail_return: false,
                in_tail_branch: false,
            },
        );
        let implicit = self.ty(self.ast(ctx.file).expr(*body).span) != &Ty::Never;
        if inner.reachable && implicit {
            self.run_defers_with_escaping(&mut inner, &mut locals, 0, &[&output]);
            self.check_live(
                &inner,
                &locals,
                &output,
                self.ast(ctx.file).expr(*body).span,
                "returned value was consumed by defer",
            );
            locals.holds.truncate(prior_holds);
            self.try_promote_exit_new(
                &inner,
                &locals,
                &mut output,
                &prior_slots,
                prior_holds,
                true,
            );
            output = locals.snapshot(&output);
            let body_span = self.ast(ctx.file).expr(*body).span;
            if self.program.is_must_consume(self.ty(body_span))
                && output
                    .origins()
                    .any(|root| root.mode == Access::Ref || root.call_scoped_access)
            {
                self.error(
                    Code::E0553,
                    body_span,
                    "cannot return a linear value through call-scoped ref or mut access",
                );
            }
            locals.inspect(&output);
            locals.consume_datum_linear(&output);
            self.check_results(&locals, &BTreeSet::new());
            self.check_linear(&locals, &BTreeSet::new());
            self.storage_exit(&inner, &locals);
            if output.returns_call_scoped_writer(Mode::Via) {
                self.error(
                    Code::E0528,
                    node.span,
                    "a call-scoped writer cannot escape in a return",
                );
            }
        } else {
            output = locals.snapshot(&output);
        }
        let exits = self.storage_exits.remove(&node.span).unwrap_or_default();
        let body_span = self.ast(ctx.file).expr(*body).span;
        if let Some(closure) = self.closure_modes.get_mut(&node.span) {
            let exit = crate::check::storage::StorageExit::join(&exits);
            closure.updates = exit.updates;
            closure.storage_flow = exit.flow;
            closure.models_publication = closure
                .updates
                .keys()
                .all(|region| closure.formals.contains(&Some(region.source)));
            closure.returns.clone_from(&inner.return_values);
            if implicit && inner.reachable {
                closure.returns.push(output.clone());
            }
            if closure
                .storage_flow
                .as_ref()
                .is_some_and(|flow| flow.is_redundant(&closure.returns, &closure.updates))
            {
                closure.storage_flow = None;
            }
            let closure_captures: BTreeSet<Span> = closure
                .captures
                .iter()
                .map(|&(binding, _)| binding)
                .collect();
            let return_count = closure.returns.len();
            seal_call_allocations(
                &mut self.callback_results,
                closure
                    .returns
                    .iter_mut()
                    .chain(closure.updates.values_mut().map(|update| &mut update.value))
                    .chain(
                        closure
                            .storage_flow
                            .iter_mut()
                            .flat_map(StorageFlow::values_mut),
                    ),
                body_span,
                &closure.formals,
                return_count,
                &closure_captures,
            );
        }
        if output.origins().any(|origin| origin.draft.is_some()) {
            self.error(Code::E0607, node.span, "draft escapes closure");
        }
        let used: BTreeSet<_> = self
            .rules
            .iter()
            .skip(before)
            .filter_map(|rule| {
                if rule.conclusion.owner == inner.owner
                    && let Obligation::ReadUp(span) = rule.conclusion.obligation
                {
                    Some(span)
                } else {
                    None
                }
            })
            .collect();
        if let Some(modes) = self.closure_modes.get_mut(&node.span) {
            modes.captures = used
                .iter()
                .filter_map(|binding| {
                    ledger
                        .slots
                        .get(binding)
                        .map(|slot| (*binding, slot.variable))
                })
                .collect();
        }
        let cap_info: Vec<(Span, Mode)> = used
            .iter()
            .filter_map(|binding| {
                ledger
                    .slots
                    .get(binding)
                    .map(|slot| (*binding, if slot.variable { Mode::Mut } else { slot.mode }))
            })
            .collect();
        if !cap_info.is_empty() {
            self.closure_captures.insert(node.span, cap_info);
        }
        let is_writable_closure = matches!(
            self.ty(node.span).base_ty(),
            Ty::Callable(sig) if sig.has_writable_up()
        );
        let new = ctx.expected == Mode::New || is_writable_closure;
        let mut closure = Datum::source(
            node.span,
            if new { Access::Mut } else { Access::Immutable },
            new,
        );
        for root in &mut closure.roots {
            root.snapshot_provider = Some(node.span);
        }
        let all_returns_fresh = (!implicit || output.requires_new)
            && inner.return_values.iter().all(|value| value.requires_new);
        closure.result_fresh = (implicit || !inner.return_values.is_empty()) && all_returns_fresh;
        if let Ty::Callable(sig) = self.ty(node.span).base_ty() {
            let escapes_live_env = (implicit && output.contains_live_callable_environment())
                || inner
                    .return_values
                    .iter()
                    .any(Datum::contains_live_callable_environment);
            if escapes_live_env && !sig.has_env() && !sig.open_state {
                self.error(
                    Code::E0510,
                    node.span,
                    "closure escapes a live closure environment and requires '&env'",
                );
            }
            if sig.result_mode == Mode::Shared {
                let mut check_shared_return = |datum: &Datum| {
                    if datum.roots.is_empty()
                        || datum.roots.iter().any(|root| root.mode != Access::Shared)
                    {
                        self.error(
                            Code::E0528,
                            node.span,
                            "shared return requires an existing shared writer",
                        );
                    } else {
                        for origin in &datum.roots {
                            self.seed(&inner, Obligation::Retain(origin.region.source));
                        }
                    }
                };
                if implicit && inner.reachable {
                    check_shared_return(&output);
                }
                for ret_val in &inner.return_values {
                    check_shared_return(ret_val);
                }
            }
            if sig.result_mode == Mode::Ref {
                let mut check_ref_return = |datum: &Datum| {
                    if datum
                        .roots
                        .iter()
                        .any(|root| !root.new && root.mode == Access::Mut)
                    {
                        self.error(
                            Code::E0528,
                            node.span,
                            "a call-scoped writer cannot escape in a ref return",
                        );
                    }
                };
                if implicit && inner.reachable {
                    check_ref_return(&output);
                }
                for ret_val in &inner.return_values {
                    check_ref_return(ret_val);
                }
            }
            if sig.result_mode == Mode::New {
                if !all_returns_fresh {
                    self.error(
                        Code::E0546,
                        node.span,
                        "return does not have new qualification",
                    );
                }
                if sig.return_contained.is_empty() {
                    let leaks_live = |datum: &Datum| {
                        datum
                            .members
                            .values()
                            .flat_map(Datum::origins)
                            .any(|origin| !origin.new && origin.mode != Access::Immutable)
                    };
                    if (implicit && leaks_live(&output))
                        || inner.return_values.iter().any(leaks_live)
                    {
                        self.error(
                            Code::E0510,
                            node.span,
                            "anonymous '-> new' closure cannot return contained live 'ref' or '^mut' references without '-> new(...)'",
                        );
                    }
                }
            }
        }
        for (index, (decl, slot)) in used
            .iter()
            .filter_map(|&span| ledger.slots.get(&span).map(|slot| (span, slot)))
            .enumerate()
        {
            let mut value = ledger.loop_snapshot(&slot.value).into_owned();
            value.transform(&mut |origin| origin.new = false);
            if value.origins().any(|origin| origin.draft.is_some()) {
                self.error(
                    Code::E0607,
                    node.span,
                    "closure cannot capture a derive draft",
                );
            }
            let captured_ty = self
                .definition(decl)
                .and_then(|id| self.program.bindings.get(&id));
            let is_must_consume = captured_ty.is_some_and(|ty| self.program.is_must_consume(ty));
            if consumed_decls.contains(&decl) {
                value.clear_linear();
                value.transform(&mut |origin| {
                    origin.dependencies.clear();
                    origin.mode = Access::Immutable;
                });
            } else if is_must_consume {
                value.clear_linear();
                value.transform(&mut |origin| {
                    if origin.mode == Access::Immutable {
                        origin.mode = Access::Ref;
                    }
                    origin.call_scoped_access = true;
                });
            }
            if slot.variable {
                let mut cell = Datum::source(slot.decl, Access::Mut, false);
                cell.transform(&mut |origin| {
                    origin.region = Region::allocation(slot.decl);
                    origin.dependencies.insert(slot.decl.into());
                });
                cell.members.insert(Coordinate::Index("0".into()), value);
                value = cell;
            }
            closure
                .members
                .insert(Coordinate::Index(index.to_string()), value);
        }
        let mut consumed_any_linear = false;
        for &decl in &used {
            if ctx.in_function
                && decl.start < ctx.owner.start
                && !ctx.formals.contains(&Some(decl))
                && self
                    .definition(decl)
                    .is_some_and(|id| self.program.hir.definition(id).kind == DefinitionKind::Local)
            {
                self.seed(ctx, Obligation::ReadUp(decl));
            }
            let captured_ty = self
                .definition(decl)
                .and_then(|id| self.program.bindings.get(&id));
            let is_must_consume = captured_ty.is_some_and(|ty| self.program.is_must_consume(ty));
            if consumed_decls.contains(&decl) {
                consumed_any_linear = true;
                if let Some(outer_slot) = ledger.slots.get(&decl).cloned() {
                    let mut outer_val = outer_slot.value;
                    self.consume_linear(ctx, ledger, &mut outer_val);
                }
            } else if is_must_consume {
                let is_no_borrow = captured_ty.is_some_and(|ty| self.program.is_no_borrow_ty(ty));
                let is_var = ledger.slots.get(&decl).is_some_and(|slot| slot.variable);
                if is_no_borrow || is_var {
                    self.error(
                        Code::E0625,
                        node.span,
                        "closure cannot capture a consume-only or reassignable must-consume value",
                    );
                }
            }
            if !consumed_decls.contains(&decl)
                && ledger.slots.contains_key(&decl)
                && locals.has_direct_revocation(decl)
                && !ledger.has_direct_revocation(decl)
            {
                ledger.revoke(decl.into(), None);
                if ledger
                    .slots
                    .get(&decl)
                    .is_some_and(|slot| !slot.value.results().is_empty())
                {
                    self.error(
                        Code::E0720,
                        node.span,
                        "closure cannot capture an uninspected fallible result",
                    );
                } else if !is_must_consume {
                    self.error(
                        Code::E0553,
                        node.span,
                        "closure cannot consume a captured binding",
                    );
                }
            }
        }
        if consumed_any_linear
            || !consumed_decls.is_empty()
            || matches!(self.ty(node.span).base_ty(), Ty::Callable(cb) if cb.is_linear)
        {
            ledger.record_linear(&mut closure, node.span, false);
        }
        // Outside this enclosing body an escaped closure carries its
        // instantiated row, not the generic variables of its definition.
        let mut local_effects = BTreeSet::new();
        for rule in self
            .rules
            .iter()
            .skip(before)
            .filter(|rule| rule.conclusion.owner == inner.owner)
        {
            if rule.conclusion.guarded() {
                local_effects.insert(rule.conclusion.clone());
            }
            match &rule.conclusion.obligation {
                Obligation::Effect(effect) | Obligation::DirectEffect(effect) => {
                    closure.latent_effects.insert(effect.clone());
                }
                Obligation::Operation(operation) => {
                    closure
                        .latent_operations
                        .insert((operation.id, operation.effect.clone()));
                }
                Obligation::EffectVar(var) => {
                    closure.latent_effect_vars.insert(*var);
                }
                Obligation::DirectEffectVar(var) => {
                    closure.latent_direct_effect_vars.insert(*var);
                }
                Obligation::OpenEffect => {
                    closure.latent_open_effect = true;
                }
                Obligation::DirectOpenEffect => {
                    closure.latent_direct_open_effect = true;
                }
                Obligation::StatefulHandler => {
                    closure.live_callable_state = true;
                }
                Obligation::CtlHandler => {
                    closure.uses_ctl_handler = true;
                }
                _ => {}
            }
        }
        if !closure.members.is_empty() {
            closure.environments.insert(node.span);
            for root in &mut closure.roots {
                root.region = Region::allocation(node.span);
            }
            let bindings = used
                .into_iter()
                .map(|decl| {
                    let sources = std::iter::once(decl)
                        .chain(
                            ledger
                                .slots
                                .get(&decl)
                                .into_iter()
                                .flat_map(|slot| slot.value.root_dependencies()),
                        )
                        .collect();
                    (decl, sources)
                })
                .collect();
            closure.invocations.insert(inner.owner, bindings);
        }
        if let Some(modes) = self.closure_modes.get_mut(&node.span) {
            modes.local_effects = Some((ctx.owner, local_effects));
        }
        let allows_mut = matches!(self.ty(node.span).base_ty(), Ty::Callable(cb) if cb.is_up_mut());
        let allows_ref = allows_mut
            || matches!(self.ty(node.span).base_ty(), Ty::Callable(cb) if cb.is_up_ref());
        if allows_mut {
            self.check_up_mut_callable_datum(&closure, Some(node.span), node.span);
        }
        if obligations
            .state
            .iter()
            .any(|s| s.kind == StateKind::Detach && s.bindings.is_empty())
        {
            let mut check_ctx = ctx.clone();
            self.check_detach_callable_datum(
                &mut check_ctx,
                ledger,
                &closure,
                Some(node.span),
                super::DetachParamKind::Detach,
                allows_ref,
                allows_mut,
                false,
                false,
                &[],
                node.span,
            );
        }
        closure
    }
}
