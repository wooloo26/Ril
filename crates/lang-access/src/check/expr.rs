use super::*;

impl Analyzer<'_> {
    pub(super) fn statement(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: StmtId,
        tail: bool,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let node = ast.stmt(id);
        match &node.value.kind {
            StmtKind::Function(fun) => self.function(fun, ledger),
            StmtKind::Sub { items, .. } | StmtKind::ForeignUse { items, .. } => {
                for &item in items {
                    self.statement(ctx, ledger, item, false);
                }
            }
            StmtKind::Binding(binding) => {
                let lang_syntax::syntax::Binding {
                    pattern,
                    storage,
                    value,
                    fallback,
                    ..
                } = binding.as_ref();
                let Some(value_id) = value else {
                    return Datum::default();
                };
                let span = ast.expr(*value_id).span;
                let mut value = self.expr(ctx, ledger, *value_id);
                if let Some(ty_id) = binding.ty {
                    let declared_ty = self.ty(ast.ty(ty_id).span).clone();
                    let allows_mut = Self::param_is_up_mut(&declared_ty);
                    let allows_ref = allows_mut || Self::param_is_up_ref(&declared_ty);
                    if allows_mut {
                        self.check_up_mut_callable_datum(&value, Some(span), span);
                    }
                    if let Some(
                        kind @ (calls::DetachParamKind::Detach
                        | calls::DetachParamKind::DetachSlice),
                    ) = Self::param_detach_kind(&declared_ty)
                    {
                        self.check_detach_callable_datum(
                            ctx,
                            ledger,
                            &value,
                            Some(span),
                            kind,
                            allows_ref,
                            allows_mut,
                            false,
                            false,
                            &[],
                            span,
                        );
                    }
                }
                if let Some(adjustments) = self.program.receptions.get(&span) {
                    for adjustment in adjustments {
                        if !value.requires_new
                            || !Self::retarget(
                                &mut value,
                                &adjustment.path,
                                Access::from_mode(adjustment.mode),
                            )
                        {
                            self.error(
                                Code::E0522,
                                span,
                                "existing container members must retain their access modes",
                            );
                        }
                    }
                }
                if !ctx.reachable {
                    return Datum::default();
                }
                let site = BindingSite::Declaration;
                self.check_via_pattern(ctx, *pattern, storage.mode);
                if let Some(fallback) = fallback {
                    for (mut failed, _) in self.pattern_paths(ctx, ledger, *pattern, &value, false)
                    {
                        failed.consume_datum_linear(&value);
                        let mut failure = ctx.clone();
                        self.expr(&mut failure, &mut failed, *fallback);
                        ctx.return_values = failure.return_values;
                    }
                    if !self.bind_on_match(ctx, ledger, *pattern, storage, &value, site) {
                        ledger.no_continuation = true;
                        ctx.reachable = false;
                    }
                } else {
                    self.pattern_tests(ctx, ledger, *pattern, &value)
                        .inspect(ledger, true);
                    self.bind(ctx, ledger, *pattern, storage, value, site);
                }
            }
            StmtKind::With(handlers) => {
                self.handlers(ctx, ledger, handlers);
                if handlers.iter().any(|h| h.is_ctl) {
                    ctx.ctl_boundary = Some(node.span);
                }
            }
            StmtKind::WithCall { call, binding } => {
                let value = self.expr(ctx, ledger, *call);
                let target_call = match &self.ast(ctx.file).expr(*call).value {
                    Expr::Unary { op, value } if op.value == "^" => *value,
                    _ => *call,
                };
                let target_span = self.ast(ctx.file).expr(target_call).span;
                if let Some(effects) = self
                    .program
                    .effects
                    .with_call_effects
                    .get(&target_span)
                    .cloned()
                {
                    for eff in effects {
                        ctx.handled_effects.insert(eff.clone());
                        for op in self.effect_operations(&eff) {
                            ctx.outer_ctl_handlers.remove(&op);
                            ctx.handlers.insert(op, Datum::default());
                        }
                    }
                }
                if let Some(vars) = self
                    .program
                    .effects
                    .with_call_effect_vars
                    .get(&target_span)
                    .cloned()
                {
                    ctx.handled_effect_vars.extend(vars);
                }
                if let Some(pattern) = binding {
                    self.pattern_tests(ctx, ledger, *pattern, &value)
                        .inspect(ledger, true);
                    self.bind(
                        ctx,
                        ledger,
                        *pattern,
                        &Storage::default(),
                        value,
                        BindingSite::ScopedPattern,
                    );
                } else {
                    self.discard(ledger, &value);
                }
            }
            StmtKind::Defer { guard, body } => {
                let mut guard_decl: Option<Span> = None;
                let mut auto_disarm: Vec<LinearOccurrence> = Vec::new();
                let mut arm_ledger: Option<Ledger> = None;
                let pending: Vec<_> = ledger.pending_linear().cloned().collect();
                if ctx.reachable && !ctx.probing_defer {
                    if let Some(guard_name) = guard {
                        if let Some(target_def) = self.definition(guard_name.span) {
                            let def = self.program.hir.definition(target_def);
                            let decl = def.name.span;
                            if def.kind != DefinitionKind::Local {
                                self.error(
                                    Code::E0625,
                                    guard_name.span,
                                    "defer guard must name a local linear binding",
                                );
                            } else if let Some(slot) = ledger.slots.get(&decl) {
                                let guard_occs: Vec<_> =
                                    slot.value.all_linear().into_iter().collect();
                                if slot.variable {
                                    self.error(
                                        Code::E0625,
                                        guard_name.span,
                                        "defer guard cannot name a reassignable 'var' binding",
                                    );
                                } else if guard_occs.is_empty() {
                                    self.error(
                                        Code::E0625,
                                        guard_name.span,
                                        "defer guard must name a live must-consume linear binding",
                                    );
                                } else if guard_occs
                                    .iter()
                                    .any(|occ| ledger.linear_consumed.contains(occ))
                                {
                                    self.error(
                                        Code::E0549,
                                        guard_name.span,
                                        format!(
                                            "linear binding '{}' is already consumed",
                                            guard_name.value
                                        ),
                                    );
                                } else if guard_occs
                                    .iter()
                                    .any(|occ| ledger.linear_armed.contains_key(occ))
                                {
                                    self.error(
                                        Code::E0625,
                                        guard_name.span,
                                        format!(
                                            "linear binding '{}' is already guarded by an active defer",
                                            guard_name.value
                                        ),
                                    );
                                } else {
                                    let cp = self.checkpoint();
                                    let mut probe_ctx = ctx.clone();
                                    probe_ctx.probing_defer = true;
                                    probe_ctx.scope = node.span;
                                    probe_ctx.no_ctl = Some(node.span);
                                    probe_ctx.defers.clear();
                                    probe_ctx.reachable = true;
                                    let mut probe = ledger.clone();
                                    let _ = self.expr(&mut probe_ctx, &mut probe, *body);
                                    self.rollback(cp);
                                    let consumes_guard = guard_occs
                                        .iter()
                                        .all(|occ| probe.linear_consumed.contains(occ));
                                    let consumes_other = pending.iter().any(|occ| {
                                        !guard_occs.contains(occ)
                                            && probe.linear_consumed.contains(occ)
                                    });
                                    if !consumes_guard {
                                        self.error(
                                            Code::E0625,
                                            node.span,
                                            format!(
                                                "guarded 'defer({})' body must consume '{}' on every normal exit path",
                                                guard_name.value, guard_name.value
                                            ),
                                        );
                                    } else if consumes_other {
                                        self.error(
                                            Code::E0625,
                                            node.span,
                                            format!(
                                                "guarded 'defer({})' body cannot consume other outer linear bindings",
                                                guard_name.value
                                            ),
                                        );
                                    } else {
                                        for occ in &guard_occs {
                                            ledger.linear_armed.insert(occ.clone(), node.span);
                                            ledger
                                                .linear_auto_disarm
                                                .insert(occ.clone(), node.span);
                                        }
                                        guard_decl = Some(decl);
                                        auto_disarm = guard_occs;
                                        arm_ledger = Some(ledger.clone());
                                    }
                                }
                            } else {
                                self.error(
                                    Code::E0625,
                                    guard_name.span,
                                    "defer guard must name a live must-consume linear binding",
                                );
                            }
                        }
                    } else if !pending.is_empty() {
                        let cp = self.checkpoint();
                        let mut probe_ctx = ctx.clone();
                        probe_ctx.probing_defer = true;
                        probe_ctx.scope = node.span;
                        probe_ctx.no_ctl = Some(node.span);
                        probe_ctx.defers.clear();
                        probe_ctx.reachable = true;
                        let mut probe = ledger.clone();
                        let _ = self.expr(&mut probe_ctx, &mut probe, *body);
                        self.rollback(cp);
                        for occ in pending {
                            if probe.linear_consumed.contains(&occ) {
                                ledger.linear_armed.insert(occ, node.span);
                            }
                        }
                    }
                }
                ctx.defers.push(DeferredAction {
                    expr: *body,
                    span: node.span,
                    file: ctx.file,
                    handlers: ctx.handlers.clone(),
                    handled_effects: ctx.handled_effects.clone(),
                    holds_len: ledger.holds.len(),
                    ctl_boundary: ctx.ctl_boundary,
                    guard_decl,
                    auto_disarm,
                    arm_ledger,
                });
            }
            StmtKind::Expr(expr) => {
                let value = self.expr(ctx, ledger, *expr);
                if tail {
                    return value;
                }
                self.discard(ledger, &value);
            }
            StmtKind::Type(_)
            | StmtKind::Effect { .. }
            | StmtKind::EffectAlias { .. }
            | StmtKind::ModuleForbids(_)
            | StmtKind::Import(_)
            | StmtKind::Error => {}
        }
        Datum::default()
    }

    fn record_hole_access(&mut self, ctx: &Context, ledger: &Ledger, span: Span) {
        let return_mode = match ctx.expected {
            Mode::Plain => None,
            Mode::New => Some("new".to_owned()),
            Mode::Ref | Mode::Shared | Mode::Via => {
                let prefix = match ctx.expected {
                    Mode::Ref => "ref",
                    Mode::Shared => "^mut",
                    _ => "via",
                };
                let src_names: Vec<String> = ctx
                    .returns
                    .iter()
                    .filter_map(|&decl| {
                        self.definition(decl)
                            .map(|id| self.program.hir.definition(id).name.value.clone())
                    })
                    .filter(|s| !s.is_empty())
                    .collect();
                if src_names.is_empty() {
                    Some(prefix.to_owned())
                } else {
                    Some(format!("{prefix}({})", src_names.join(" | ")))
                }
            }
            Mode::Mut => Some("mut".to_owned()),
        };

        let mut pending_linear = Vec::new();
        for occ in ledger.pending_linear() {
            let label = ledger
                .slots
                .iter()
                .find(|(_, slot)| slot.value.all_linear().contains(occ))
                .and_then(|(&decl, _)| {
                    let id = self.definition(decl)?;
                    let name = &self.program.hir.definition(id).name.value;
                    let ty = self
                        .program
                        .bindings
                        .get(&id)
                        .map(|t| format!(": {}", t.display(&self.program.hir)))
                        .unwrap_or_default();
                    Some(format!("{name}{ty}"))
                })
                .unwrap_or_else(|| {
                    let ty = self.ty(occ.span);
                    if matches!(ty, Ty::Unknown) {
                        "linear value".to_owned()
                    } else {
                        ty.display(&self.program.hir).to_string()
                    }
                });
            if !pending_linear.contains(&label) {
                pending_linear.push(label);
            }
        }

        let mut uninspected_results = Vec::new();
        for occ in ledger.pending_results() {
            let label = ledger
                .slots
                .iter()
                .find(|(_, slot)| slot.value.results().contains(occ))
                .and_then(|(&decl, _)| {
                    let id = self.definition(decl)?;
                    let name = &self.program.hir.definition(id).name.value;
                    let ty = self
                        .program
                        .bindings
                        .get(&id)
                        .map(|t| format!(": {}", t.display(&self.program.hir)))
                        .unwrap_or_default();
                    Some(format!("{name}{ty}"))
                })
                .unwrap_or_else(|| {
                    let ty = self.ty(occ.span);
                    if matches!(ty, Ty::Unknown) {
                        "fallible result".to_owned()
                    } else {
                        ty.display(&self.program.hir).to_string()
                    }
                });
            if !uninspected_results.contains(&label) {
                uninspected_results.push(label);
            }
        }

        let mut handled_effects: Vec<String> = ctx.handled_effects.iter().cloned().collect();
        for op in ctx.handlers.keys() {
            if !handled_effects.contains(&op.effect) {
                handled_effects.push(op.effect.clone());
            }
        }
        handled_effects.sort();
        handled_effects.dedup();

        let active_region = match ctx.active_region {
            AllocRegion::Local { .. } => Some("inside Sys::Arena::scoped".to_owned()),
            _ => None,
        };

        self.hole_contexts.insert(
            span,
            crate::HoleAccessInfo {
                return_mode,
                pending_linear,
                uninspected_results,
                handled_effects,
                in_defer: ctx.no_ctl.is_some(),
                active_region,
                no_profile: self.no.names(),
            },
        );
    }

    pub(super) fn expr(&mut self, ctx: &mut Context, ledger: &mut Ledger, id: ExprId) -> Datum {
        self.expr_with_truth(ctx, ledger, id, None)
    }

    pub(super) fn expr_with_truth(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        truth: Option<bool>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let node = ast.expr(id);
        let span = node.span;
        if let Some((base, steps)) = ast.navigation_chain(id) {
            let value = self.navigate(ctx, ledger, base, &steps, span);
            self.record_via_callable_coercion(ctx, span, &value);
            return value;
        }
        let mut value = match &node.value {
            Expr::Path(path) => self.read(ctx, ledger, path),
            Expr::Unary { op, value } => {
                let operand_truth = if op.value == "!" {
                    truth.map(|truth| !truth)
                } else {
                    None
                };
                let mut value = self.expr_with_truth(ctx, ledger, *value, operand_truth);
                match op.value.as_str() {
                    "ref" => {
                        let requires_new = value.requires_new;
                        for root in &mut value.roots {
                            root.fix_mode(Access::Ref);
                            root.new &= requires_new;
                        }
                        value.requires_new = false;
                    }
                    "^mut" => {
                        let closure_with_writer = value.creates_environment()
                            && value.origins().any(|origin| origin.mode.writes());
                        if !value.writers() && !closure_with_writer {
                            self.error(Code::E0520, span, "sharing requires writable authority");
                        }
                        self.require_schema(ctx, &value, SchemaRequirement::Writable);
                        let requires_new = value.requires_new;
                        for root in &mut value.roots {
                            root.new &= requires_new || root.explicit_share;
                            root.fix_mode(Access::Shared);
                            root.explicit_share = true;
                        }
                        value.requires_new = false;
                    }
                    "^" => {
                        if !ctx.defers.is_empty() && ctx.reachable && !ctx.probing_defer {
                            let mut err_ledger = ledger.clone();
                            err_ledger.consume_datum_linear(&value);
                            let mut err_ctx = ctx.clone();
                            self.run_defers(&mut err_ctx, &mut err_ledger, 0);
                            self.check_linear(&err_ledger, &BTreeSet::new());
                        }
                        value = self.propagated(ctx, ledger, value, op.span);
                    }
                    _ => value = Datum::default(),
                }
                value
            }
            Expr::Binary { op, left, right } => {
                self.check_binary_expr(ctx, ledger, op, *left, *right, span, truth)
            }
            Expr::Record { fields, spread, .. } => {
                self.check_record_expr(ctx, ledger, fields, *spread, span)
            }
            Expr::MappedRecord {
                pattern,
                value: body,
                ..
            } => self.eval_mapped_record_access(ctx, ledger, *pattern, *body, span),
            Expr::MappedTuple {
                pattern,
                value: body,
                ..
            } => self.eval_mapped_tuple_access(ctx, ledger, *pattern, *body, span),
            Expr::DynamicMember { args, .. } => {
                if let Some(target) = self.program.staging.concrete_dynamic_targets.get(&span)
                    && matches!(
                        self.program.hir.definition(*target).kind,
                        DefinitionKind::Function | DefinitionKind::Primitive(_)
                    )
                {
                    if let Some(args) = args {
                        self.call(ctx, ledger, id, args, span)
                    } else {
                        self.read_span(ctx, ledger, self.program.hir.definition(*target).name.span)
                    }
                } else {
                    self.eval_dynamic_member_access(ctx, ledger, id, args.as_deref(), span)
                }
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                self.check_sequence_expr(ctx, ledger, items, span)
            }
            Expr::ArrayComp {
                mode,
                pattern,
                source,
                body,
                ..
            } => self.check_array_comp(ctx, ledger, (*mode, *pattern, *source, *body), span),
            Expr::MapComp {
                mode,
                pattern,
                source,
                key,
                value,
                ..
            } => self.check_map_comp(ctx, ledger, (*mode, *pattern, *source, *key, *value), span),
            Expr::Map(entries) => self.check_map_expr(ctx, ledger, entries, span),
            Expr::Raw { base, .. } => {
                let value = self.expr(ctx, ledger, *base);
                let base_span = ast.expr(*base).span;
                if self.program.is_must_consume(self.ty(span))
                    && value
                        .roots
                        .iter()
                        .any(|r| r.mode == Access::Ref || r.call_scoped_access)
                {
                    self.error(
                        Code::E0553,
                        span,
                        "cannot unwrap a must-consume payload through ref or mut access",
                    );
                }
                if self.program.is_value(self.ty(span))
                    && self.program.is_must_consume(self.ty(base_span))
                    && value.roots.iter().any(|r| r.mode == Access::Mut)
                {
                    self.mutate(ctx, ledger, &value, span);
                }
                self.finalize_immutable_projection(&value, value.clone(), self.ty(span), span)
            }
            Expr::Member { base, member, .. } => {
                let value = self.expr(ctx, ledger, *base);
                if self.program.is_must_consume(self.ty(span)) {
                    self.error(
                        Code::E0553,
                        span,
                        "must-consume field cannot be projected directly; destructure its container",
                    );
                }
                let coordinate = self.coordinate(ctx, ledger, member);
                let (mode, variable) = self.schema_mode(self.ty(ast.expr(*base).span), &coordinate);
                let mode = if variable && self.program.is_value(self.ty(span)) {
                    Mode::Mut
                } else {
                    mode
                };
                let mut projected =
                    self.project_observed(ctx, ledger, &value, (coordinate, mode, span));
                let invariant_ty = match ast.expr(*base).value {
                    Expr::Raw {
                        base: raw_base,
                        safe: false,
                    } => self.ty(ast.expr(raw_base).span),
                    _ => self.ty(ast.expr(*base).span),
                };
                if value.origins().any(|origin| origin.draft.is_some())
                    && let Ty::Adt(adt) = invariant_ty
                    && self.program.has_type_invariants(adt.definition)
                {
                    projected.transform(&mut |origin| {
                        origin.draft = None;
                        origin.mode = Access::Immutable;
                    });
                }
                projected
            }
            Expr::Index { base, index, safe } => {
                let value = self.expr(ctx, ledger, *base);
                self.expr(ctx, ledger, *index);
                let ty = self.ty(ast.expr(*base).span);
                let elem_linear = match ty {
                    Ty::Array(item) => self.program.is_must_consume(&item.ty),
                    Ty::Map(_, item) => self.program.is_must_consume(&item.ty),
                    _ => self.program.is_must_consume(self.ty(span)),
                };
                if elem_linear {
                    self.error(
                        Code::E0553,
                        span,
                        "cannot index or slice a container of must-consume values; use destructive extraction",
                    );
                }
                let projected_ty = if *safe {
                    self.ty(span)
                        .as_option(&self.program.hir)
                        .cloned()
                        .unwrap_or_else(|| self.ty(span).clone())
                } else {
                    self.ty(span).clone()
                };
                let mut projected = self.project_index_with_ty(
                    ctx,
                    ledger,
                    &value,
                    (ty, *index, span),
                    &projected_ty,
                );
                if ctx.reachable
                    && !*safe
                    && let Some(trav) = &ctx.recur_traversal
                    && let Expr::Path(base_path) = &ast.expr(*base).value
                    && self.declaration(base_path.span) == Some(trav.coll_decl)
                    && let Expr::Path(index_path) = &ast.expr(*index).value
                    && self.declaration(index_path.span) == Some(trav.lo_decl)
                {
                    projected.clear_all_results();
                    projected = results::receive_results(
                        self.program,
                        self.hir_scope(ctx),
                        ledger,
                        self.ty(span),
                        projected,
                        span,
                    );
                    let samples = projected.results();
                    if !samples.is_empty() {
                        ledger.register_result_samples(&samples, &trav.collections);
                        if let Some(owner) = ctx.recur_owner {
                            self.recur_traversal_samples
                                .entry(owner)
                                .or_default()
                                .extend(samples);
                        }
                    }
                }
                if *safe {
                    let is_live = projected.requires_new
                        || projected.origins().any(|o| {
                            o.mode != Access::Immutable
                                || o.forwarded_mode().is_some()
                                || o.callback_result.is_some()
                        })
                        || !projected.all_linear().is_empty()
                        || !projected.results().is_empty();
                    let mut wrapped = if is_live {
                        let mut d = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                        d.requires_new = projected.requires_new;
                        d.trivially_fresh = false;
                        d
                    } else {
                        Datum::immutable_alloc(span, ctx.active_region)
                    };
                    wrapped
                        .members
                        .insert(Coordinate::Index("0".into()), projected);
                    wrapped
                } else {
                    projected
                }
            }
            Expr::Block {
                statements,
                helpers,
            } => self.check_block_expr(ctx, ledger, statements, helpers, span),
            Expr::Derive {
                base, draft, body, ..
            } => self.check_derive_expr(ctx, ledger, *base, draft, *body, span),
            Expr::If { .. } => self.check_if_access(ctx, ledger, id, None),
            Expr::Per {
                is_meta,
                source,
                mode,
                pattern,
                state,
                body,
                exit,
                ..
            } => self.check_per_loop(
                ctx,
                ledger,
                (*is_meta, *source, *mode, *pattern),
                state.as_deref(),
                *body,
                *exit,
                span,
            ),
            Expr::Loop {
                inits, body, exit, ..
            } => self.check_loop_access(ctx, ledger, inits, *body, *exit, span),
            Expr::RecurJump { args } => self.check_recur_jump(ctx, ledger, args, span),
            Expr::Match { .. } => self.check_match_access(ctx, ledger, id, None),
            Expr::GuardMatch { .. } => self.check_guard_match_access(ctx, ledger, id, None),
            Expr::Call { callee, args } => self.call(ctx, ledger, *callee, args, span),
            Expr::Wrap { path, args } => self.wrap(ctx, ledger, path, args, span),
            Expr::Pipeline {
                value,
                pipe_span,
                mode,
                mode_span,
                target,
                propagate,
            } => {
                if matches!(ast.expr(*target).value, Expr::Wrap { .. }) {
                    self.expr(ctx, ledger, *value);
                    Datum::default()
                } else {
                    let mut args = vec![lang_syntax::syntax::Argument {
                        value: *value,
                        mode: *mode,
                        mode_span: *mode_span,
                        pipe_span: Some(*pipe_span),
                        name: None,
                    }];
                    let callee = if let Expr::Call { callee, args: rest } = &ast.expr(*target).value
                    {
                        args.extend(rest.iter().cloned());
                        *callee
                    } else {
                        *target
                    };
                    let result = self.call(ctx, ledger, callee, &args, span);
                    if propagate.is_some() {
                        self.propagated(ctx, ledger, result, span)
                    } else {
                        result
                    }
                }
            }
            Expr::Transfer {
                kind: Transfer::Leave,
                value,
            } => self.check_loop_break(ctx, ledger, *value, span),
            Expr::Transfer {
                kind: Transfer::Onward,
                value,
            } => self.check_loop_continue(ctx, ledger, *value, span),
            Expr::Transfer {
                kind: Transfer::Return,
                value,
            } => {
                let prior_slots = ctx.caller_slots.clone();
                let mut value = value
                    .map(|expr| {
                        self.eval_exit_expr(
                            ctx,
                            ledger,
                            expr,
                            ExitContext {
                                prior_slots: &prior_slots,
                                prior_holds: 0,
                                prior_defers: 0,
                                exiting_function: true,
                                tail_return: false,
                                in_tail_branch: false,
                            },
                        )
                    })
                    .unwrap_or_default();
                if ctx.reachable {
                    self.record_via_callable_coercion(ctx, span, &value);
                    self.run_defers_with_escaping(ctx, ledger, 0, &[&value]);
                    self.check_live(
                        ctx,
                        ledger,
                        &value,
                        span,
                        "returned value was consumed by defer",
                    );
                    ledger.holds.clear();
                    self.try_promote_exit_new(ctx, ledger, &mut value, &prior_slots, 0, true);
                    self.returned(ctx, ledger, value, span);
                    self.check_results(ledger, &BTreeSet::new());
                    self.check_linear(ledger, &BTreeSet::new());
                }
                ledger.no_continuation = true;
                Datum::default()
            }
            Expr::TailJump { target, args } => {
                self.tail_jump(ctx, ledger, target, args, span);
                Datum::default()
            }
            Expr::Closure { .. } => self.closure(ctx, ledger, id, false),
            Expr::Cast { value, .. } => self.expr(ctx, ledger, *value),
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let lang_syntax::syntax::StringPart::Interpolation(expr) = part {
                        self.expr(ctx, ledger, *expr);
                    }
                }
                Datum::default()
            }
            Expr::Range { start, end, .. } => {
                for &id in start.iter().chain(end) {
                    self.expr(ctx, ledger, id);
                }
                Datum::default()
            }
            Expr::In { value, target, .. } => {
                self.expr(ctx, ledger, *value);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        for &id in start.iter().chain(end) {
                            self.expr(ctx, ledger, id);
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(target_expr) => {
                        self.expr(ctx, ledger, *target_expr);
                    }
                }
                Datum::default()
            }
            Expr::Meta(inner) => self.eval_meta_access(ctx, *inner, span),
            Expr::Accessor(segments) => self.check_accessor_expr(ctx, ledger, segments, span),
            Expr::Quote(_) | Expr::Literal(_) | Expr::Unit => Datum::default(),
            Expr::Hole => {
                if ctx.reachable && !ctx.probing_defer {
                    self.record_hole_access(ctx, ledger, span);
                }
                ledger.no_continuation = true;
                Datum::default()
            }
        };
        ctx.reachable &= !ledger.no_continuation;
        if ctx.reachable
            && self.program.is_must_inspect(self.ty(span))
            && !value.has_root_result()
            && !matches!(node.value, Expr::Path(_))
        {
            ledger.record_result(&mut value, span);
        }
        if ctx.reachable
            && !ctx.probing_defer
            && self.program.is_must_consume(self.ty(span))
            && value
                .all_linear()
                .iter()
                .all(|occ| ledger.linear_consumed.contains(occ))
            && (matches!(
                &node.value,
                Expr::Call { .. }
                    | Expr::Wrap { .. }
                    | Expr::Pipeline { .. }
                    | Expr::Record { .. }
                    | Expr::Tuple(_)
            ) || matches!(&node.value, Expr::Array(items) if !items.is_empty())
                || matches!(&node.value, Expr::Map(entries) if !entries.is_empty()))
        {
            ledger.record_linear(
                &mut value,
                span,
                matches!(self.ty(span), Ty::Array(_) | Ty::Map(..)),
            );
        }
        let expr_ty = self.ty(span);
        if self.program.is_value(expr_ty)
            && !self.program.is_must_consume(expr_ty)
            && value.token_region.is_none()
        {
            value.roots.clear();
            value.members.clear();
            value.requires_new = false;
            value.trivially_fresh = false;
        } else if self.program.is_writable(expr_ty) == Some(false)
            && !self.program.is_must_consume(expr_ty)
            && value.token_region.is_none()
            && !(matches!(expr_ty.erased_base(), Ty::Callable(_))
                && (value.creates_environment()
                    || value.live_callable_state
                    || value.origins().any(|o| o.mode != Access::Immutable)))
        {
            value.requires_new = false;
            value.trivially_fresh = false;
            if !matches!(expr_ty.erased_base(), Ty::Callable(_))
                && !value.origins().any(|origin| origin.draft.is_some())
            {
                for root in &mut value.roots {
                    root.new = false;
                    root.fix_mode(Access::Immutable);
                }
            }
        }
        if matches!(
            node.value,
            Expr::Member { .. }
                | Expr::Raw { .. }
                | Expr::Index { .. }
                | Expr::Call { .. }
                | Expr::Wrap { .. }
                | Expr::Pipeline { .. }
        ) {
            for root in &mut value.roots {
                root.explicit_share = false;
                root.from_variable = false;
            }
        }
        self.record_via_callable_coercion(ctx, span, &value);
        ledger.stamp(&mut value);
        value
    }

    pub(super) fn record_via_callable_coercion(
        &mut self,
        ctx: &Context,
        span: Span,
        value: &Datum,
    ) {
        if ctx.reachable
            && !ctx.probing_defer
            && let Some(expected_modes) = self.program.via_callable_coercions.get(&span)
        {
            let mut targets = Vec::new();
            let mut opaque = value.roots.is_empty();
            for root in &value.roots {
                if !root.region.selection.is_empty() || root.storage_read.is_some() {
                    opaque = true;
                } else {
                    targets.push(root.region.source);
                }
            }
            self.via_callable_coercions
                .push(domains::ViaCallableCoercion {
                    site: span,
                    targets,
                    opaque,
                    expected_modes: expected_modes.clone(),
                });
        }
    }

    pub(super) fn read(&mut self, ctx: &Context, ledger: &Ledger, path: &Path) -> Datum {
        self.read_span(ctx, ledger, path.span)
    }

    pub(super) fn consume_dbm_drained_containers(&self, ledger: &mut Ledger, branch_span: Span) {
        if let Some(decls) = self.program.proofs.drained_containers.get(&branch_span) {
            for &decl in decls {
                if let Some(slot) = ledger.slots.get(&decl).cloned() {
                    for occ in slot.value.all_linear() {
                        if occ.is_collection {
                            ledger.linear_consumed.insert(occ);
                        }
                    }
                }
            }
        }
    }

    pub(super) fn ty_contains_ctl(program: &TypedProgram, ty: &Ty) -> bool {
        fn walk(program: &TypedProgram, ty: &Ty, seen: &mut BTreeSet<DefinitionId>) -> bool {
            match ty {
                Ty::Refined(base, _) => walk(program, base, seen),
                Ty::Array(item) => walk(program, &item.ty, seen),
                Ty::Map(k, v) => walk(program, k, seen) || walk(program, &v.ty, seen),
                Ty::Set(e) => walk(program, e, seen),
                Ty::Tuple(items) => items.iter().any(|m| walk(program, &m.ty, seen)),
                Ty::Record(fields, _) => fields.values().any(|m| walk(program, &m.ty, seen)),
                Ty::Adt(adt) => {
                    if program.hir.is_ctl_type(adt.definition) {
                        return true;
                    }
                    if adt.arguments.is_empty()
                        && program.adts.non_generic_known.contains(&adt.definition)
                        && !program
                            .adts
                            .non_generic_carries_callable
                            .contains(&adt.definition)
                    {
                        return false;
                    }
                    if !seen.insert(adt.definition) {
                        return false;
                    }
                    let res = program
                        .nominal_layout_ref(adt)
                        .is_some_and(|rep| walk(program, &rep, seen))
                        || adt.arguments.iter().any(|arg| {
                            matches!(arg, lang_ty::GenericValue::Type(inner) if walk(program, inner, seen))
                        })
                        || program.sum_variants_ref(adt).is_some_and(|variants| {
                            variants
                                .values()
                                .flatten()
                                .any(|p| walk(program, p, seen))
                        });
                    if !adt.arguments.is_empty() {
                        seen.remove(&adt.definition);
                    }
                    res
                }
                _ => false,
            }
        }
        walk(program, ty, &mut BTreeSet::new())
    }

    pub(super) fn read_span(&mut self, ctx: &Context, ledger: &Ledger, span: Span) -> Datum {
        let Some(id) = self.definition(span) else {
            return Datum::default();
        };
        if self.program.staging.meta_parameters.contains(&id) {
            return Datum::default();
        }
        let definition = self.program.hir.definition(id);
        let decl = definition.name.span;
        if definition.kind == DefinitionKind::Constant
            && self.program.is_must_consume(self.ty(span))
        {
            return Datum::source(span, Access::Ref, false);
        }
        if let Some(slot) = ledger.slots.get(&decl) {
            self.check_live(
                ctx,
                ledger,
                &slot.value,
                span,
                "must-consume linear value was already consumed",
            );
            if ctx.in_function
                && decl.start < ctx.owner.start
                && !ctx.formals.contains(&Some(decl))
                && definition.kind == DefinitionKind::Local
            {
                if let Some(modes) = &ctx.capture_modes
                    && !modes.contains_key(&decl)
                    && let Some(ty) = self.program.bindings.get(&id)
                {
                    if self.program.is_must_consume(ty) {
                        self.error(
                            Code::E0625,
                            span,
                            "named local function cannot capture a must-consume value",
                        );
                    }
                    if ty.contains_any_open_effect_callable() {
                        self.error(
                            Code::E0547,
                            span,
                            "named local function cannot capture an open-effect callable via '&up(...)'; pass it as a parameter, use a closure, or declare '<@E>'",
                        );
                    }
                }
                self.seed(ctx, Obligation::ReadUp(decl));
            }
            let mut value = slot.value.clone();
            ctx.mark_capture(slot, &mut value);
            for root in &mut value.roots {
                root.explicit_share = false;
                root.from_variable = slot.variable;
                root.anchor_scopes.clear();
                root.anchor_scopes.extend(self.binding_scopes.get(&decl));
            }
            value
        } else if matches!(definition.kind, DefinitionKind::Variant(_))
            && matches!(self.ty(span), Ty::Adt(adt) if adt.kind == AdtKind::Sum)
        {
            let mut value = if self.program.is_value(self.ty(span)) {
                Datum::default()
            } else if self.program.is_writable(self.ty(span)) == Some(false) {
                Datum::immutable_alloc(span, ctx.active_region)
            } else {
                let mut d = Datum::immutable_alloc(span, ctx.active_region);
                d.set_trivially_fresh(true);
                d
            };
            value.set_variant(&definition.name.value);
            value
        } else if (!self.program.is_value(self.ty(span))
            || self.program.is_must_consume(self.ty(span)))
            && matches!(
                self.program.hir.definition(id).kind,
                DefinitionKind::Constant | DefinitionKind::Function | DefinitionKind::Primitive(_)
            )
        {
            if definition.kind == DefinitionKind::Function {
                let captures = self.named_outer_captures(id, ledger);
                let has_writable_capture = captures.iter().any(|(&binding, declared)| {
                    declared.is_some_and(|(variable, mode)| {
                        variable || matches!(mode, Mode::Mut | Mode::Shared)
                    }) || (declared.is_none()
                        && ledger
                            .slots
                            .get(&binding)
                            .is_some_and(|slot| slot.variable || slot.value.writers()))
                });
                let new =
                    !captures.is_empty() && (ctx.expected == Mode::New || has_writable_capture);
                let mut value = Datum::source(
                    if captures.is_empty() { decl } else { span },
                    if new { Access::Mut } else { Access::Immutable },
                    new,
                );
                for root in &mut value.roots {
                    root.snapshot_provider = Some(decl);
                    root.function_instance =
                        self.program.has_generic_arguments(span).then_some(span);
                }
                value.live_callable_state = self.named_value_has_live_state(id, ctx, ledger);
                if let Some(op) = self.operation(id, span) {
                    value.latent_operations.insert((op.id, op.effect));
                }
                if !captures.is_empty() {
                    let mut bindings = BTreeMap::new();
                    for (index, (&binding, &declared)) in captures.iter().enumerate() {
                        if ctx.in_function
                            && binding.start < ctx.owner.start
                            && !ctx.formals.contains(&Some(binding))
                            && self.definition(binding).is_some_and(|def_id| {
                                self.program.hir.definition(def_id).kind == DefinitionKind::Local
                            })
                        {
                            self.seed(ctx, Obligation::ReadUp(binding));
                        }
                        let Some(slot) = ledger.slots.get(&binding) else {
                            continue;
                        };
                        let mut cap = ledger.loop_snapshot(&slot.value).into_owned();
                        cap.transform(&mut |origin| origin.new = false);
                        if cap.origins().any(|origin| origin.draft.is_some()) {
                            self.error(Code::E0607, span, "closure cannot capture a derive draft");
                        }
                        let is_ref_only = matches!(declared, Some((false, Mode::Ref)));
                        if is_ref_only {
                            for root in &mut cap.roots {
                                root.fix_mode(Access::Ref);
                            }
                        } else if matches!(declared, Some((_, Mode::Shared))) {
                            for root in &mut cap.roots {
                                root.fix_mode(Access::Shared);
                            }
                        } else if slot.variable {
                            let mut cell = Datum::source(slot.decl, Access::Mut, false);
                            cell.transform(&mut |origin| {
                                origin.region = Region::allocation(slot.decl);
                                origin.dependencies.insert(slot.decl.into());
                            });
                            cell.members.insert(Coordinate::Index("0".into()), cap);
                            cap = cell;
                        }
                        value
                            .members
                            .insert(Coordinate::Index(index.to_string()), cap);
                        let sources = std::iter::once(binding)
                            .chain(slot.value.root_dependencies())
                            .collect();
                        bindings.insert(binding, sources);
                    }
                    value.environments.insert(span);
                    for root in &mut value.roots {
                        root.region = Region::allocation(span);
                    }
                    value.invocations.insert(decl, bindings);
                }
                value
            } else if definition.kind == DefinitionKind::Constant
                && self.program.is_must_consume(self.ty(span))
            {
                Datum::source(span, Access::Ref, false)
            } else {
                Datum::source(decl, Access::Immutable, false)
            }
        } else {
            Datum::default()
        }
    }

    fn eval_mapped_record_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        pattern: lang_syntax::syntax::PatternId,
        body: ExprId,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let writable = self.program.is_writable(self.ty(span)) == Some(true);
        let mut record = if writable {
            Datum::source_in(span, Access::Mut, true, ctx.active_region)
        } else {
            Datum::immutable_alloc(span, ctx.active_region)
        };
        let mut local_ledger = Box::new(ledger.clone());
        let prior: BTreeSet<_> = local_ledger.slots.keys().copied().collect();
        let plain = lang_syntax::syntax::Storage::default();
        self.bind(
            ctx,
            &mut local_ledger,
            pattern,
            &plain,
            Datum::default(),
            super::BindingSite::ScopedPattern,
        );
        let val_span = ast.expr(body).span;
        let mut datum = self.expr(ctx, &mut local_ledger, body);
        if self.program.is_must_consume(self.ty(val_span)) {
            self.consume_linear(ctx, &mut local_ledger, &mut datum);
        }
        let access = self.member_schema(span, &Coordinate::Dynamic).0;
        let datum = self.receive_member(ctx, &local_ledger, datum, access, val_span);
        record.members.insert(Coordinate::Dynamic, datum);
        local_ledger.slots.retain(|id, _| prior.contains(id));
        *ledger = *local_ledger;
        record
    }

    #[inline(never)]
    fn eval_mapped_tuple_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        pattern: lang_syntax::syntax::PatternId,
        body: ExprId,
        span: Span,
    ) -> Datum {
        if self
            .program
            .staging
            .concrete_mapped
            .get(&span)
            .is_some_and(Vec::is_empty)
        {
            return Datum::default();
        }
        let ast = self.ast(ctx.file);
        let writable = self.program.is_writable(self.ty(span)) == Some(true);
        let mut tuple = if writable {
            Datum::source_in(span, Access::Mut, true, ctx.active_region)
        } else {
            Datum::immutable_alloc(span, ctx.active_region)
        };
        let mut local_ledger = Box::new(ledger.clone());
        let prior: BTreeSet<_> = local_ledger.slots.keys().copied().collect();
        let plain = lang_syntax::syntax::Storage::default();
        self.bind(
            ctx,
            &mut local_ledger,
            pattern,
            &plain,
            Datum::default(),
            super::BindingSite::ScopedPattern,
        );
        let val_span = ast.expr(body).span;
        let mut datum = self.expr(ctx, &mut local_ledger, body);
        if self.program.is_must_consume(self.ty(val_span)) {
            self.consume_linear(ctx, &mut local_ledger, &mut datum);
        }
        let access = self.member_schema(span, &Coordinate::Dynamic).0;
        let datum = self.receive_member(ctx, &local_ledger, datum, access, val_span);
        tuple.members.insert(Coordinate::Dynamic, datum);
        local_ledger.slots.retain(|id, _| prior.contains(id));
        *ledger = *local_ledger;
        tuple
    }

    #[inline(never)]
    fn eval_dynamic_member_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        expr: ExprId,
        args: Option<&[lang_syntax::syntax::Argument]>,
        span: Span,
    ) -> Datum {
        let candidates = self.program.pending_function_targets(span);
        if !candidates.is_empty() {
            let before = ledger.clone();
            let mut alternatives = Vec::new();
            let mut output = None;
            for id in candidates {
                let mut branch = before.clone();
                let value = if let Some(args) = args {
                    self.call_target(ctx, &mut branch, expr, args, span, Some(id))
                } else {
                    self.read_span(ctx, &branch, self.program.hir.definition(id).name.span)
                };
                if !branch.no_continuation {
                    output = Some(match output {
                        Some(old) => value.joined(old),
                        None => value,
                    });
                    alternatives.push(branch);
                }
            }
            ledger.merge(&before, &alternatives);
            return output.unwrap_or_default();
        }
        let ast = self.ast(ctx.file);
        let mut eval_spans = Vec::new();
        let mut eval_modes = Vec::new();
        let mut evaluated = Vec::new();
        if let Some(args) = args {
            for (i, arg) in args.iter().enumerate() {
                let arg_span = ast.expr(arg.value).span;
                let mut datum = self.expr(ctx, ledger, arg.value);
                let was_fresh = datum.requires_new;
                if self.program.is_must_consume(self.ty(arg_span)) {
                    self.consume_linear(ctx, ledger, &mut datum);
                }
                let datum = self.receive_member(ctx, ledger, datum, Access::Immutable, arg_span);
                eval_spans.push(arg_span);
                eval_modes.push((arg.mode, was_fresh));
                evaluated.push((Coordinate::Index(i.to_string()), datum));
            }
        }
        let arg_refs: Vec<(Mode, &Datum, bool)> = eval_modes
            .iter()
            .zip(&evaluated)
            .map(|(&(m, f), (_, d))| (m, d, f))
            .collect();
        let (req_new, triv_fresh) =
            self.sum_variant_freshness(self.ty(span), &eval_spans, &arg_refs, false, false);
        let mut result = if req_new {
            Datum::source_in(span, Access::Mut, true, ctx.active_region)
        } else {
            let mut d = Datum::immutable_alloc(span, ctx.active_region);
            d.set_trivially_fresh(triv_fresh);
            d
        };
        for (coord, datum) in evaluated {
            result.members.insert(coord, datum);
        }
        result
    }

    #[inline(never)]
    fn eval_meta_access(&mut self, ctx: &Context, inner: ExprId, span: Span) -> Datum {
        let mut meta_ctx = ContextInner::new(span);
        meta_ctx.file = ctx.file;
        meta_ctx.hir_scope = ctx.hir_scope;
        meta_ctx.runtime = false;
        let mut meta_ledger = Box::new(Ledger::default());
        let _ = self.expr(&mut meta_ctx, &mut meta_ledger, inner);
        self.check_linear(&meta_ledger, &BTreeSet::new());
        self.snapshot_value(span)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_binary_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        op: &lang_syntax::syntax::Name,
        left: ExprId,
        right: ExprId,
        span: Span,
        truth: Option<bool>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        // These predicate outcomes require both operands to be evaluated.
        let both = matches!(
            (op.value.as_str(), truth),
            ("&&", Some(true)) | ("||", Some(false))
        );
        let operand_truth = truth.filter(|_| both);
        let lhs = self.expr_with_truth(ctx, ledger, left, operand_truth);
        let literal = self.literal_bool(ctx, left);
        let skip = matches!(
            (op.value.as_str(), literal),
            ("&&", Some(false)) | ("||", Some(true))
        );
        let optional_rhs = op.value == "??"
            || !both && matches!((op.value.as_str(), literal), ("&&" | "||", None));
        let rhs = if skip {
            let mut dead = ctx.clone();
            dead.reachable = false;
            self.expr(&mut dead, &mut ledger.clone(), right)
        } else if optional_rhs {
            let before = ledger.clone();
            let mut skipped = before.clone();
            skipped.take_choice(span, 0);
            ledger.take_choice(span, 1);
            let mut rhs_ctx = ctx.clone();
            let result = self.expr(&mut rhs_ctx, ledger, right);
            ctx.return_values = rhs_ctx.return_values;
            let mut taken = ledger.clone();
            taken.no_continuation |= self.ty(ast.expr(right).span) == &Ty::Never;
            ledger.merge(&before, &[skipped, taken]);
            result
        } else {
            self.expr_with_truth(ctx, ledger, right, operand_truth)
        };
        if is_assignment(&op.value) {
            let place = self.place(ctx, ledger, left, lhs);
            if op.value == "="
                && let Expr::Index { base, .. } = ast.expr(left).value
                && matches!(self.ty(ast.expr(base).span).base_ty(), Ty::Map(..))
            {
                self.check_collection_growth(ctx, &place, span);
            }
            self.write(ctx, ledger, left, &place, rhs, span);
            Datum::default()
        } else if op.value == "??" {
            self.record_via_callable_coercion(ctx, op.span, &rhs);
            ledger
                .project(&lhs, Coordinate::Index("0".into()), Access::Immutable)
                .joined(rhs)
        } else {
            if matches!(op.value.as_str(), "==" | "!=")
                && (self.result_constructor(ctx, right) || self.result_constructor(ctx, left))
            {
                ledger.inspect_root(&lhs);
                ledger.inspect_root(&rhs);
            }
            Datum::default()
        }
    }

    #[inline(never)]
    fn check_record_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        fields: &[lang_syntax::syntax::ValueField],
        spread: Option<ExprId>,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let writable = self.program.is_writable(self.ty(span)) == Some(true);
        let mut record = if writable {
            Datum::source_in(span, Access::Mut, true, ctx.active_region)
        } else {
            Datum::immutable_alloc(span, ctx.active_region)
        };
        let mut explicit_names = std::collections::HashSet::new();
        for field in fields {
            explicit_names.insert(field.name.value.as_str());
            let coordinate = Coordinate::Field(field.name.value.clone());
            let field_span = field.value.map_or(field.name.span, |id| ast.expr(id).span);
            let mut value = if let Some(expr) = field.value {
                self.expr(ctx, ledger, expr)
            } else {
                let val = self.read_span(ctx, ledger, field.name.span);
                self.record_via_callable_coercion(ctx, field.name.span, &val);
                val
            };
            if self.program.is_must_consume(self.ty(field_span)) {
                self.consume_linear(ctx, ledger, &mut value);
            }
            let access = self.member_schema(span, &coordinate).0;
            let mut value = self.receive_record_field(ctx, ledger, value, access, field_span);
            if !writable
                && (value.requires_new
                    || (self.program.is_must_consume(self.ty(field_span))
                        && value.roots.iter().all(|r| r.new)))
            {
                value.freeze();
            }
            record.members.insert(coordinate, value);
        }
        if let Some(spread_id) = spread {
            let spread_span = ast.expr(spread_id).span;
            let mut base = self.expr(ctx, ledger, spread_id);
            let mut spread_ty = self.ty(spread_span).clone();
            while let Ty::Refined(inner, _) = spread_ty {
                spread_ty = *inner;
            }
            let spread_ty = self.program.unwrap_wrapper(&spread_ty).erased_base();
            let base_is_linear = self.program.is_must_consume(&spread_ty);
            if let Ty::Record(spread_fields, _) = &spread_ty {
                let mut any_linear_overwritten = false;
                for (fname, member) in spread_fields {
                    if explicit_names.contains(fname.as_str()) {
                        if self.program.is_must_consume(&member.ty) {
                            any_linear_overwritten = true;
                        }
                        continue;
                    }
                    let coordinate = Coordinate::Field(fname.clone());
                    let mut child = self.project_observed_with_ty(
                        ctx,
                        ledger,
                        &base,
                        (coordinate.clone(), member.mode.mode, spread_span),
                        &member.ty,
                    );
                    if base.requires_new {
                        child.requires_new = true;
                    }
                    let access = self.member_schema(span, &coordinate).0;
                    let mut child = self.receive_member(ctx, ledger, child, access, spread_span);
                    if !writable && child.requires_new {
                        child.freeze();
                    }
                    record.members.insert(coordinate, child);
                }
                if base_is_linear && !any_linear_overwritten {
                    self.consume_linear(ctx, ledger, &mut base);
                }
            }
        }
        record
    }

    #[inline(never)]
    fn check_sequence_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        items: &[ExprId],
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let writable = self.program.is_writable(self.ty(span)) == Some(true);
        let mut sequence = if writable {
            Datum::source_in(span, Access::Mut, true, ctx.active_region)
        } else {
            Datum::immutable_alloc(span, ctx.active_region)
        };
        if let Ty::Array(member) = self.ty(span) {
            if higher_order::carries_callable(self.program, &member.ty) {
                ledger.record_array_length(span, items.len());
            }
            if results::carries_result(self.program, self.hir_scope(ctx), &member.ty) {
                sequence.array_len = Some(items.len());
            }
        }
        for (i, &item) in items.iter().enumerate() {
            let coordinate = Coordinate::Index(i.to_string());
            let item_span = ast.expr(item).span;
            let mut value = self.expr(ctx, ledger, item);
            if self.program.is_must_consume(self.ty(item_span)) {
                self.consume_linear(ctx, ledger, &mut value);
            }
            let access = self.member_schema(span, &coordinate).0;
            let mut value = self.receive_member(ctx, ledger, value, access, item_span);
            if !writable
                && (value.requires_new
                    || (self.program.is_must_consume(self.ty(item_span))
                        && value.roots.iter().all(|r| r.new)))
            {
                value.freeze();
            }
            sequence.members.insert(coordinate, value);
        }
        sequence
    }

    #[inline(never)]
    fn check_map_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        entries: &[(ExprId, ExprId)],
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let mut map = Datum::source_in(span, Access::Mut, true, ctx.active_region);
        let keys: Option<Vec<_>> = entries
            .iter()
            .map(|&(id, _)| self.constant_map_key(ctx, id))
            .collect();
        let keys = keys.or_else(|| (entries.len() == 1).then(|| vec![Coordinate::Dynamic]));
        let mut ordered_keys = Vec::new();
        for (index, &(key, value)) in entries.iter().enumerate() {
            let mut key_value = self.expr(ctx, ledger, key);
            if self.program.is_must_consume(self.ty(ast.expr(key).span)) {
                self.consume_linear(ctx, ledger, &mut key_value);
            }
            if !key_value.roots.is_empty() {
                // A later duplicate replaces the value while retaining the first key.
                if index > 0 {
                    key_value.forget_results();
                }
                let key_value = self.receive_member(
                    ctx,
                    ledger,
                    key_value,
                    Access::Immutable,
                    ast.expr(key).span,
                );
                let slot = map.members.entry(Coordinate::MapKey).or_default();
                *slot = std::mem::take(slot).joined(key_value);
            }
            let coordinate = keys
                .as_ref()
                .and_then(|keys| keys.get(index))
                .cloned()
                .unwrap_or(Coordinate::Dynamic);
            let access = self.member_schema(span, &coordinate).0;
            let mut datum = self.expr(ctx, ledger, value);
            if self.program.is_must_consume(self.ty(ast.expr(value).span)) {
                self.consume_linear(ctx, ledger, &mut datum);
            }
            if keys.is_none() && index + 1 < entries.len() {
                // An unknown later key may replace this occurrence.
                datum.forget_results();
            }
            let datum = self.receive_member(ctx, ledger, datum, access, ast.expr(value).span);
            if keys.is_some() {
                if map.members.insert(coordinate.clone(), datum).is_none() {
                    ordered_keys.push(coordinate);
                }
            } else {
                let slot = map.members.entry(coordinate).or_default();
                *slot = std::mem::take(slot).joined(datum);
            }
        }
        if results::carries_result(self.program, self.hir_scope(ctx), self.ty(span)) {
            map.map_keys = keys.map(|_| ordered_keys);
        }
        map
    }

    #[inline(never)]
    fn check_block_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        statements: &[StmtId],
        helpers: &[StmtId],
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let mut local_ctx = ctx.clone();
        local_ctx.scope = span;
        for &helper in helpers {
            if let StmtKind::Effect { name, .. } = &ast.stmt(helper).value.kind
                && let Some(effect) = self.definition(name.span)
            {
                local_ctx
                    .local_effects
                    .insert(self.program.hir.effect_label(effect));
            }
        }
        let start_returns = local_ctx.return_values.len();
        let prior = ledger.slots.keys().copied().collect::<BTreeSet<_>>();
        let prior_holds = ledger.holds.len();
        let prior_defers = local_ctx.defers.len();
        let mut result = Datum::default();
        let mut first_ctl_span: Option<Span> = None;
        for (i, &item) in statements.iter().enumerate() {
            let is_tail = i + 1 == statements.len();
            let block_exit = ExitContext {
                prior_slots: &prior,
                prior_holds,
                prior_defers,
                exiting_function: false,
                tail_return: false,
                in_tail_branch: false,
            };
            if first_ctl_span.is_none()
                && matches!(
                    &ast.stmt(item).value.kind,
                    StmtKind::With(handlers) if handlers.iter().any(|h| h.is_ctl)
                )
            {
                first_ctl_span = Some(ast.stmt(item).span);
            }
            if is_tail && let StmtKind::Expr(tail_expr) = ast.stmt(item).value.kind {
                result = self.eval_exit_expr(&mut local_ctx, ledger, tail_expr, block_exit);
                if self.ty(ast.expr(tail_expr).span) == &Ty::Never {
                    local_ctx.reachable = false;
                }
            } else {
                result = self.statement(&mut local_ctx, ledger, item, is_tail);
                if let StmtKind::Expr(expr) = ast.stmt(item).value.kind
                    && self.ty(ast.expr(expr).span) == &Ty::Never
                {
                    local_ctx.reachable = false;
                }
            }
        }
        for &helper in helpers {
            self.statement(&mut local_ctx, ledger, helper, false);
        }
        if local_ctx.reachable && !ledger.no_continuation {
            self.run_defers_with_escaping(&mut local_ctx, ledger, prior_defers, &[&result]);
            ledger.holds.truncate(prior_holds);
            self.try_promote_exit_new(&local_ctx, ledger, &mut result, &prior, prior_holds, false);
        } else if local_ctx.defers.len() > prior_defers {
            let unchecked = local_ctx
                .defers
                .get(prior_defers..)
                .unwrap_or_default()
                .iter()
                .any(|d| !self.checked_defers.contains(&d.span));
            if unchecked {
                let mut unwind_ledger = ledger.clone();
                self.run_defers(&mut local_ctx, &mut unwind_ledger, prior_defers);
            }
        }
        local_ctx.defers.truncate(prior_defers);
        self.check_escaping_ctl_captures(ledger, span, first_ctl_span);
        if result.origins().any(|origin| {
            origin
                .draft
                .is_some_and(|id| span.start <= id.start && id.end <= span.end)
        }) {
            self.error(Code::E0607, span, "draft escapes its block");
        }
        ledger.slots.retain(|id, _| prior.contains(id));
        ledger.holds.truncate(prior_holds);
        ctx.return_values
            .extend(local_ctx.return_values.into_iter().skip(start_returns));
        result
    }

    fn check_accessor_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        segments: &[(bool, lang_syntax::syntax::AccessorStep)],
        span: Span,
    ) -> Datum {
        let mut closure = Datum::source(span, Access::Immutable, false);
        for root in &mut closure.roots {
            root.snapshot_provider = Some(span);
        }
        let Ty::Callable(sig) = self.ty(span).base_ty().clone() else {
            return closure;
        };
        let Some(param) = sig.parameters.first() else {
            return closure;
        };
        let param_mode = param.mode;
        let mut cur_ty = param.ty.clone();
        let mut cur = if self.program.is_writable(&cur_ty) == Some(false)
            && !self.program.is_must_consume(&cur_ty)
        {
            Datum::default()
        } else {
            let mut d = Datum::source(span, Access::from_mode(param_mode), false);
            d.transform(&mut |origin| {
                origin.dependencies.insert(span.into());
                origin.enter_formal(span, param_mode);
            });
            d
        };
        let mut optional = false;
        for (safe, step) in segments {
            optional |= *safe;
            let mut inner_ty = cur_ty.clone();
            if optional && let Some(opt_inner) = inner_ty.as_option(&self.program.hir).cloned() {
                inner_ty = opt_inner;
            }
            match step {
                lang_syntax::syntax::AccessorStep::Member(member) => {
                    let coord = self.coordinate(ctx, ledger, member);
                    let field_mode = self.schema_mode(&inner_ty, &coord).0;
                    let next_ty = match self.program.unwrap_wrapper(&inner_ty).erased_base() {
                        Ty::Record(fields, _) => match &coord {
                            Coordinate::Field(name) => {
                                fields.get(name).map_or(Ty::Unknown, |m| m.ty.clone())
                            }
                            _ => Ty::Unknown,
                        },
                        Ty::Tuple(items) => match &coord {
                            Coordinate::Index(idx) => idx
                                .parse::<usize>()
                                .ok()
                                .and_then(|i| items.get(i))
                                .map_or(Ty::Unknown, |m| m.ty.clone()),
                            _ => Ty::Unknown,
                        },
                        _ => Ty::Unknown,
                    };
                    cur = self.project_observed_with_ty(
                        ctx,
                        ledger,
                        &cur,
                        (coord, field_mode, span),
                        &next_ty,
                    );
                    cur_ty = next_ty;
                }
                lang_syntax::syntax::AccessorStep::Raw => {
                    let unwrapped = self.program.unwrap_wrapper(&inner_ty).clone();
                    cur = self.finalize_immutable_projection(&cur, cur.clone(), &unwrapped, span);
                    cur_ty = unwrapped;
                }
            }
        }
        let ret = if self.program.is_writable(&sig.result) == Some(false)
            && !self.program.is_must_consume(&sig.result)
        {
            Datum::default()
        } else {
            let mut inner = cur;
            if optional {
                let mut wrapped = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                wrapped.members.insert(Coordinate::Dynamic, inner);
                inner = wrapped;
            }
            inner
        };
        let mut via = BTreeSet::new();
        if param_mode == Mode::Via {
            via.insert(span);
        }
        if matches!(param_mode, Mode::Ref | Mode::Via) && sig.result_mode == Mode::Plain {
            let mut inner_ctx = ctx.clone();
            inner_ctx.owner = span;
            inner_ctx.formals = vec![Some(span)];
            inner_ctx.via = via.clone();
            inner_ctx.in_function = true;
            self.require_snapshot(
                (&inner_ctx, ledger),
                &ret,
                Code::E0535,
                span,
                "live authority cannot enter an immutable return",
            );
        }
        self.closure_modes.insert(
            span,
            ClosureModes {
                local_effects: None,
                formals: vec![Some(span)],
                via,
                implicit_via: true,
                member_axes: Vec::new(),
                returns: vec![ret],
                updates: BTreeMap::new(),
                storage_flow: None,
                models_publication: false,
                captures: Vec::new(),
            },
        );
        closure
    }
}
