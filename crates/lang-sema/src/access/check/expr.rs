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
            StmtKind::Sub { items, .. } => {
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
            StmtKind::With(handler) => {
                self.handlers(ctx, ledger, std::slice::from_ref(handler));
                if handler.is_ctl {
                    ctx.ctl_boundary = Some(node.span);
                }
            }
            StmtKind::WithExpr { desugared, .. } => {
                return self.expr(ctx, ledger, *desugared);
            }
            StmtKind::Defer(defer_expr) => {
                ctx.defers.push(DeferredAction {
                    expr: *defer_expr,
                    span: node.span,
                    file: ctx.file,
                    handlers: ctx.handlers.clone(),
                    holds_len: ledger.holds.len(),
                    ctl_boundary: ctx.ctl_boundary,
                });
                let pending: Vec<_> = ledger.pending_linear().cloned().collect();
                if !pending.is_empty() && ctx.reachable && !ctx.probing_defer {
                    let diag_len = self.diagnostics.len();
                    let rules_len = self.rules.len();
                    let req_len = self.requirements.len();
                    let def_err_len = self.deferred_errors.len();
                    let cc_len = self.capture_conflicts.len();
                    let mc_len = self.mode_constraints.len();
                    let ma_len = self.mode_applications.len();
                    let mu_len = self.mode_uses.len();
                    let glc_len = self.generic_linear_calls.len();
                    let mut probe_ctx = ctx.clone();
                    probe_ctx.probing_defer = true;
                    probe_ctx.scope = node.span;
                    probe_ctx.no_ctl = Some(node.span);
                    probe_ctx.defers.clear();
                    probe_ctx.reachable = true;
                    let mut probe = ledger.clone();
                    let _ = self.expr(&mut probe_ctx, &mut probe, *defer_expr);
                    self.diagnostics.truncate(diag_len);
                    self.rules.truncate(rules_len);
                    self.requirements.truncate(req_len);
                    self.deferred_errors.truncate(def_err_len);
                    self.capture_conflicts.truncate(cc_len);
                    self.mode_constraints.truncate(mc_len);
                    self.mode_applications.truncate(ma_len);
                    self.mode_uses.truncate(mu_len);
                    self.generic_linear_calls.truncate(glc_len);
                    for occ in pending {
                        if probe.linear_consumed.contains(&occ) {
                            ledger.linear_armed.insert(occ, node.span);
                        }
                    }
                }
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
            | StmtKind::Import(_)
            | StmtKind::Resource(_)
            | StmtKind::Error => {}
        }
        Datum::default()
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
            return self.navigate(ctx, ledger, base, &steps, span);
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
                        for root in &mut value.roots {
                            root.fix_mode(Access::Ref);
                            root.new &= value.requires_new;
                        }
                        value.requires_new = false;
                    }
                    "^mut" => {
                        if !value.writers() {
                            self.error(Code::E0520, span, "sharing requires writable authority");
                        }
                        self.require_schema(ctx, &value, SchemaRequirement::Writable);
                        for root in &mut value.roots {
                            root.new &= value.requires_new || root.explicit_share;
                            root.fix_mode(Access::Shared);
                            root.explicit_share = true;
                        }
                        value.requires_new = false;
                    }
                    "?" => {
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
                // These predicate outcomes require both operands to be evaluated.
                let both = matches!(
                    (op.value.as_str(), truth),
                    ("&&", Some(true)) | ("||", Some(false))
                );
                let operand_truth = truth.filter(|_| both);
                let lhs = self.expr_with_truth(ctx, ledger, *left, operand_truth);
                let literal = self.literal_bool(ctx, *left);
                let skip = matches!(
                    (op.value.as_str(), literal),
                    ("&&", Some(false)) | ("||", Some(true))
                );
                let optional_rhs = op.value == "??"
                    || !both && matches!((op.value.as_str(), literal), ("&&" | "||", None));
                let rhs = if skip {
                    let mut dead = ctx.clone();
                    dead.reachable = false;
                    self.expr(&mut dead, &mut ledger.clone(), *right)
                } else if optional_rhs {
                    let before = ledger.clone();
                    let mut skipped = before.clone();
                    skipped.take_choice(span, 0);
                    ledger.take_choice(span, 1);
                    let mut rhs_ctx = ctx.clone();
                    let result = self.expr(&mut rhs_ctx, ledger, *right);
                    ctx.return_values = rhs_ctx.return_values;
                    let mut taken = ledger.clone();
                    taken.no_continuation |= self.ty(ast.expr(*right).span) == &Ty::Never;
                    ledger.merge(&before, &[skipped, taken]);
                    result
                } else {
                    self.expr_with_truth(ctx, ledger, *right, operand_truth)
                };
                if is_assignment(&op.value) {
                    let place = self.place(ctx, ledger, *left, lhs);
                    self.write(ctx, ledger, *left, &place, rhs, span);
                    Datum::default()
                } else if op.value == "??" {
                    ledger
                        .project(&lhs, Coordinate::Index("0".into()), Access::Immutable)
                        .joined(rhs)
                } else {
                    if matches!(op.value.as_str(), "==" | "!=")
                        && (self.result_constructor(ctx, *right)
                            || self.result_constructor(ctx, *left))
                    {
                        ledger.inspect_root(&lhs);
                        ledger.inspect_root(&rhs);
                    }
                    Datum::default()
                }
            }
            Expr::Record { fields, .. } => {
                let mut record = Datum::source(span, Access::Mut, true);
                for field in fields {
                    let coordinate = Coordinate::Field(field.name.value.clone());
                    let field_span = field.value.map_or(field.name.span, |id| ast.expr(id).span);
                    let mut value = if let Some(expr) = field.value {
                        self.expr(ctx, ledger, expr)
                    } else {
                        self.read_span(ctx, ledger, field.name.span)
                    };
                    if self.program.is_must_consume(self.ty(field_span)) {
                        self.consume_linear(ctx, ledger, &mut value);
                    }
                    let access = self.member_schema(span, &coordinate).0;
                    let value = self.receive_member(ctx, ledger, value, access, field_span);
                    record.members.insert(coordinate, value);
                }
                record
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
                self.eval_dynamic_member_access(ctx, ledger, args.as_deref(), span)
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                let mut sequence = Datum::source(span, Access::Mut, true);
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
                    let value = self.receive_member(ctx, ledger, value, access, item_span);
                    sequence.members.insert(coordinate, value);
                }
                sequence
            }
            Expr::Map(entries) => {
                let mut map = Datum::source(span, Access::Mut, true);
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
                    let datum =
                        self.receive_member(ctx, ledger, datum, access, ast.expr(value).span);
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
            Expr::Raw(base) => {
                let value = self.expr(ctx, ledger, *base);
                let base_span = ast.expr(*base).span;
                if self.program.is_must_consume(self.ty(span))
                    && value
                        .roots
                        .iter()
                        .any(|r| r.mode == Access::Ref || r.call_scoped_access)
                {
                    self.error(
                        Code::E0548,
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
                value
            }
            Expr::Member { base, member, .. } => {
                let value = self.expr(ctx, ledger, *base);
                if self.program.is_must_consume(self.ty(span)) {
                    self.error(
                        Code::E0548,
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
                if value.origins().any(|origin| origin.draft)
                    && let Ty::Adt(adt) = self.ty(ast.expr(*base).span)
                    && self.program.has_type_invariants(adt.definition)
                {
                    projected.transform(&mut |origin| {
                        origin.draft = false;
                        origin.mode = Access::Immutable;
                    });
                }
                projected
            }
            Expr::Index { base, index, .. } => {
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
                        Code::E0548,
                        span,
                        "cannot index or slice a container of must-consume values; use destructive extraction",
                    );
                }
                let mut projected = self.project_index(ctx, ledger, &value, (ty, *index, span));
                if ctx.reachable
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
                projected
            }
            Expr::Block {
                statements,
                helpers,
            } => {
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
                for (i, &item) in statements.iter().enumerate() {
                    let is_tail = i + 1 == statements.len();
                    if let StmtKind::WithExpr { desugared, .. } = ast.stmt(item).value.kind {
                        result = self.eval_exit_expr(
                            &mut local_ctx,
                            ledger,
                            desugared,
                            &prior,
                            prior_holds,
                            prior_defers,
                            false,
                        );
                        if self.ty(ast.expr(desugared).span) == &Ty::Never {
                            local_ctx.reachable = false;
                        }
                        break;
                    }
                    if is_tail && let StmtKind::Expr(tail_expr) = ast.stmt(item).value.kind {
                        result = self.eval_exit_expr(
                            &mut local_ctx,
                            ledger,
                            tail_expr,
                            &prior,
                            prior_holds,
                            prior_defers,
                            false,
                        );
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
                    self.run_defers(&mut local_ctx, ledger, prior_defers);
                    ledger.holds.truncate(prior_holds);
                    self.try_promote_exit_new(
                        &local_ctx,
                        ledger,
                        &mut result,
                        &prior,
                        prior_holds,
                        false,
                    );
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
                if result.origins().any(|origin| {
                    origin
                        .confined
                        .is_some_and(|id| span.start <= id.start && id.end <= span.end)
                }) {
                    self.error(Code::E0604, span, "resource or draft escapes its block");
                }
                ledger.slots.retain(|id, _| prior.contains(id));
                ledger.holds.truncate(prior_holds);
                ctx.return_values
                    .extend(local_ctx.return_values.into_iter().skip(start_returns));
                result
            }
            Expr::With {
                handlers,
                statements,
                helpers,
            } => self.check_with_access(ctx, ledger, handlers, statements, helpers, span, None),
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => self.check_if_access(ctx, ledger, *is_meta, condition, *yes, *no, span, None),
            Expr::RecurLoop {
                inits, body, exit, ..
            } => self.check_recur_loop(ctx, ledger, inits, *body, *exit, span),
            Expr::RecurJump { args } => self.check_recur_jump(ctx, ledger, args, span),
            Expr::Match {
                is_meta,
                mode,
                value,
                arms,
            } => self.check_match_access(ctx, ledger, *is_meta, *mode, *value, arms, span, None),
            Expr::GuardMatch {
                is_meta,
                arms,
                helpers,
            } => self.check_guard_match_access(ctx, ledger, *is_meta, arms, helpers, span, None),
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
                    if *propagate {
                        self.propagated(ctx, ledger, result, span)
                    } else {
                        result
                    }
                }
            }
            Expr::Transfer {
                kind: Transfer::Return,
                value,
            } => {
                let prior_slots = ctx.caller_slots.clone();
                let mut value = value
                    .map(|expr| self.eval_exit_expr(ctx, ledger, expr, &prior_slots, 0, 0, true))
                    .unwrap_or_default();
                if ctx.reachable {
                    self.run_defers(ctx, ledger, 0);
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
            Expr::Meta(inner) | Expr::MetaBlock { body: inner, .. } => {
                self.eval_meta_access(ctx, *inner, span)
            }
            Expr::Quote(_) | Expr::Literal(_) | Expr::Unit | Expr::Accessor(_) | Expr::Hole => {
                Datum::default()
            }
        };
        ctx.reachable &= !ledger.no_continuation;
        if ctx.reachable
            && self.ty(span).is_result(&self.program.hir)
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
        if self.program.is_value(self.ty(span)) && !self.program.is_must_consume(self.ty(span)) {
            value.roots.clear();
            value.members.clear();
            value.requires_new = false;
        }
        if matches!(
            node.value,
            Expr::Member { .. }
                | Expr::Raw(_)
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
        ledger.stamp(&mut value);
        value
    }

    pub(super) fn read(&mut self, ctx: &Context, ledger: &Ledger, path: &Path) -> Datum {
        self.read_span(ctx, ledger, path.span)
    }

    #[inline(never)]
    fn check_recur_jump(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        args: &[lang_syntax::syntax::RecurArg],
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let slots = ctx.recur_slots.clone();
        let has_named = args.iter().any(|a| a.name.is_some());
        let mut next_datums: Vec<Datum> = vec![Datum::default(); slots.len()];
        let mut check_spans: Vec<Span> = vec![span; slots.len()];
        let mut assigned: Vec<bool> = vec![false; slots.len()];

        // Evaluate explicit arguments (named or positional) and check mode authority.
        if has_named {
            for arg in args {
                let arg_span = ast.expr(arg.value).span;
                let Some(name) = &arg.name else { continue };
                let mut target_idx = None;
                for (idx, slot) in slots.iter().enumerate() {
                    if slot.is_range {
                        if slot.lo_name.as_deref() == Some(name.value.as_str())
                            || slot.hi_name.as_deref() == Some(name.value.as_str())
                        {
                            target_idx = Some(idx);
                            break;
                        }
                    } else if slot.name.as_deref() == Some(name.value.as_str()) {
                        target_idx = Some(idx);
                        break;
                    }
                }
                let mut d = self.expr(ctx, ledger, arg.value);
                if let Some(idx) = target_idx
                    && let Some(slot) = slots.get(idx)
                    && !slot.is_range
                {
                    self.check_recur_arg_mode(ctx, ledger, slot, arg, &mut d, arg_span);
                    if let Some(cell) = next_datums.get_mut(idx) {
                        *cell = d;
                    }
                    if let Some(cell) = check_spans.get_mut(idx) {
                        *cell = arg_span;
                    }
                    if let Some(cell) = assigned.get_mut(idx) {
                        *cell = true;
                    }
                }
            }
        } else {
            for (idx, arg) in args.iter().enumerate() {
                let arg_span = ast.expr(arg.value).span;
                if let Expr::Range {
                    start: Some(s),
                    end: Some(e),
                    ..
                } = ast.expr(arg.value).value
                {
                    self.expr(ctx, ledger, s);
                    self.expr(ctx, ledger, e);
                    if let Some(cell) = assigned.get_mut(idx) {
                        *cell = true;
                    }
                } else {
                    let mut d = self.expr(ctx, ledger, arg.value);
                    if let Some(slot) = slots.get(idx) {
                        if !slot.is_range {
                            self.check_recur_arg_mode(ctx, ledger, slot, arg, &mut d, arg_span);
                            if let Some(cell) = next_datums.get_mut(idx) {
                                *cell = d;
                            }
                            if let Some(cell) = check_spans.get_mut(idx) {
                                *cell = arg_span;
                            }
                        }
                        if let Some(cell) = assigned.get_mut(idx) {
                            *cell = true;
                        }
                    }
                }
            }
        }

        // Carry forward omitted / wildcard slots from current header bindings.
        for ((slot, &was_assigned), next_slot) in slots
            .iter()
            .zip(assigned.iter())
            .zip(next_datums.iter_mut())
        {
            if was_assigned || slot.is_range {
                continue;
            }
            if let Some(decl) = slot.decl
                && let Some(cur_slot) = ledger.slots.get(&decl).cloned()
            {
                let mut d = cur_slot.value;
                if slot.is_must_consume {
                    self.consume_linear(ctx, ledger, &mut d);
                }
                if slot.mode == Mode::Mut {
                    d.requires_new = true;
                    for r in &mut d.roots {
                        r.new = true;
                    }
                }
                *next_slot = d;
            }
        }

        if ctx.reachable {
            let target_depth = ctx.recur_defer_depth.unwrap_or(ctx.defers.len());
            self.run_defers(ctx, ledger, target_depth);
            for (d, &arg_span) in next_datums.iter().zip(check_spans.iter()) {
                self.check_live(
                    ctx,
                    ledger,
                    d,
                    arg_span,
                    "recur argument was consumed by defer",
                );
            }
            if let Some(owner) = ctx.recur_owner {
                if let Some(trav) = &ctx.recur_traversal {
                    let is_lo_plus_one = |expr_id: ExprId| -> bool {
                        match &ast.expr(expr_id).value {
                            Expr::Binary { left, op, right } if op.value == "+" => {
                                let is_lo = |e: ExprId| {
                                    matches!(
                                        &ast.expr(e).value,
                                        Expr::Path(p)
                                            if self.declaration(p.span) == Some(trav.lo_decl)
                                    )
                                };
                                let is_one = |e: ExprId| {
                                    matches!(
                                        &ast.expr(e).value,
                                        Expr::Literal(lit)
                                            if lit.kind == LiteralKind::Int && lit.text == "1"
                                    )
                                };
                                (is_lo(*left) && is_one(*right)) || (is_one(*left) && is_lo(*right))
                            }
                            _ => false,
                        }
                    };
                    let valid_step = if has_named {
                        let lo_ok = args.iter().any(|a| {
                            a.name.as_ref().is_some_and(|n| n.value == trav.lo_name)
                                && is_lo_plus_one(a.value)
                        });
                        let hi_untouched = trav.single_cursor
                            || !args.iter().any(|a| {
                                a.name.as_ref().is_some_and(|n| {
                                    slots
                                        .get(trav.slot_index)
                                        .and_then(|s| s.hi_name.as_deref())
                                        == Some(n.value.as_str())
                                })
                            });
                        lo_ok && hi_untouched
                    } else if trav.single_cursor {
                        args.get(trav.slot_index)
                            .is_some_and(|arg| is_lo_plus_one(arg.value))
                    } else {
                        args.get(trav.slot_index).is_some_and(|arg| {
                            let Expr::Range {
                                start: Some(next_s),
                                end: Some(next_e),
                                inclusive: false,
                            } = ast.expr(arg.value).value
                            else {
                                return false;
                            };
                            let same_hi = matches!(
                                &ast.expr(next_e).value,
                                Expr::Path(p)
                                    if trav.hi_decl.is_some()
                                        && self.declaration(p.span) == trav.hi_decl
                            );
                            same_hi && is_lo_plus_one(next_s)
                        })
                    };
                    if !valid_step {
                        self.recur_traversal_invalid.insert(owner);
                    }
                }
                self.recur_jumps
                    .entry(owner)
                    .or_default()
                    .push((ledger.clone(), next_datums));
            }
        }
        ctx.reachable = false;
        ledger.no_continuation = true;
        Datum::default()
    }

    #[inline(never)]
    fn check_recur_arg_mode(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        slot: &RecurSlotAccess,
        arg: &lang_syntax::syntax::RecurArg,
        d: &mut Datum,
        arg_span: Span,
    ) {
        if slot.is_must_consume {
            self.consume_linear(ctx, ledger, d);
        }
        match slot.mode {
            Mode::Plain => {
                if !slot.is_must_consume
                    && d.all_linear().is_empty()
                    && d.roots.iter().all(|r| r.new || r.mode == Access::Immutable)
                {
                    d.freeze();
                } else if !slot.is_must_consume && d.writers() {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "plain recur state slot requires an immutable snapshot or new value",
                    );
                }
            }
            Mode::Ref => {
                if arg.mode != Mode::Ref && !d.roots.is_empty() {
                    self.error(
                        Code::E0357,
                        arg_span,
                        "ref recur state slot requires explicit 'ref' on recur(...) argument",
                    );
                }
                d.receive_binding(Access::Ref);
            }
            Mode::Shared => {
                if arg.mode != Mode::Shared && !d.roots.is_empty() {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "^mut recur state slot requires explicit '^mut' on recur(...) argument",
                    );
                } else if !d.roots.is_empty() && !d.writers() {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "^mut recur state slot requires writable authority",
                    );
                }
                if let Some(decl) = slot.decl
                    && d.writers()
                {
                    self.require_shared_local(ctx, decl, d);
                }
                d.receive_binding(Access::Shared);
            }
            Mode::Mut => {
                let is_self_slot = slot.decl.is_some_and(|decl| {
                    matches!(
                        &self.ast(ctx.file).expr(arg.value).value,
                        Expr::Path(p) if self.declaration(p.span) == Some(decl)
                    )
                });
                let is_exclusive_new =
                    is_self_slot || d.requires_new || d.roots.iter().all(|r| r.new);
                if !d.roots.is_empty() && !is_exclusive_new {
                    self.error(
                        Code::E0510,
                        arg_span,
                        "mut recur state slot requires an exclusive new value",
                    );
                }
                if is_self_slot {
                    d.requires_new = true;
                    for r in &mut d.roots {
                        r.new = true;
                    }
                }
            }
            Mode::Via | Mode::New | Mode::Infer => {}
        }
    }

    pub(super) fn consume_dbm_drained_containers(&self, ledger: &mut Ledger, branch_span: Span) {
        if let Some(decls) = self.program.proofs.drained_containers.get(&branch_span) {
            for &decl in decls {
                if let Some(slot) = ledger.slots.get(&decl).cloned() {
                    ledger.consume_datum_linear(&slot.value);
                }
            }
        }
    }

    fn ty_contains_ctl(program: &TypedProgram, ty: &Ty) -> bool {
        fn walk(program: &TypedProgram, ty: &Ty, seen: &mut BTreeSet<DefinitionId>) -> bool {
            match ty {
                Ty::Callable(c) => c.is_ctl,
                Ty::Array(item) => walk(program, &item.ty, seen),
                Ty::Map(k, v) => walk(program, k, seen) || walk(program, &v.ty, seen),
                Ty::Tuple(items) => items.iter().any(|m| walk(program, &m.ty, seen)),
                Ty::Record(fields, _) => fields.values().any(|m| walk(program, &m.ty, seen)),
                Ty::Adt(adt) => {
                    if !seen.insert(adt.definition) {
                        return false;
                    }
                    let res = program
                        .nominal_layout(adt)
                        .is_some_and(|rep| walk(program, &rep, seen))
                        || adt.arguments.iter().any(|arg| {
                            matches!(arg, crate::ty::GenericValue::Type(inner) if walk(program, inner, seen))
                        })
                        || program.hir.definitions().any(|(vid, def)| {
                            def.kind == DefinitionKind::Variant(adt.definition)
                                && program.callables.get(&vid).is_some_and(|sig| {
                                    sig.parameters
                                        .iter()
                                        .any(|p| walk(program, &p.ty, seen))
                                })
                        });
                    seen.remove(&adt.definition);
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
            && matches!(self.ty(span), Ty::Adt(adt) if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum))
        {
            let mut value = Datum::source(span, Access::Mut, true);
            value.set_variant(&definition.name.value);
            value
        } else if !self.program.is_value(self.ty(span))
            && matches!(
                self.program.hir.definition(id).kind,
                DefinitionKind::Constant | DefinitionKind::Function
            )
        {
            let mut value = Datum::source(decl, Access::Immutable, false);
            if definition.kind == DefinitionKind::Function {
                for root in &mut value.roots {
                    root.snapshot_provider = Some(decl);
                }
                value.live_callable_state = self.named_value_has_live_state(id, ctx, ledger);
                if self.named_captures_outer_local(id, ledger) {
                    value.environments.insert(decl);
                }
            }
            value
        } else {
            Datum::default()
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_with_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        handlers: &[lang_syntax::syntax::Handler],
        statements: &[StmtId],
        helpers: &[StmtId],
        span: Span,
        exit: Option<ExitContext<'_>>,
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
        let tail_prior_slots = exit.map_or(&prior, |ex| ex.prior_slots);
        let tail_prior_holds = exit.map_or(prior_holds, |ex| ex.prior_holds);
        let tail_prior_defers = exit.map_or(prior_defers, |ex| ex.prior_defers);
        let tail_exiting_fn = exit.is_some_and(|ex| ex.exiting_function);
        let has_ctl = handlers.iter().any(|h| h.is_ctl);
        self.handlers(&mut local_ctx, ledger, handlers);
        if has_ctl {
            local_ctx.ctl_boundary = Some(span);
        }
        let mut result = Datum::default();
        for (i, &item) in statements.iter().enumerate() {
            let is_tail = i + 1 == statements.len();
            if let StmtKind::WithExpr { desugared, .. } = ast.stmt(item).value.kind {
                result = self.eval_exit_expr(
                    &mut local_ctx,
                    ledger,
                    desugared,
                    tail_prior_slots,
                    tail_prior_holds,
                    tail_prior_defers,
                    tail_exiting_fn,
                );
                if self.ty(ast.expr(desugared).span) == &Ty::Never {
                    local_ctx.reachable = false;
                }
                break;
            }
            if is_tail && let StmtKind::Expr(tail_expr) = ast.stmt(item).value.kind {
                result = self.eval_exit_expr(
                    &mut local_ctx,
                    ledger,
                    tail_expr,
                    tail_prior_slots,
                    tail_prior_holds,
                    tail_prior_defers,
                    tail_exiting_fn,
                );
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
            self.run_defers(&mut local_ctx, ledger, prior_defers);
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
        if has_ctl && Self::ty_contains_ctl(self.program, self.ty(span)) {
            let outer_refs: Vec<(Span, Span)> = self
                .program
                .hir
                .references_within(span)
                .filter_map(|(ref_span, def_id)| {
                    let def = self.program.hir.definition(def_id);
                    (def.kind == DefinitionKind::Local
                        && (def.name.span.start < span.start || def.name.span.end > span.end))
                        .then_some((ref_span, def.name.span))
                })
                .collect();
            for (ref_span, decl) in outer_refs {
                if let Some(slot) = ledger.slots.get(&decl) {
                    if slot.variable {
                        self.error(
                            Code::E0528,
                            ref_span,
                            "escaping ctl continuation cannot capture a reassignable var slot",
                        );
                    } else if slot.mode == Mode::Ref {
                        self.error(
                            Code::E0604,
                            ref_span,
                            "escaping ctl continuation cannot capture a ref binding",
                        );
                    } else if slot.mode == Mode::Mut && !ledger.has_direct_revocation(decl) {
                        self.error(
                            Code::E0528,
                            ref_span,
                            "escaping ctl continuation cannot capture an unshared mut binding",
                        );
                    }
                }
            }
        }
        if result.origins().any(|origin| {
            origin
                .confined
                .is_some_and(|id| span.start <= id.start && id.end <= span.end)
        }) {
            self.error(Code::E0604, span, "resource or draft escapes its block");
        }
        ledger.slots.retain(|id, _| prior.contains(id));
        ledger.holds.truncate(prior_holds);
        ctx.return_values
            .extend(local_ctx.return_values.into_iter().skip(start_returns));
        result
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_match_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        is_meta: bool,
        mode: Mode,
        value: ExprId,
        arms: &[lang_syntax::syntax::MatchArm],
        span: Span,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let val_span = ast.expr(value).span;
        let mut value = if is_meta {
            let mut meta_ctx = Context::new(val_span);
            meta_ctx.file = ctx.file;
            meta_ctx.hir_scope = ctx.hir_scope;
            meta_ctx.runtime = false;
            let mut meta_ledger = Ledger::default();
            let _ = self.expr(&mut meta_ctx, &mut meta_ledger, value);
            self.snapshot_value(val_span)
        } else {
            self.expr(ctx, ledger, value)
        };
        if !is_meta && mode == Mode::Plain && self.program.is_must_consume(self.ty(val_span)) {
            self.consume_linear(ctx, ledger, &mut value);
        }
        if is_meta
            && let Some(&chosen) = self.program.staging.meta_match_decisions.get(&span)
            && let Some(arm) = arms.get(chosen)
        {
            let single = std::slice::from_ref(arm);
            return self.match_value(ctx, ledger, mode, &value, single, span, exit);
        }
        let paths = ledger.variant_paths(&value);
        if paths.is_empty() {
            self.match_value(ctx, ledger, mode, &value, arms, span, exit)
        } else {
            let before = ledger.clone();
            let mut alternatives = Vec::with_capacity(paths.len());
            let mut output = None;
            for (mut branch, selected) in paths {
                let value = self.match_value(ctx, &mut branch, mode, &selected, arms, span, exit);
                if !branch.no_continuation {
                    output = Some(match output {
                        Some(previous) => value.joined(previous),
                        None => value,
                    });
                    alternatives.push(branch);
                }
            }
            ledger.merge(&before, &alternatives);
            output.unwrap_or_default()
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_if_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        is_meta: bool,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
        span: Span,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        if is_meta && let Some(&taken) = self.program.staging.meta_if_decisions.get(&span) {
            if let Some(test) = condition.as_single_expr() {
                let mut meta_ctx = Box::new(Context::new(ast.expr(test).span));
                meta_ctx.file = ctx.file;
                meta_ctx.hir_scope = ctx.hir_scope;
                meta_ctx.runtime = false;
                let mut meta_ledger = Box::new(Ledger::default());
                let _ = self.expr(&mut meta_ctx, &mut meta_ledger, test);
            }
            return if taken {
                let mut yes_ctx = Box::new(ctx.clone());
                yes_ctx.scope = ast.expr(yes).span;
                for item in &condition.items {
                    if let lang_syntax::syntax::ConditionItem::Let {
                        pattern,
                        value,
                        mode,
                        ..
                    } = item
                    {
                        let mut meta_ctx = Box::new(Context::new(ast.expr(*value).span));
                        meta_ctx.file = ctx.file;
                        meta_ctx.hir_scope = ctx.hir_scope;
                        meta_ctx.runtime = false;
                        let mut meta_ledger = Box::new(Ledger::default());
                        let _ = self.expr(&mut meta_ctx, &mut meta_ledger, *value);
                        let snap = self.snapshot_value(ast.expr(*value).span);
                        let _ = self.bind_on_match(
                            &yes_ctx,
                            ledger,
                            *pattern,
                            &Storage {
                                mode: *mode,
                                ..Storage::default()
                            },
                            &snap,
                            BindingSite::ScopedPattern,
                        );
                    }
                }
                let val = self.eval_expr_or_exit(&mut yes_ctx, ledger, yes, exit);
                let count = ctx.return_values.len();
                ctx.return_values
                    .extend(yes_ctx.return_values.into_iter().skip(count));
                val
            } else if let Some(no_expr) = no {
                self.eval_expr_or_exit(ctx, ledger, no_expr, exit)
            } else {
                Datum::default()
            };
        }
        let before = Box::new(ledger.clone());
        let literal = condition
            .as_single_expr()
            .and_then(|test| self.literal_bool(ctx, test));
        let mut then_ledger = Box::new((*before).clone());
        then_ledger.take_choice(span, 0);
        let mut yes_ctx = Box::new(ctx.clone());
        yes_ctx.scope = ast.expr(yes).span;
        yes_ctx.reachable &= literal != Some(false);
        let takes_yes = self.condition(&mut yes_ctx, &mut then_ledger, condition, true);
        if takes_yes {
            self.consume_dbm_drained_containers(&mut then_ledger, ast.expr(yes).span);
        }
        let yes_value = if takes_yes {
            self.eval_expr_or_exit(&mut yes_ctx, &mut then_ledger, yes, exit)
        } else {
            Datum::default()
        };
        let mut else_ledger = Box::new((*before).clone());
        else_ledger.take_choice(span, 1);
        let mut no_ctx = Box::new(ctx.clone());
        no_ctx.reachable &= literal != Some(true);
        let takes_no = self.condition(&mut no_ctx, &mut else_ledger, condition, false);
        if takes_no {
            let no_span = no.map_or(span, |e| ast.expr(e).span);
            self.consume_dbm_drained_containers(&mut else_ledger, no_span);
        }
        let no_value = no
            .filter(|_| takes_no)
            .map(|expr| self.eval_expr_or_exit(&mut no_ctx, &mut else_ledger, expr, exit))
            .unwrap_or_default();
        let count = ctx.return_values.len();
        ctx.return_values
            .extend(yes_ctx.return_values.into_iter().skip(count));
        ctx.return_values
            .extend(no_ctx.return_values.into_iter().skip(count));
        let can_yes = literal != Some(false) && self.ty(ast.expr(yes).span) != &Ty::Never;
        let can_no =
            literal != Some(true) && no.is_none_or(|no| self.ty(ast.expr(no).span) != &Ty::Never);
        let mut alternatives = Vec::new();
        let can_yes_continue = can_yes && takes_yes && !then_ledger.no_continuation;
        let can_no_continue = can_no && takes_no && !else_ledger.no_continuation;
        if can_yes_continue
            && let Some(owner) = ctx.recur_owner
            && let Some(trav) = &ctx.recur_traversal
            && trav.guard_if_span == Some(span)
        {
            self.recur_traversal_invalid.insert(owner);
        }
        if can_yes_continue {
            alternatives.push(*then_ledger);
        }
        if can_no_continue {
            alternatives.push(*else_ledger);
        }
        ledger.merge(&before, &alternatives);
        match (can_yes_continue, can_no_continue) {
            (true, true) => yes_value.joined(no_value),
            (true, false) => yes_value,
            (false, true) => no_value,
            _ => Datum::default(),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_guard_match_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        is_meta: bool,
        arms: &[lang_syntax::syntax::GuardArm],
        helpers: &[lang_syntax::syntax::StmtId],
        span: Span,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let mut inner = Box::new(ctx.clone());
        inner.scope = span;
        for &helper in helpers {
            self.statement(&mut inner, ledger, helper, false);
        }
        if is_meta
            && let Some(&chosen) = self.program.staging.meta_match_decisions.get(&span)
            && let Some(arm) = arms.get(chosen)
        {
            return match arm {
                lang_syntax::syntax::GuardArm::Wildcard(body) => {
                    let val = self.eval_expr_or_exit(&mut inner, ledger, *body, exit);
                    ctx.return_values = inner.return_values;
                    val
                }
                lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                    if condition.has_let() {
                        let _ = self.condition(&mut inner, ledger, condition, true);
                    }
                    let val = self.eval_expr_or_exit(&mut inner, ledger, *body, exit);
                    ctx.return_values = inner.return_values;
                    val
                }
            };
        }
        let before = Box::new(ledger.clone());
        let mut fallthrough = Box::new(ledger.clone());
        let mut alternatives = Vec::new();
        let mut output: Option<Datum> = None;
        for (idx, arm) in arms.iter().enumerate() {
            if fallthrough.no_continuation {
                break;
            }
            match arm {
                lang_syntax::syntax::GuardArm::Wildcard(body) => {
                    let mut arm_ctx = Box::new((*inner).clone());
                    let mut arm_ledger = Box::new((*fallthrough).clone());
                    arm_ledger.take_choice(span, idx);
                    self.consume_dbm_drained_containers(
                        &mut arm_ledger,
                        self.ast(ctx.file).expr(*body).span,
                    );
                    let val = self.eval_expr_or_exit(&mut arm_ctx, &mut arm_ledger, *body, exit);
                    ctx.return_values = arm_ctx.return_values;
                    if !arm_ledger.no_continuation {
                        output = Some(match output {
                            Some(prev) => val.joined(prev),
                            None => val,
                        });
                        alternatives.push(*arm_ledger);
                    }
                    fallthrough.no_continuation = true;
                }
                lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                    let mut arm_ctx = Box::new((*inner).clone());
                    let mut arm_ledger = Box::new((*fallthrough).clone());
                    arm_ledger.take_choice(span, idx);
                    let matched = self.condition(&mut arm_ctx, &mut arm_ledger, condition, true);
                    if matched && arm_ctx.reachable {
                        self.consume_dbm_drained_containers(
                            &mut arm_ledger,
                            self.ast(ctx.file).expr(*body).span,
                        );
                        let val =
                            self.eval_expr_or_exit(&mut arm_ctx, &mut arm_ledger, *body, exit);
                        ctx.return_values = arm_ctx.return_values;
                        if !arm_ledger.no_continuation {
                            output = Some(match output {
                                Some(prev) => val.joined(prev),
                                None => val,
                            });
                            alternatives.push(*arm_ledger);
                        }
                    }
                    let mut next_ctx = Box::new((*inner).clone());
                    let _ = self.condition(&mut next_ctx, &mut fallthrough, condition, false);
                }
            }
        }
        ledger.merge(&before, &alternatives);
        output.unwrap_or_default()
    }

    #[inline(never)]
    fn eval_mapped_record_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        pattern: lang_syntax::syntax::PatternId,
        body: ExprId,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let mut record = Datum::source(span, Access::Mut, true);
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
        let mut tuple = Datum::source(span, Access::Mut, true);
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
        args: Option<&[lang_syntax::syntax::Argument]>,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let mut result = Datum::source(span, Access::Mut, true);
        if let Some(args) = args {
            for (i, arg) in args.iter().enumerate() {
                let arg_span = ast.expr(arg.value).span;
                let mut datum = self.expr(ctx, ledger, arg.value);
                if self.program.is_must_consume(self.ty(arg_span)) {
                    self.consume_linear(ctx, ledger, &mut datum);
                }
                let datum = self.receive_member(ctx, ledger, datum, Access::Immutable, arg_span);
                result
                    .members
                    .insert(Coordinate::Index(i.to_string()), datum);
            }
        }
        result
    }

    #[inline(never)]
    fn eval_meta_access(&mut self, ctx: &Context, inner: ExprId, span: Span) -> Datum {
        let mut meta_ctx = Box::new(Context::new(span));
        meta_ctx.file = ctx.file;
        meta_ctx.hir_scope = ctx.hir_scope;
        meta_ctx.runtime = false;
        let mut meta_ledger = Box::new(Ledger::default());
        let _ = self.expr(&mut meta_ctx, &mut meta_ledger, inner);
        self.check_linear(&meta_ledger, &BTreeSet::new());
        self.snapshot_value(span)
    }
}
