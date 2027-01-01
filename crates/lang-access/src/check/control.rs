use super::*;

struct MatchSpec<'a> {
    mode: Mode,
    arms: &'a [MatchArm],
    span: Span,
    exit: Option<ExitContext<'a>>,
}

impl Analyzer<'_> {
    fn selected_if(&self, span: Span) -> Option<bool> {
        self.match_instances
            .iter()
            .rev()
            .find_map(|case| case.meta_if_decisions.get(&span))
            .or_else(|| self.program.staging.meta_if_decisions.get(&span))
            .copied()
    }

    fn selected_arm(&self, span: Span) -> Option<usize> {
        self.match_instances
            .iter()
            .rev()
            .find_map(|case| case.meta_match_decisions.get(&span))
            .or_else(|| self.program.staging.meta_match_decisions.get(&span))
            .copied()
    }

    fn match_value(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        value: &Datum,
        spec: MatchSpec<'_>,
    ) -> Datum {
        let MatchSpec {
            mode,
            arms,
            span,
            exit,
        } = spec;
        let ast = self.ast(ctx.file);
        if mode == Mode::Via
            && !arms
                .iter()
                .any(|arm| arm.any_case(&mut |pat, _, _| Self::pattern_has_binding(ast, pat)))
        {
            if ctx.via.is_empty() && !ctx.member_via {
                self.error(Code::E0412, span, "match via requires a mode template");
            } else {
                self.error(
                    Code::E0550,
                    span,
                    "via is redundant on a match that introduces no bindings",
                );
            }
        }
        let before = ledger.clone();
        let mut missed = Some(BTreeSet::new());
        let mut alternatives = Vec::new();
        let mut output = None;
        let mut choice_idx = 0usize;
        if let Some(instances) = self.program.staging.specialized_match_arms.get(&span) {
            // Each specialization starts with the original scrutinee. Within
            // one specialization, pattern failures continue to the next case.
            for cases in instances {
                missed = Some(BTreeSet::new());
                for case in cases {
                    self.match_instances.push(case);
                    self.match_value_arms(
                        ctx,
                        &before,
                        value,
                        MatchSpec {
                            mode,
                            arms: std::slice::from_ref(&case.arm),
                            span,
                            exit,
                        },
                        &mut missed,
                        &mut alternatives,
                        &mut output,
                        &mut choice_idx,
                    );
                    self.match_instances.pop();
                }
            }
        } else {
            self.match_value_arms(
                ctx,
                &before,
                value,
                MatchSpec {
                    mode,
                    arms,
                    span,
                    exit,
                },
                &mut missed,
                &mut alternatives,
                &mut output,
                &mut choice_idx,
            );
        }
        ledger.merge(&before, &alternatives);
        output.unwrap_or_default()
    }

    #[allow(clippy::too_many_arguments)]
    fn match_value_arms(
        &mut self,
        ctx: &mut Context,
        before: &Ledger,
        value: &Datum,
        spec: MatchSpec<'_>,
        missed: &mut Option<BTreeSet<ResultOccurrence>>,
        alternatives: &mut Vec<Ledger>,
        output: &mut Option<Datum>,
        choice_idx: &mut usize,
    ) {
        let MatchSpec {
            mode,
            arms,
            span,
            exit,
        } = spec;
        let ast = self.ast(ctx.file);
        for arm in arms {
            match arm {
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Each {
                    pattern,
                    items: inner,
                    span: mr_span,
                    ..
                }) => {
                    if self
                        .program
                        .staging
                        .concrete_mapped
                        .get(mr_span)
                        .is_some_and(Vec::is_empty)
                    {
                        continue;
                    }
                    let mut scoped_before = before.clone();
                    self.bind(
                        ctx,
                        &mut scoped_before,
                        *pattern,
                        &Storage::default(),
                        Datum::default(),
                        BindingSite::ScopedPattern,
                    );
                    let prior_alts = alternatives.len();
                    self.match_value_arms(
                        ctx,
                        &scoped_before,
                        value,
                        MatchSpec {
                            mode,
                            arms: inner,
                            span,
                            exit,
                        },
                        missed,
                        alternatives,
                        output,
                        choice_idx,
                    );
                    for alt in alternatives.iter_mut().skip(prior_alts) {
                        alt.slots.retain(|id, _| before.slots.contains_key(id));
                    }
                }
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Select {
                    yes,
                    no,
                    span: mi_span,
                    ..
                }) => match self.selected_if(*mi_span) {
                    Some(true) => self.match_value_arms(
                        ctx,
                        before,
                        value,
                        MatchSpec {
                            mode,
                            arms: yes,
                            span,
                            exit,
                        },
                        missed,
                        alternatives,
                        output,
                        choice_idx,
                    ),
                    Some(false) => self.match_value_arms(
                        ctx,
                        before,
                        value,
                        MatchSpec {
                            mode,
                            arms: no,
                            span,
                            exit,
                        },
                        missed,
                        alternatives,
                        output,
                        choice_idx,
                    ),
                    None => {
                        self.match_value_arms(
                            ctx,
                            before,
                            value,
                            MatchSpec {
                                mode,
                                arms: yes,
                                span,
                                exit,
                            },
                            missed,
                            alternatives,
                            output,
                            choice_idx,
                        );
                        self.match_value_arms(
                            ctx,
                            before,
                            value,
                            MatchSpec {
                                mode,
                                arms: no,
                                span,
                                exit,
                            },
                            missed,
                            alternatives,
                            output,
                            choice_idx,
                        );
                    }
                },
                MatchArm::Case {
                    pattern,
                    guard,
                    body: arm_body,
                } => {
                    let index = *choice_idx;
                    *choice_idx += 1;
                    let Some(prefix) = missed.clone() else { break };
                    let tests = self
                        .pattern_tests(ctx, before, *pattern, value)
                        .after(&prefix);
                    *missed = tests.missed;
                    let Some(inspected) = tests.matched else {
                        continue;
                    };
                    let mut inside = before.clone();
                    inside.mark_inspected(inspected);
                    inside.take_choice(span, index);
                    let mut local_ctx = ctx.clone();
                    local_ctx.scope = ast.pattern(*pattern).span.join(ast.expr(*arm_body).span);
                    let storage = Storage {
                        mode,
                        ..Storage::default()
                    };
                    self.bind(
                        &local_ctx,
                        &mut inside,
                        *pattern,
                        &storage,
                        value.clone(),
                        BindingSite::ScopedPattern,
                    );
                    if let Some(guard) = guard {
                        let consumed_before = inside.linear_consumed.len();
                        let pre_guard_linear: std::collections::BTreeSet<_> =
                            inside.pending_linear().cloned().collect();
                        let mut guard_takes_arm = true;
                        let mut guard_always_true = true;
                        for item in &guard.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(expr) => {
                                    self.expr(&mut local_ctx, &mut inside, *expr);
                                    if inside.linear_consumed.len() > consumed_before {
                                        self.error(
                                            Code::E0553,
                                            ast.expr(*expr).span,
                                            "match guard cannot consume a must-consume value",
                                        );
                                    }
                                    let truth = self.literal_bool(&local_ctx, *expr);
                                    if truth != Some(true) {
                                        guard_always_true = false;
                                        if !inside.no_continuation {
                                            self.check_linear(&inside, &pre_guard_linear);
                                        }
                                    }
                                    if truth == Some(false) {
                                        guard_takes_arm = false;
                                        break;
                                    }
                                }
                                lang_syntax::syntax::ConditionItem::Let {
                                    mode,
                                    pattern,
                                    value,
                                    ..
                                } => {
                                    guard_always_true = false;
                                    let val = self.expr(&mut local_ctx, &mut inside, *value);
                                    if inside.linear_consumed.len() > consumed_before {
                                        self.error(
                                            Code::E0553,
                                            ast.expr(*value).span,
                                            "match guard cannot consume a must-consume value",
                                        );
                                    }
                                    if !inside.no_continuation {
                                        self.check_linear(&inside, &pre_guard_linear);
                                    }
                                    self.check_via_pattern(&local_ctx, *pattern, *mode);
                                    if !self.bind_on_match(
                                        &local_ctx,
                                        &mut inside,
                                        *pattern,
                                        &Storage {
                                            mode: *mode,
                                            ..Storage::default()
                                        },
                                        &val,
                                        BindingSite::ScopedPattern,
                                    ) {
                                        guard_takes_arm = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if !guard_always_true && !inside.no_continuation {
                            *missed = results::alternatives(
                                missed.clone(),
                                Some(inside.inspected.clone()),
                            );
                        }
                        if !guard_takes_arm {
                            continue;
                        }
                    }
                    self.consume_dbm_drained_containers(&mut inside, ast.expr(*arm_body).span);
                    let body = self.eval_expr_or_exit(&mut local_ctx, &mut inside, *arm_body, exit);
                    let prior = ctx.return_values.len();
                    ctx.return_values
                        .extend(local_ctx.return_values.into_iter().skip(prior));
                    if self.ty(ast.expr(*arm_body).span) != &Ty::Never && !inside.no_continuation {
                        *output = Some(
                            output
                                .take()
                                .map_or_else(|| body.clone(), |v: Datum| v.joined(body.clone())),
                        );
                        alternatives.push(inside);
                    }
                }
            }
        }
    }

    pub(super) fn condition(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        condition: &Condition,
        matched: bool,
    ) -> bool {
        if let [single] = condition.items.as_slice() {
            return match single {
                lang_syntax::syntax::ConditionItem::Expr(value) => {
                    self.expr_with_truth(ctx, ledger, *value, Some(matched));
                    true
                }
                lang_syntax::syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let value = self.expr(ctx, ledger, *value);
                    if matched {
                        self.check_via_pattern(ctx, *pattern, *mode);
                        return self.bind_on_match(
                            ctx,
                            ledger,
                            *pattern,
                            &Storage {
                                mode: *mode,
                                ..Storage::default()
                            },
                            &value,
                            BindingSite::ScopedPattern,
                        );
                    }
                    let alternatives = self
                        .pattern_paths(ctx, ledger, *pattern, &value, false)
                        .into_iter()
                        .map(|(mut ledger, _)| {
                            ledger.consume_datum_linear(&value);
                            ledger
                        })
                        .collect();
                    ledger.continue_at_pattern(alternatives)
                }
            };
        }

        if matched {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(value) => {
                        self.expr_with_truth(ctx, ledger, *value, Some(true));
                    }
                    lang_syntax::syntax::ConditionItem::Let {
                        mode,
                        pattern,
                        value,
                        ..
                    } => {
                        let val = self.expr(ctx, ledger, *value);
                        self.check_via_pattern(ctx, *pattern, *mode);
                        if !self.bind_on_match(
                            ctx,
                            ledger,
                            *pattern,
                            &Storage {
                                mode: *mode,
                                ..Storage::default()
                            },
                            &val,
                            BindingSite::ScopedPattern,
                        ) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }

        // Failure path of a multi-item chain: check each short-circuit failure point for leaked
        // chain-local linear bindings (E0625) and merge all reachable failure ledgers.
        let before = ledger.clone();
        let pre_linear: std::collections::BTreeSet<_> = before.pending_linear().cloned().collect();
        let mut running = before.clone();
        let mut failures = Vec::new();
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(value) => {
                    self.expr(ctx, &mut running, *value);
                    if !running.no_continuation {
                        let fail_ledger = running.clone();
                        if ctx.reachable {
                            self.check_linear(&fail_ledger, &pre_linear);
                        }
                        failures.push(fail_ledger);
                    }
                }
                lang_syntax::syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let val = self.expr(ctx, &mut running, *value);
                    let fail_paths = self.pattern_paths(ctx, &running, *pattern, &val, false);
                    for (mut alt, _) in fail_paths {
                        alt.consume_datum_linear(&val);
                        if ctx.reachable && !alt.no_continuation {
                            self.check_linear(&alt, &pre_linear);
                        }
                        if !alt.no_continuation {
                            failures.push(alt);
                        }
                    }
                    self.check_via_pattern(ctx, *pattern, *mode);
                    if !self.bind_on_match(
                        ctx,
                        &mut running,
                        *pattern,
                        &Storage {
                            mode: *mode,
                            ..Storage::default()
                        },
                        &val,
                        BindingSite::ScopedPattern,
                    ) {
                        break;
                    }
                }
            }
        }
        if failures.is_empty() {
            ledger.no_continuation = true;
            false
        } else {
            ledger.merge(&before, &failures);
            true
        }
    }

    pub(super) fn literal_bool(&self, ctx: &Context, id: ExprId) -> Option<bool> {
        match &self.ast(ctx.file).expr(id).value {
            Expr::Literal(value) if value.kind == LiteralKind::Bool => Some(value.text == "true"),
            Expr::Unary { op, value } if op.value == "!" => {
                self.literal_bool(ctx, *value).map(|value| !value)
            }
            _ => None,
        }
    }

    pub(super) fn result_constructor(&self, ctx: &Context, id: ExprId) -> bool {
        let ast = self.ast(ctx.file);
        let path = match &ast.expr(id).value {
            Expr::Call { callee, .. } => match &ast.expr(*callee).value {
                Expr::Path(path) => path,
                _ => return false,
            },
            Expr::Path(path) => path,
            _ => return false,
        };
        let Some(def_id) = self
            .program
            .hir
            .resolve(path.span)
            .and_then(|r| r.definition())
        else {
            return false;
        };
        matches!(
            self.program.hir.definition(def_id).kind,
            DefinitionKind::Variant(parent)
                if self.program.is_must_inspect_def(parent)
        )
    }

    pub(super) fn check_escaping_ctl_captures(
        &mut self,
        ledger: &Ledger,
        block_span: Span,
        ctl_span: Option<Span>,
    ) {
        let Some(ctl_start) = ctl_span else {
            return;
        };
        if !Self::ty_contains_ctl(self.program, self.ty(block_span)) {
            return;
        }
        let tail_span = Span::new(block_span.file, ctl_start.end, block_span.end);
        let outer_refs: Vec<(Span, Span)> = self
            .program
            .hir
            .references_within(tail_span)
            .filter_map(|(ref_span, def_id)| {
                let def = self.program.hir.definition(def_id);
                (def.kind == DefinitionKind::Local
                    && (def.name.span.start < ctl_start.end || def.name.span.end > block_span.end))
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

    #[inline(never)]
    pub(super) fn check_match_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let node = ast.expr(id);
        let span = node.span;
        let Expr::Match {
            is_meta,
            mode,
            value,
            arms,
        } = &node.value
        else {
            return Datum::default();
        };
        let (is_meta, mode, value) = (*is_meta, *mode, *value);
        let val_span = ast.expr(value).span;
        let mut value = if is_meta {
            let mut meta_ctx = ContextInner::new(val_span);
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
        if (is_meta || !ctx.runtime)
            && let Some(chosen) = self.selected_arm(span)
            && let Some(arm) = arms.get(chosen)
        {
            let single = std::slice::from_ref(arm);
            return self.match_value(
                ctx,
                ledger,
                &value,
                MatchSpec {
                    mode,
                    arms: single,
                    span,
                    exit,
                },
            );
        }
        let paths = ledger.variant_paths(&value);
        if paths.is_empty() {
            self.match_value(
                ctx,
                ledger,
                &value,
                MatchSpec {
                    mode,
                    arms,
                    span,
                    exit,
                },
            )
        } else {
            let before = ledger.clone();
            let mut alternatives = Vec::with_capacity(paths.len());
            let mut output = None;
            for (mut branch, selected) in paths {
                let value = self.match_value(
                    ctx,
                    &mut branch,
                    &selected,
                    MatchSpec {
                        mode,
                        arms,
                        span,
                        exit,
                    },
                );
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
    pub(super) fn check_if_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let node = ast.expr(id);
        let span = node.span;
        let Expr::If {
            is_meta,
            condition,
            yes,
            no,
        } = &node.value
        else {
            return Datum::default();
        };
        let (is_meta, yes, no) = (*is_meta, *yes, *no);
        if (is_meta || !ctx.runtime)
            && let Some(taken) = self.selected_if(span)
        {
            if let Some(test) = condition.as_single_expr() {
                let mut meta_ctx = ContextInner::new(ast.expr(test).span);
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
                        let mut meta_ctx = ContextInner::new(ast.expr(*value).span);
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
    pub(super) fn check_guard_match_access(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let node = ast.expr(id);
        let span = node.span;
        let Expr::GuardMatch { is_meta, arms } = &node.value else {
            return Datum::default();
        };
        let is_meta = *is_meta;
        let mut inner = Box::new(ctx.clone());
        inner.scope = span;
        if (is_meta || !ctx.runtime)
            && let Some(chosen) = self.selected_arm(span)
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
}
