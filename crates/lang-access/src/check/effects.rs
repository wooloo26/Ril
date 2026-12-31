use super::*;

impl Analyzer<'_> {
    pub(super) fn effect(&mut self, ctx: &Context, ledger: &Ledger, effect: &str, span: Span) {
        self.use_effect(ctx, ledger, Obligation::Effect(effect.into()), span, None);
    }

    pub(super) fn use_effect_var(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        var: DefinitionId,
        direct: bool,
        span: Span,
    ) {
        self.use_effect_var_if(ctx, ledger, var, direct, span, None);
    }

    pub(super) fn use_effect_var_if(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        var: DefinitionId,
        direct: bool,
        span: Span,
        condition: Option<Fact>,
    ) {
        if ctx.probing_defer || !ctx.reachable || ctx.handled_effect_vars.contains(&var) {
            return;
        }
        let mut report = |diagnostic| {
            if let Some(premise) = &condition {
                self.deferred_errors
                    .push((vec![premise.clone()], diagnostic));
            } else {
                self.error_diag(diagnostic);
            }
        };
        if !direct && ctx.no_ctl.is_some() {
            report(Diagnostic::error(
                Code::E0616,
                span,
                "unconstrained effect row parameter may contain ctl and is prohibited in defer cleanup or fn handler arm; constrain with '@no(ctl)'",
            ));
        }
        if !direct {
            let unarmed: Vec<_> = ledger
                .pending_linear()
                .filter(|occ| {
                    !ledger.linear_armed.get(*occ).is_some_and(|defer_span| {
                        ctx.ctl_boundary.is_none_or(|b| {
                            defer_span.file == b.file
                                && defer_span.start >= b.start
                                && defer_span.end <= b.end
                        })
                    })
                })
                .map(|occ| occ.span)
                .collect();
            for handle_span in unarmed {
                let mut diag = Diagnostic::error(
                    Code::E0625,
                    span,
                    "must-consume value must be managed by an armed defer across effect row call",
                );
                if handle_span != span {
                    diag = diag.with_label(handle_span, "unarmed must-consume value created here");
                }
                report(diag);
            }
        }
        self.rules.push(Rule {
            premises: condition.into_iter().collect(),
            conclusion: Fact {
                owner: ctx.owner,
                obligation: if direct {
                    Obligation::DirectEffectVar(var)
                } else {
                    Obligation::EffectVar(var)
                },
            },
        });
    }

    /// Cleanup cannot suspend. For a mixed effect charge the direct
    /// operations individually so a ctl-only instance needs no handler.
    pub(super) fn charge_cleanup_effect(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        effect: &str,
        span: Span,
        condition: Option<Fact>,
    ) {
        if effect == "io" {
            self.use_effect(
                ctx,
                ledger,
                Obligation::DirectEffect(effect.to_owned()),
                span,
                condition,
            );
            return;
        }
        for op in self.effect_operations(effect) {
            if !self.program.hir.is_ctl_operation(op.id) {
                self.use_effect(
                    ctx,
                    ledger,
                    Obligation::Operation(op),
                    span,
                    condition.clone(),
                );
            }
        }
    }

    pub(super) fn use_open_effect(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        direct: bool,
        span: Span,
    ) {
        if ctx.probing_defer || !ctx.reachable {
            return;
        }
        if !direct && ctx.no_ctl.is_some() {
            self.error(
                Code::E0616,
                span,
                "open '@..' callback may contain ctl and is prohibited in defer cleanup or fn handler arm; use '@.. @no(ctl)'",
            );
        }
        if !direct {
            let unarmed: Vec<_> = ledger
                .pending_linear()
                .filter(|occ| {
                    !ledger.linear_armed.get(*occ).is_some_and(|defer_span| {
                        ctx.ctl_boundary.is_none_or(|b| {
                            defer_span.file == b.file
                                && defer_span.start >= b.start
                                && defer_span.end <= b.end
                        })
                    })
                })
                .map(|occ| occ.span)
                .collect();
            for handle_span in unarmed {
                let mut diag = Diagnostic::error(
                    Code::E0625,
                    span,
                    "must-consume value must be managed by an armed defer across open '@' call",
                );
                if handle_span != span {
                    diag = diag.with_label(handle_span, "unarmed must-consume value created here");
                }
                self.error_diag(diag);
            }
        }
        self.seed(
            ctx,
            if direct {
                Obligation::DirectOpenEffect
            } else {
                Obligation::OpenEffect
            },
        );
    }

    pub(super) fn operation(&self, id: DefinitionId, path: Span) -> Option<Operation> {
        Operation::at(self.program, id, path)
    }

    pub(super) fn effect_operations(&self, effect: &str) -> Vec<Operation> {
        let hir = &self.program.hir;
        let Some(definition) = self.program.effect_definition(effect) else {
            return Vec::new();
        };
        hir.effect_operations(definition)
            .map(|id| Operation {
                id,
                effect: effect.to_owned(),
            })
            .collect()
    }

    pub(super) fn use_effect(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        obligation: Obligation,
        span: Span,
        if_exercised: Option<Fact>,
    ) {
        if ctx.probing_defer || !ctx.reachable {
            return;
        }
        let is_direct_effect = matches!(&obligation, Obligation::DirectEffect(_));
        let (label, operations) = match &obligation {
            Obligation::Operation(operation) => (operation.effect.clone(), vec![operation.clone()]),
            Obligation::Effect(effect) | Obligation::DirectEffect(effect) => {
                (effect.clone(), self.effect_operations(effect))
            }
            _ => lang_source::ice!("expected effect obligation"),
        };
        let is_handled = if operations.is_empty() {
            ctx.handled_effects.contains(&label)
        } else {
            operations.iter().all(|id| ctx.handlers.contains_key(id))
        };
        if is_handled {
            if !is_direct_effect
                && ctx.no_ctl.is_some()
                && operations
                    .iter()
                    .any(|op| ctx.outer_ctl_handlers.contains(op))
            {
                let diag = Diagnostic::error(
                    Code::E0616,
                    span,
                    "outer ctl effect handler cannot be invoked inside derive",
                );
                if let Some(fact) = &if_exercised {
                    self.deferred_errors.push((vec![fact.clone()], diag));
                } else {
                    self.error_diag(diag);
                }
            }
            for op in &operations {
                if !is_direct_effect
                    && self.program.hir.is_ctl_operation(op.id)
                    && ctx.ctl_boundary.is_none_or(|b| {
                        b.file != ctx.owner.file
                            || b.start < ctx.owner.start
                            || b.end > ctx.owner.end
                    })
                {
                    self.rules.push(Rule {
                        premises: if_exercised.iter().cloned().collect(),
                        conclusion: Fact {
                            owner: ctx.owner,
                            obligation: Obligation::CtlHandler,
                        },
                    });
                }
                if let Some(handler) = ctx.handlers.get(op) {
                    self.link_invocation_if(ctx, handler, if_exercised.as_ref());
                    if handler.live_callable_state
                        || handler
                            .origins()
                            .any(|origin| origin.mode != Access::Immutable)
                    {
                        self.rules.push(Rule {
                            premises: if_exercised.iter().cloned().collect(),
                            conclusion: Fact {
                                owner: ctx.owner,
                                obligation: Obligation::StatefulHandler,
                            },
                        });
                    }
                }
            }
            return;
        }
        let has_ctl = match &obligation {
            Obligation::Operation(op) => self.program.hir.is_ctl_operation(op.id),
            Obligation::Effect(effect) => self.program.effect_has_ctl(effect),
            _ => false,
        };
        if has_ctl && ctx.no_ctl.is_some() {
            let diag = Diagnostic::error(
                Code::E0616,
                span,
                "unhandled ctl effect is prohibited in defer cleanup, fn handler arm, or derive",
            );
            if let Some(fact) = &if_exercised {
                self.deferred_errors.push((vec![fact.clone()], diag));
            } else {
                self.error_diag(diag);
            }
        }
        if has_ctl {
            let unarmed: Vec<_> = ledger
                .pending_linear()
                .filter(|occ| {
                    !ledger.linear_armed.get(*occ).is_some_and(|defer_span| {
                        ctx.ctl_boundary.is_none_or(|b| {
                            defer_span.file == b.file
                                && defer_span.start >= b.start
                                && defer_span.end <= b.end
                        })
                    })
                })
                .map(|occ| occ.span)
                .collect();
            for handle_span in unarmed {
                let mut diag = Diagnostic::error(
                    Code::E0625,
                    span,
                    "must-consume value must be managed by an armed defer across unhandled ctl call",
                );
                if handle_span != span {
                    diag = diag.with_label(handle_span, "unarmed must-consume value created here");
                }
                if let Some(fact) = &if_exercised {
                    self.deferred_errors.push((vec![fact.clone()], diag));
                } else {
                    self.error_diag(diag);
                }
            }
        }
        let local_effect = self
            .program
            .effect_definition(&label)
            .is_some_and(|definition| {
                ctx.local_effects
                    .contains(&self.program.hir.effect_label(definition))
            });
        let error = if local_effect {
            Some((
                Code::E0612,
                "effect must be handled in its declaring block".into(),
            ))
        } else if !ctx.in_function {
            Some((
                Code::E0202,
                format!("top-level initialization cannot perform @{label}"),
            ))
        } else {
            None
        };
        if let Some((code, message)) = error {
            if let Some(fact) = if_exercised {
                self.deferred_errors
                    .push((vec![fact], Diagnostic::error(code, span, message)));
            } else {
                self.error(code, span, message);
            }
        } else {
            self.effect_sites.entry((ctx.owner, label)).or_insert(span);
            self.rules.push(Rule {
                premises: if_exercised.into_iter().collect(),
                conclusion: Fact {
                    owner: ctx.owner,
                    obligation,
                },
            });
        }
    }

    pub(super) fn requirement(
        &mut self,
        ctx: &Context,
        span: Span,
        obligation: Obligation,
        msg: &'static str,
    ) {
        if ctx.reachable && !ctx.probing_defer {
            self.requirements.push(Requirement {
                fact: Fact {
                    owner: ctx.owner,
                    obligation,
                },
                span,
                message: msg,
            });
        }
    }

    pub(super) fn record_effect_use(
        &self,
        function: &DefinitionCheck,
        summary: &mut Summary,
        effect: &str,
        operation: Option<DefinitionId>,
    ) {
        summary.effects.push(effect.to_owned());
        for (declaration, declared) in function.declared.effects.iter().enumerate() {
            if self.program.effect_covers(declared, effect) {
                summary.effect_uses.push(EffectUse {
                    declaration,
                    effect: effect.to_owned(),
                    operation: operation.map(|operation| self.program.hir.export_name(operation)),
                });
            }
        }
    }

    pub(super) fn charge_latent_effects(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        span: Span,
    ) {
        self.charge_latent_effects_if(ctx, ledger, value, span, None);
    }

    pub(super) fn charge_latent_effects_if(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        span: Span,
        if_exercised: Option<&Fact>,
    ) {
        for (id, effect) in &value.latent_operations {
            self.use_effect(
                ctx,
                ledger,
                Obligation::Operation(Operation {
                    id: *id,
                    effect: effect.clone(),
                }),
                span,
                if_exercised.cloned(),
            );
        }
        for effect in &value.latent_effects {
            self.use_effect(
                ctx,
                ledger,
                Obligation::Effect(effect.clone()),
                span,
                if_exercised.cloned(),
            );
        }
        for &var in &value.latent_effect_vars {
            self.use_effect_var(ctx, ledger, var, false, span);
        }
        for &var in &value.latent_direct_effect_vars {
            self.use_effect_var(ctx, ledger, var, true, span);
        }
        if value.latent_open_effect || value.latent_direct_open_effect {
            self.use_open_effect(
                ctx,
                ledger,
                value.latent_direct_open_effect && !value.latent_open_effect,
                span,
            );
        }
    }

    pub(super) fn charge_latent_effects_filtered_if(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        covered: &[String],
        span: Span,
        if_exercised: Option<&Fact>,
    ) {
        for (id, effect) in &value.latent_operations {
            if covered
                .iter()
                .any(|cov| self.program.effect_covers(cov, effect))
            {
                continue;
            }
            self.use_effect(
                ctx,
                ledger,
                Obligation::Operation(Operation {
                    id: *id,
                    effect: effect.clone(),
                }),
                span,
                if_exercised.cloned(),
            );
        }
        for effect in &value.latent_effects {
            if covered
                .iter()
                .any(|cov| self.program.effect_covers(cov, effect))
            {
                continue;
            }
            self.use_effect(
                ctx,
                ledger,
                Obligation::Effect(effect.clone()),
                span,
                if_exercised.cloned(),
            );
        }
        for &var in &value.latent_effect_vars {
            self.use_effect_var(ctx, ledger, var, false, span);
        }
        for &var in &value.latent_direct_effect_vars {
            self.use_effect_var(ctx, ledger, var, true, span);
        }
        if value.latent_open_effect || value.latent_direct_open_effect {
            self.use_open_effect(
                ctx,
                ledger,
                value.latent_direct_open_effect && !value.latent_open_effect,
                span,
            );
        }
    }

    pub(super) fn has_unhandled_ctl_filtered(
        &self,
        ctx: &Context,
        value: &Datum,
        ty: &Ty,
        covered: &[String],
    ) -> bool {
        if value.latent_open_effect || !value.latent_effect_vars.is_empty() {
            return true;
        }
        if value.latent_operations.iter().any(|(id, effect)| {
            self.program.hir.is_ctl_operation(*id)
                && !covered
                    .iter()
                    .any(|cov| self.program.effect_covers(cov, effect))
                && !ctx.handlers.contains_key(&Operation {
                    id: *id,
                    effect: effect.clone(),
                })
        }) {
            return true;
        }
        let check_effect = |effect: &str| {
            if covered
                .iter()
                .any(|cov| self.program.effect_covers(cov, effect))
                || !self.program.effect_has_ctl(effect)
            {
                return false;
            }
            let ops = self.effect_operations(effect);
            if ops.is_empty() {
                !ctx.handled_effects.contains(effect)
            } else {
                ops.iter().any(|op| {
                    self.program.hir.is_ctl_operation(op.id) && !ctx.handlers.contains_key(op)
                })
            }
        };
        if value.latent_effects.iter().any(|eff| check_effect(eff)) {
            return true;
        }
        if let Ty::Callable(sig) = ty
            && !sig.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
            && (sig.open_effects
                || !sig.effect_vars.is_empty()
                || sig.effects.iter().any(|eff| check_effect(eff)))
        {
            return true;
        }
        false
    }

    pub(super) fn named_value_has_live_state(
        &mut self,
        id: DefinitionId,
        _ctx: &Context,
        ledger: &Ledger,
    ) -> bool {
        let mut captured = self
            .function_syntax(id)
            .into_iter()
            .flat_map(|fun| &fun.signature.obligations.state)
            .filter(|clause| clause.kind == StateKind::Environment)
            .flat_map(|clause| &clause.bindings);
        captured.any(|(storage, path)| {
            storage.variable
                || storage.mode != Mode::Plain
                || self
                    .declaration(path.span)
                    .and_then(|decl| ledger.slots.get(&decl))
                    .is_some_and(|slot| {
                        slot.variable
                            || slot.value.contains_live_callable_environment()
                            || slot
                                .value
                                .origins()
                                .any(|root| root.mode != Access::Immutable)
                    })
        })
    }

    pub(super) fn named_outer_captures(
        &self,
        id: DefinitionId,
        ledger: &Ledger,
    ) -> BTreeMap<Span, Option<(bool, Mode)>> {
        fn merge_capture(
            existing: Option<(bool, Mode)>,
            incoming: Option<(bool, Mode)>,
        ) -> Option<(bool, Mode)> {
            let rank = |mode: Mode| match mode {
                Mode::Shared => 3,
                Mode::Mut => 2,
                Mode::Ref => 1,
                _ => 0,
            };
            match (existing, incoming) {
                (Some((v1, m1)), Some((v2, m2))) => {
                    Some((v1 || v2, if rank(m2) > rank(m1) { m2 } else { m1 }))
                }
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            }
        }

        let root_def = self.program.hir.definition(id);
        let Some(root_stmt) = root_def.stmt else {
            return BTreeMap::new();
        };
        let root_file = root_def.name.span.file;
        let root_ast = self.ast(root_file);
        let root_fn_span = root_ast.stmt(root_stmt).span;
        let mut captures: BTreeMap<Span, Option<(bool, Mode)>> = BTreeMap::new();
        let mut visited_fns = BTreeSet::new();
        let mut work = vec![id];
        while let Some(cur_id) = work.pop() {
            if !visited_fns.insert(cur_id) {
                continue;
            }
            let cur_def = self.program.hir.definition(cur_id);
            let Some(stmt_id) = cur_def.stmt else {
                continue;
            };
            if cur_def.name.span.file != root_file {
                continue;
            }
            let ast = self.ast(root_file);
            let cur_stmt_span = ast.stmt(stmt_id).span;
            let StmtKind::Function(fun) = &ast.stmt(stmt_id).value.kind else {
                continue;
            };
            for (storage, path) in fun
                .signature
                .obligations
                .state
                .iter()
                .filter(|clause| clause.kind == StateKind::Environment)
                .flat_map(|clause| &clause.bindings)
            {
                if let Some(binding) = self.declaration(path.span)
                    && ledger.slots.contains_key(&binding)
                {
                    let entry = captures.entry(binding).or_insert(None);
                    *entry = merge_capture(*entry, Some((storage.variable, storage.mode)));
                }
            }
            let mut spans = Vec::new();
            if let Some(body_id) = fun.body {
                spans.push(ast.expr(body_id).span);
            }
            for &h in &fun.helpers {
                spans.push(ast.stmt(h).span);
            }
            for scan_span in spans {
                for (_, ref_id) in self.program.hir.references_within(scan_span) {
                    if self.program.staging.meta_parameters.contains(&ref_id) {
                        continue;
                    }
                    let rdef = self.program.hir.definition(ref_id);
                    let rspan = rdef.name.span;
                    match rdef.kind {
                        DefinitionKind::Local => {
                            let inside_cur = rspan.file == root_file
                                && rspan.start >= cur_stmt_span.start
                                && rspan.end <= cur_stmt_span.end;
                            let inside_root = rspan.file == root_file
                                && rspan.start >= root_fn_span.start
                                && rspan.end <= root_fn_span.end;
                            if !inside_cur && !inside_root && ledger.slots.contains_key(&rspan) {
                                captures.entry(rspan).or_insert(None);
                            }
                        }
                        DefinitionKind::Function => {
                            if let Some(target_stmt) = rdef.stmt
                                && rspan.file == root_file
                                && !ast.items.contains(&target_stmt)
                            {
                                work.push(ref_id);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        captures
    }
}
