use std::collections::HashSet;

use lang_source::diag::Code;
use lang_syntax::syntax::{self, Expr, StmtKind};

use crate::{
    Ty,
    check::{Checker, Env},
    expr::ExprCheckCtx,
};

impl Checker<'_> {
    pub(super) fn check_ctl_block_tail(
        &mut self,
        env: &mut Env,
        statements: &[syntax::StmtId],
        expected: Option<&Ty>,
        check_tail: bool,
        tail_checked_inside: &mut bool,
        ctl_arm_results: &mut Vec<Ty>,
    ) -> Ty {
        let mut result = Ty::Unit;
        let mut direct_handlers: Vec<syntax::Handler> = Vec::new();
        let mut saved_pre_direct: Option<HashSet<String>> = None;
        let mut handler_arm_effects: HashSet<String> = HashSet::new();
        for (idx, &item) in statements.iter().enumerate() {
            let last = idx + 1 == statements.len();
            if let StmtKind::WithExpr { desugared, .. } =
                self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                let right = self.expr(env, desugared, expected);
                if result != Ty::Never {
                    result = right;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                break;
            }
            if let StmtKind::With(handler) = &self.ast(env.ctx.file).stmt(item).value.kind {
                if !handler.is_ctl {
                    let handler = handler.as_ref().clone();
                    if saved_pre_direct.is_none() {
                        saved_pre_direct = Some(std::mem::take(&mut env.flow.effects.effects_seen));
                    }
                    let body_so_far = std::mem::take(&mut env.flow.effects.effects_seen);
                    let _ = self.statement(env, item, last);
                    handler_arm_effects.extend(std::mem::take(&mut env.flow.effects.effects_seen));
                    env.flow.effects.effects_seen = body_so_far;
                    direct_handlers.push(handler);
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                let pre_refinements = env.flow.refinements.clone();
                let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let rest = statements.get(idx + 1..).unwrap_or_default();
                let body_res = self.check_ctl_block_tail(
                    env,
                    rest,
                    expected,
                    check_tail,
                    tail_checked_inside,
                    ctl_arm_results,
                );
                if result != Ty::Never {
                    result = body_res;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let body_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let body_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let body_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let handled = self.handled_effect_labels(env, std::slice::from_ref(handler));
                let residual = self.subtract_handled_effects(body_effects, &handled);
                env.flow.effects.effects_seen = saved_effects;
                env.flow
                    .effects
                    .effects_seen
                    .extend(residual.iter().cloned());
                env.flow.effects.effect_vars_seen = saved_effect_vars;
                env.flow.effects.effect_vars_seen.extend(body_effect_vars);
                env.flow.effects.open_effects_seen = saved_open || body_open;
                env.flow.effects.direct_open_effects_seen = saved_direct || body_direct;
                let mut arm_env = env.clone();
                arm_env.flow.refinements = pre_refinements;
                if let Some(arm_res) = self.check_handler_arm(
                    &mut arm_env,
                    handler,
                    expected,
                    &residual,
                    (body_open, body_direct),
                ) {
                    ctl_arm_results.push(arm_res);
                }
                env.merge_effects_from(&arm_env);
                break;
            }
            let right = if last
                && let StmtKind::Expr(expr) = self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                self.expr(env, expr, expected)
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            } else if last
                && right != Ty::Never
                && let Some(exp) = expected
            {
                let tail_span = self.ast(env.ctx.file).stmt(item).span;
                self.require(env, tail_span, &right, exp);
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if let Some(saved) = saved_pre_direct {
            let handled = self.handled_effect_labels(env, &direct_handlers);
            let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
            env.flow.effects.effects_seen = saved;
            env.flow.effects.effects_seen.extend(handler_arm_effects);
            env.flow
                .effects
                .effects_seen
                .extend(self.subtract_handled_effects(body_effects, &handled));
        }
        result
    }

    fn subtract_handled_effects(
        &self,
        body_effects: HashSet<String>,
        handled: &HashSet<String>,
    ) -> Vec<String> {
        let mut residual: Vec<String> = body_effects
            .into_iter()
            .filter(|e| !handled.contains(e))
            .flat_map(|e| self.expand_pure_spread_effect(&e))
            .filter(|e| !handled.contains(e))
            .collect();
        residual.sort();
        residual.dedup();
        residual
    }

    pub(super) fn handled_effect_labels(
        &mut self,
        env: &mut Env,
        handlers: &[syntax::Handler],
    ) -> HashSet<String> {
        let mut handled_ops: HashSet<(lang_hir::DefinitionId, String)> = HashSet::new();
        let mut candidates: Vec<(lang_hir::DefinitionId, String)> = Vec::new();
        let mut handled = HashSet::new();
        for handler in handlers {
            if let Some(op_id) = self.resolve(handler.operation.span)
                && let Some(eff_def) = self.hir.operation_effect(op_id)
            {
                let _ = self.operation_instance(env, op_id, &handler.operation);
                let label = self
                    .effects
                    .operation_effects
                    .get(&handler.operation.span)
                    .cloned()
                    .unwrap_or_else(|| self.hir.effect_label(eff_def));
                handled_ops.insert((op_id, label.clone()));
                candidates.push((eff_def, label));
            } else if let Some(eff_def) = self.resolve(handler.operation.span)
                && matches!(
                    self.hir.definition(eff_def).kind,
                    lang_hir::DefinitionKind::Effect(_)
                )
                && let Some(ops) = self
                    .effects
                    .effect_handler_ops
                    .get(&handler.operation.span)
                    .cloned()
            {
                let eff_label = self
                    .effects
                    .operation_effects
                    .get(&handler.operation.span)
                    .cloned()
                    .unwrap_or_else(|| self.hir.effect_label(eff_def));
                handled.insert(eff_label);
                for op in ops {
                    handled_ops.insert((op.operation, op.effect_label.clone()));
                    if let Some(owner) = self.hir.operation_effect(op.operation) {
                        candidates.push((owner, op.effect_label));
                    }
                }
            }
        }
        for (eff_def, label) in candidates {
            let ops: Vec<_> = self.hir.effect_operations(eff_def).collect();
            if !ops.is_empty()
                && ops.iter().all(|&op_id| {
                    handled_ops
                        .iter()
                        .any(|(h_op, h_lbl)| *h_op == op_id && h_lbl == &label)
                })
            {
                handled.insert(label);
            }
        }
        let handled_op_ids: HashSet<_> = handled_ops.iter().map(|(op_id, _)| *op_id).collect();
        let all_effects: Vec<_> = self
            .hir
            .definitions()
            .filter(|(_, d)| matches!(d.kind, lang_hir::DefinitionKind::Effect(_)))
            .map(|(id, _)| (id, self.hir.effect_label(id)))
            .collect();
        for (eff_def, label) in all_effects {
            let ops: Vec<_> = self.hir.effect_operations(eff_def).collect();
            if !ops.is_empty() && ops.iter().all(|op_id| handled_op_ids.contains(op_id)) {
                handled.insert(label);
            }
        }
        handled
    }

    pub(super) fn check_block(
        &mut self,
        env: &mut Env,
        statements: &[syntax::StmtId],
        helpers: &[syntax::StmtId],
        ctx: &mut ExprCheckCtx<'_>,
    ) -> Ty {
        let ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
        } = *ctx;
        let saved_defers = env.frame.active_defers.len();
        for &helper in helpers {
            if !matches!(
                &self.ast(env.ctx.file).stmt(helper).value.kind,
                StmtKind::Function(_)
            ) {
                self.statement(env, helper, false);
            }
        }
        let has_ctl_stmt = statements
            .iter()
            .take_while(|&&item| {
                !matches!(
                    self.ast(env.ctx.file).stmt(item).value.kind,
                    StmtKind::WithExpr { .. }
                )
            })
            .any(|&item| {
                matches!(
                    &self.ast(env.ctx.file).stmt(item).value.kind,
                    StmtKind::With(h) if h.is_ctl
                )
            });
        let ctl_answer = if has_ctl_stmt {
            Some(expected.cloned().unwrap_or_else(|| self.fresh()))
        } else {
            None
        };
        let mut result = Ty::Unit;
        let mut ctl_arm_results = Vec::new();
        let mut direct_handlers: Vec<syntax::Handler> = Vec::new();
        let mut saved_pre_direct: Option<HashSet<String>> = None;
        let mut handler_arm_effects: HashSet<String> = HashSet::new();
        for (idx, &item) in statements.iter().enumerate() {
            let last = idx + 1 == statements.len();
            if let StmtKind::WithExpr { desugared, .. } =
                self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                let right = self.expr(env, desugared, expected);
                if result != Ty::Never {
                    result = right;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                break;
            }
            if let StmtKind::With(handler) = &self.ast(env.ctx.file).stmt(item).value.kind {
                if !handler.is_ctl {
                    let handler = handler.as_ref().clone();
                    if saved_pre_direct.is_none() {
                        saved_pre_direct = Some(std::mem::take(&mut env.flow.effects.effects_seen));
                    }
                    let body_so_far = std::mem::take(&mut env.flow.effects.effects_seen);
                    let _ = self.statement(env, item, last);
                    handler_arm_effects.extend(std::mem::take(&mut env.flow.effects.effects_seen));
                    env.flow.effects.effects_seen = body_so_far;
                    direct_handlers.push(handler);
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                let pre_refinements = env.flow.refinements.clone();
                let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let rest = statements.get(idx + 1..).unwrap_or_default();
                let body_res = self.check_ctl_block_tail(
                    env,
                    rest,
                    ctl_answer.as_ref().or(expected),
                    check_tail,
                    tail_checked_inside,
                    &mut ctl_arm_results,
                );
                if result != Ty::Never {
                    result = body_res;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let body_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let body_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let body_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let handled = self.handled_effect_labels(env, std::slice::from_ref(handler));
                let residual = self.subtract_handled_effects(body_effects, &handled);
                env.flow.effects.effects_seen = saved_effects;
                env.flow
                    .effects
                    .effects_seen
                    .extend(residual.iter().cloned());
                env.flow.effects.effect_vars_seen = saved_effect_vars;
                env.flow.effects.effect_vars_seen.extend(body_effect_vars);
                env.flow.effects.open_effects_seen = saved_open || body_open;
                env.flow.effects.direct_open_effects_seen = saved_direct || body_direct;
                let mut arm_env = Box::new(env.clone());
                arm_env.flow.refinements = pre_refinements;
                if let Some(arm_res) = self.check_handler_arm(
                    &mut arm_env,
                    handler,
                    ctl_answer.as_ref(),
                    &residual,
                    (body_open, body_direct),
                ) {
                    ctl_arm_results.push(arm_res);
                }
                env.merge_effects_from(&arm_env);
                break;
            }
            let right = if last
                && let StmtKind::Expr(expr) = self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                self.expr(env, expr, ctl_answer.as_ref().or(expected))
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            } else if last
                && right != Ty::Never
                && let Some(exp) = ctl_answer.as_ref().or(expected)
            {
                let tail_span = self.ast(env.ctx.file).stmt(item).span;
                self.require(env, tail_span, &right, exp);
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if let Some(saved) = saved_pre_direct {
            let handled = self.handled_effect_labels(env, &direct_handlers);
            let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
            env.flow.effects.effects_seen = saved;
            env.flow.effects.effects_seen.extend(handler_arm_effects);
            env.flow
                .effects
                .effects_seen
                .extend(self.subtract_handled_effects(body_effects, &handled));
        }
        if result == Ty::Unit
            && env.flow.refinements.dbm.unsat
            && let Some(&last_stmt) = statements.last()
            && matches!(
                self.ast(env.ctx.file).stmt(last_stmt).value.kind,
                StmtKind::Expr(e) if matches!(
                    self.ast(env.ctx.file).expr(e).value,
                    Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. }
                )
            )
        {
            result = Ty::Never;
        }
        env.frame.active_defers.truncate(saved_defers);
        for arm_res in ctl_arm_results {
            result = self.join(env, span, result, arm_res);
        }
        for &helper in helpers {
            if let StmtKind::Function(fun) = &self.ast(env.ctx.file).stmt(helper).value.kind {
                self.function(env, fun);
            }
        }
        if self.exposes_type(&result, |id| {
            let def = self.hir.definition(id);
            def.name.span.file == env.ctx.file
                && def.stmt.is_some_and(|stmt| helpers.contains(&stmt))
                && self.hir.type_where_owner(id).is_none()
        }) {
            self.error(Code::E0315, span, "block result exposes a local type");
            Ty::Unknown
        } else {
            result
        }
    }

    #[inline(never)]
    pub(super) fn check_with(
        &mut self,
        env: &mut Env,
        handlers: &[syntax::Handler],
        statements: &[syntax::StmtId],
        helpers: &[syntax::StmtId],
        ctx: &mut ExprCheckCtx<'_>,
    ) -> Ty {
        let ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
        } = *ctx;
        let has_ctl = handlers.iter().any(|h| h.is_ctl);
        let answer_ty = if has_ctl {
            Some(expected.cloned().unwrap_or_else(|| self.fresh()))
        } else {
            None
        };
        for &helper in helpers {
            if !matches!(
                &self.ast(env.ctx.file).stmt(helper).value.kind,
                StmtKind::Function(_)
            ) {
                self.statement(env, helper, false);
            }
        }
        let mut arm_results = Vec::new();
        for handler in handlers {
            if !handler.is_ctl {
                self.check_handler_arm(env, handler, None, &[], (false, false));
            }
        }
        let pre_body_refinements = env.flow.refinements.clone();
        let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
        let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
        let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
        let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
        let saved_defers = env.frame.active_defers.len();
        let saved_recur = if has_ctl {
            env.frame.recur_frame.take()
        } else {
            None
        };
        let mut result = Ty::Unit;
        for (index, &item) in statements.iter().enumerate() {
            let last = index + 1 == statements.len();
            let right = if last
                && let StmtKind::Expr(expr) = self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                self.expr(env, expr, answer_ty.as_ref().or(expected))
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if result == Ty::Unit
            && env.flow.refinements.dbm.unsat
            && let Some(&last_stmt) = statements.last()
            && matches!(
                self.ast(env.ctx.file).stmt(last_stmt).value.kind,
                StmtKind::Expr(e) if matches!(
                    self.ast(env.ctx.file).expr(e).value,
                    Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. }
                )
            )
        {
            result = Ty::Never;
        }
        env.frame.active_defers.truncate(saved_defers);
        if has_ctl {
            env.frame.recur_frame = saved_recur;
        }
        let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
        let body_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
        let body_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
        let body_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
        let handled = self.handled_effect_labels(env, handlers);
        let residual = self.subtract_handled_effects(body_effects, &handled);
        env.flow.effects.effects_seen = saved_effects;
        env.flow
            .effects
            .effects_seen
            .extend(residual.iter().cloned());
        env.flow.effects.effect_vars_seen = saved_effect_vars;
        env.flow.effects.effect_vars_seen.extend(body_effect_vars);
        env.flow.effects.open_effects_seen = saved_open || body_open;
        env.flow.effects.direct_open_effects_seen = saved_direct || body_direct;
        if has_ctl {
            let mut arm_env = Box::new(env.clone());
            arm_env.flow.refinements = pre_body_refinements;
            for handler in handlers {
                if handler.is_ctl
                    && let Some(arm_res) = self.check_handler_arm(
                        &mut arm_env,
                        handler,
                        answer_ty.as_ref(),
                        &residual,
                        (body_open, body_direct),
                    )
                {
                    arm_results.push(arm_res);
                }
            }
            env.merge_effects_from(&arm_env);
        }
        for arm_res in arm_results {
            result = self.join(env, span, result, arm_res);
        }
        for &helper in helpers {
            if let StmtKind::Function(fun) = &self.ast(env.ctx.file).stmt(helper).value.kind {
                self.function(env, fun);
            }
        }
        if self.exposes_type(&result, |id| {
            let def = self.hir.definition(id);
            def.name.span.file == env.ctx.file
                && def.stmt.is_some_and(|stmt| helpers.contains(&stmt))
                && self.hir.type_where_owner(id).is_none()
        }) {
            self.error(Code::E0315, span, "with block result exposes a local type");
            Ty::Unknown
        } else {
            result
        }
    }
}
