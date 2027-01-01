use std::collections::HashSet;

use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Condition, Expr, ExprId};

use crate::{
    Ty, Value,
    check::{Checker, Env, Phase},
    expr::ExprCheckCtx,
};

impl Checker<'_> {
    pub(crate) fn condition(&mut self, env: &mut Env, condition: &Condition) {
        for item in &condition.items {
            match item {
                syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let ty = self.expr(env, *value, None);
                    self.pattern(env, *pattern, &ty);
                    self.mark_pattern_live_mode(env, *pattern, *mode);
                }
                syntax::ConditionItem::Expr(value) => {
                    let ty = self.expr(env, *value, Some(&Ty::Bool));
                    if !self.fits(env, &ty, &Ty::Bool) {
                        self.error(
                            Code::E0301,
                            self.ast(env.ctx.file).expr(*value).span,
                            "condition must be bool",
                        );
                    }
                }
            }
        }
    }

    /// Checks a `Condition` chain left-to-right in `yes_env` (interleaving type checking and
    /// positive narrowing) and returns a sound `no_env` (with no chain-local bindings) representing
    /// the joined failure state across all short-circuit failure exits.
    pub(crate) fn check_condition_chain(
        &mut self,
        base_env: &Env,
        yes_env: &mut Env,
        condition: &Condition,
        require_pure_negation: bool,
    ) -> Env {
        if let [single] = condition.items.as_slice() {
            match single {
                syntax::ConditionItem::Expr(expr) => {
                    yes_env.clear_effects_seen();
                    let ty = self.expr(yes_env, *expr, Some(&Ty::Bool));
                    if !self.fits(yes_env, &ty, &Ty::Bool) {
                        self.error(
                            Code::E0301,
                            self.ast(yes_env.ctx.file).expr(*expr).span,
                            "condition must be bool",
                        );
                    }
                    let negate = if require_pure_negation {
                        let mut mv = HashSet::new();
                        let mut rc = HashSet::new();
                        let mut ho = false;
                        self.collect_loop_mutations(yes_env, *expr, &mut mv, &mut rc, &mut ho);
                        !yes_env.has_effects_seen() && mv.is_empty() && rc.is_empty() && !ho
                    } else {
                        true
                    };
                    let mut no_env = base_env.clone();
                    no_env.flow.refinements = yes_env.flow.refinements.clone();
                    no_env.merge_effects_from(yes_env);
                    self.relate(yes_env, *expr, true);
                    if negate {
                        self.relate(&mut no_env, *expr, false);
                    }
                    return no_env;
                }
                syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let ty = self.expr(yes_env, *value, None);
                    let mut no_env = base_env.clone();
                    no_env.flow.refinements = yes_env.flow.refinements.clone();
                    no_env.merge_effects_from(yes_env);
                    self.pattern(yes_env, *pattern, &ty);
                    self.mark_pattern_live_mode(yes_env, *pattern, *mode);
                    let gadt_eqs = self.gadt_arm_equations(yes_env, *pattern, &ty);
                    self.apply_gadt_equations(yes_env, &gadt_eqs);
                    if yes_env.ctx.phase != Phase::Runtime {
                        self.refine_type_arm(yes_env, *pattern, &ty, &HashSet::new());
                    }
                    self.assumption_item(yes_env, single, true);
                    self.assumption_item(&mut no_env, single, false);
                    return no_env;
                }
            }
        }

        let mut chain_defs = HashSet::new();
        let mut failure_refs: Option<crate::narrowing::Refinements> = None;
        for item in &condition.items {
            match item {
                syntax::ConditionItem::Expr(expr) => {
                    yes_env.clear_effects_seen();
                    let ty = self.expr(yes_env, *expr, Some(&Ty::Bool));
                    if !self.fits(yes_env, &ty, &Ty::Bool) {
                        self.error(
                            Code::E0301,
                            self.ast(yes_env.ctx.file).expr(*expr).span,
                            "condition must be bool",
                        );
                    }
                    let negate = if require_pure_negation {
                        let mut mv = HashSet::new();
                        let mut rc = HashSet::new();
                        let mut ho = false;
                        self.collect_loop_mutations(yes_env, *expr, &mut mv, &mut rc, &mut ho);
                        !yes_env.has_effects_seen() && mv.is_empty() && rc.is_empty() && !ho
                    } else {
                        true
                    };
                    let mut fail_env = yes_env.clone();
                    if negate {
                        self.relate(&mut fail_env, *expr, false);
                    }
                    self.project_out_chain_defs(&mut fail_env.flow.refinements, &chain_defs);
                    failure_refs = Some(match failure_refs {
                        None => fail_env.flow.refinements,
                        Some(cur) => self.merge_refinement_states(&cur, &fail_env.flow.refinements),
                    });
                    self.relate(yes_env, *expr, true);
                }
                syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let ty = self.expr(yes_env, *value, None);
                    let mut fail_env = yes_env.clone();
                    self.assumption_item(&mut fail_env, item, false);
                    self.project_out_chain_defs(&mut fail_env.flow.refinements, &chain_defs);
                    failure_refs = Some(match failure_refs {
                        None => fail_env.flow.refinements,
                        Some(cur) => self.merge_refinement_states(&cur, &fail_env.flow.refinements),
                    });
                    self.pattern(yes_env, *pattern, &ty);
                    self.mark_pattern_live_mode(yes_env, *pattern, *mode);
                    let gadt_eqs = self.gadt_arm_equations(yes_env, *pattern, &ty);
                    self.apply_gadt_equations(yes_env, &gadt_eqs);
                    if yes_env.ctx.phase != Phase::Runtime {
                        self.refine_type_arm(yes_env, *pattern, &ty, &HashSet::new());
                    }
                    self.collect_pattern_def_ids(yes_env.ctx.file, *pattern, &mut chain_defs);
                    self.assumption_item(yes_env, item, true);
                }
            }
        }
        let mut no_env = base_env.clone();
        no_env.merge_effects_from(yes_env);
        if let Some(refs) = failure_refs {
            no_env.flow.refinements = refs;
        }
        no_env
    }

    #[inline(never)]
    pub(super) fn check_meta(
        &mut self,
        env: &mut Env,
        inner: ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if env.ctx.phase != Phase::Runtime {
            self.error(
                Code::E0810,
                span,
                "'meta' expression is only allowed in runtime code; compile-time code is already evaluated statically",
            );
        }
        let mut local = Box::new(env.clone());
        local.ctx.phase = Phase::MetaValue;
        local.fn_ctx_mut().expected_return = None;
        local.fn_ctx_mut().inferred_return = None;
        local.fn_ctx_mut().return_scope = None;
        local.frame.recur_frame = None;
        local.frame.clear_loop_invalidations();
        local.clear_effects_seen();
        if env.ctx.phase == Phase::Runtime {
            local.flags.static_boundary = Some(span);
        }
        let stripped_expected = expected.map(Self::strip_live_modes);
        let ty = self.expr(&mut local, inner, stripped_expected.as_ref());
        let norm = self.normalize(&ty);
        if !env.flags.shadow && local.has_effects_seen() {
            self.error(
                Code::E0810,
                span,
                "compile-time meta expression cannot perform runtime effects",
            );
        }
        let valid_output = if norm.contains_type_value() {
            self.error(
                Code::E0816,
                span,
                "type values cannot escape a compile-time meta expression into runtime code",
            );
            false
        } else if !self.meta_exportable(&local, &norm, &mut HashSet::new(), false) {
            self.error(
                Code::E0816,
                span,
                "meta expression result cannot cross into runtime code",
            );
            false
        } else {
            true
        };
        if !env.flags.shadow && env.ctx.phase == Phase::Runtime && valid_output {
            self.stage_static_expr(&local, inner, span);
        }
        norm
    }

    #[inline(never)]
    pub(super) fn check_if(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
        ctx: &mut ExprCheckCtx<'_>,
    ) -> Ty {
        if is_meta || env.ctx.phase != Phase::Runtime {
            return self.check_meta_if(env, is_meta, condition, yes, no, ctx);
        }
        let ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
        } = *ctx;
        let mut yes_env = Box::new(env.clone());
        let mut no_env = Box::new(self.check_condition_chain(env, &mut yes_env, condition, false));
        if !env.flags.shadow
            && env.ctx.phase == Phase::Runtime
            && !env.flow.refinements.dbm.unsat
            && (no_env.flow.refinements.dbm.unsat || yes_env.flow.refinements.dbm.unsat)
            && let Some(cond_expr) = condition.as_single_expr()
            && !matches!(
                self.ast(env.ctx.file).expr(cond_expr).value,
                Expr::Literal(_)
            )
            && !yes_env.has_effects_seen()
        {
            let mut mv = HashSet::new();
            let mut rc = HashSet::new();
            let mut ho = false;
            self.collect_loop_mutations(env, cond_expr, &mut mv, &mut rc, &mut ho);
            if mv.is_empty() && rc.is_empty() && !ho {
                let cond_span = self.ast(env.ctx.file).expr(cond_expr).span;
                self.proofs
                    .proved_conditions
                    .insert(cond_span, no_env.flow.refinements.dbm.unsat);
            }
        }
        self.record_drained_containers(
            &yes_env.flow.refinements.dbm,
            self.ast(env.ctx.file).expr(yes).span,
        );
        if let Some(no_id) = no {
            self.record_drained_containers(
                &no_env.flow.refinements.dbm,
                self.ast(env.ctx.file).expr(no_id).span,
            );
        } else {
            self.record_drained_containers(&no_env.flow.refinements.dbm, span);
        }
        let implicit_else_unsat = no.is_none() && no_env.flow.refinements.dbm.unsat;
        if check_tail && (no.is_some() || implicit_else_unsat) {
            yes_env.flags.checking_fn_tail = true;
            no_env.flags.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let has_yes_gadt = yes_env.generics.values != env.generics.values;
        let yes_expected_owned = if has_yes_gadt {
            expected.map(|e| crate::subst::substitute(e, &yes_env.generics.values))
        } else {
            None
        };
        let mut yes = self.value_expr(&mut yes_env, yes, yes_expected_owned.as_ref().or(expected));
        if has_yes_gadt && let Some(exp) = expected {
            yes = self.reabstract_refined_ty(env, &yes_env, &yes, exp);
        }
        let no = if let Some(no) = no {
            self.value_expr(&mut no_env, no, expected)
        } else if implicit_else_unsat {
            Ty::Never
        } else {
            Ty::Unit
        };
        env.flow.refinements = self.merge_refinements(&yes_env, &no_env, &yes, &no);
        env.merge_effects_from(&yes_env);
        env.merge_effects_from(&no_env);
        self.join(env, span, yes, no)
    }

    #[inline(never)]
    pub(super) fn check_meta_if(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
        ctx: &mut ExprCheckCtx<'_>,
    ) -> Ty {
        let ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
        } = *ctx;
        let mut cond_env = Box::new(env.clone());
        cond_env.ctx.phase = if env.ctx.phase == Phase::Runtime {
            Phase::MetaValue
        } else {
            env.ctx.phase
        };
        let cond_span = condition.span;
        if env.ctx.phase == Phase::Runtime {
            cond_env.flags.static_boundary = Some(cond_span);
        }
        let mut yes_env = Box::new(env.clone());
        let mut no_env = Box::new(env.clone());
        if let Some(test) = condition.as_single_expr() {
            self.condition(&mut cond_env, condition);
            yes_env.flow.refinements = cond_env.flow.refinements.clone();
            no_env.flow.refinements = yes_env.flow.refinements.clone();
            let mut concrete = Box::new((*cond_env).clone());
            concrete.flags.require_concrete_types = true;
            match self.evaluate_static(&concrete, test) {
                Ok(Value::Bool(taken)) => {
                    self.staging.record_meta_if(span, taken);
                    return if taken {
                        self.assumption(&mut yes_env, condition, true);
                        let ty = self.value_expr(&mut yes_env, yes, expected);
                        env.merge_effects_from(&yes_env);
                        env.flow.refinements = yes_env.flow.refinements;
                        ty
                    } else {
                        self.assumption(&mut no_env, condition, false);
                        let ty = no
                            .map(|no| self.value_expr(&mut no_env, no, expected))
                            .unwrap_or(Ty::Unit);
                        env.merge_effects_from(&no_env);
                        env.flow.refinements = no_env.flow.refinements;
                        ty
                    };
                }
                Ok(_) => {}
                Err(crate::eval::Signal::Dependent(_)) => {
                    if let Some(cond_span) = self.stage_condition(&cond_env, test, true) {
                        use crate::staging::StaticGate::Condition;
                        yes_env.frame.staging_gates.push(Condition {
                            span: cond_span,
                            expected: true,
                        });
                        no_env.frame.staging_gates.push(Condition {
                            span: cond_span,
                            expected: false,
                        });
                    }
                    self.narrow_meta_in_domain(&mut yes_env, test, true);
                    self.narrow_meta_in_domain(&mut no_env, test, false);
                    self.relate_type_guards(&mut yes_env, test, true);
                    self.relate(&mut yes_env, test, true);
                    self.relate(&mut no_env, test, false);
                }
                Err(failure) => {
                    if is_meta {
                        let diag = failure.diagnostic(self.ast(env.ctx.file).expr(test).span);
                        self.diagnostics.push(diag);
                    } else {
                        self.narrow_meta_in_domain(&mut yes_env, test, true);
                        self.narrow_meta_in_domain(&mut no_env, test, false);
                        self.relate_type_guards(&mut yes_env, test, true);
                        self.relate(&mut yes_env, test, true);
                        self.relate(&mut no_env, test, false);
                    }
                }
            }
            self.assumption(&mut yes_env, condition, true);
            self.assumption(&mut no_env, condition, false);
        } else {
            let cond_no = self.check_condition_chain(env, &mut cond_env, condition, false);
            yes_env.flow.refinements = cond_env.flow.refinements.clone();
            yes_env.generics = cond_env.generics.clone();
            no_env.flow.refinements = cond_no.flow.refinements;
            let mut concrete = Box::new((*env).clone());
            concrete.ctx.phase = if env.ctx.phase == Phase::Runtime {
                Phase::MetaValue
            } else {
                env.ctx.phase
            };
            concrete.flags.require_concrete_types = true;
            let mut bindings = Default::default();
            match self.evaluate_condition_with_bindings(&mut concrete, condition, &mut bindings) {
                Ok(taken) => {
                    if taken {
                        for item in &condition.items {
                            if let syntax::ConditionItem::Let { value, .. } = item
                                && let Ok(val) = self.evaluate_static(&concrete, *value)
                                && !matches!(val, Value::Type(_))
                            {
                                let val_span = self.ast(env.ctx.file).expr(*value).span;
                                self.staging.static_values.insert(val_span, val);
                            }
                        }
                        yes_env.generics_mut().values = concrete.generics.values.clone();
                    }
                    self.staging.record_meta_if(span, taken);
                    return if taken {
                        let ty = self.value_expr(&mut yes_env, yes, expected);
                        env.merge_effects_from(&yes_env);
                        env.flow.refinements = yes_env.flow.refinements;
                        ty
                    } else {
                        let ty = no
                            .map(|no| self.value_expr(&mut no_env, no, expected))
                            .unwrap_or(Ty::Unit);
                        env.merge_effects_from(&no_env);
                        env.flow.refinements = no_env.flow.refinements;
                        ty
                    };
                }
                Err(crate::eval::Signal::Dependent(_)) => {}
                Err(failure) => {
                    if is_meta {
                        let diag = failure.diagnostic(cond_span);
                        self.diagnostics.push(diag);
                    }
                }
            }
        }
        self.record_drained_containers(
            &yes_env.flow.refinements.dbm,
            self.ast(env.ctx.file).expr(yes).span,
        );
        if let Some(no_id) = no {
            self.record_drained_containers(
                &no_env.flow.refinements.dbm,
                self.ast(env.ctx.file).expr(no_id).span,
            );
        } else {
            self.record_drained_containers(&no_env.flow.refinements.dbm, span);
        }
        let implicit_else_unsat = no.is_none() && no_env.flow.refinements.dbm.unsat;
        if check_tail && (no.is_some() || implicit_else_unsat) {
            yes_env.flags.checking_fn_tail = true;
            no_env.flags.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let mut yes = self.value_expr(&mut yes_env, yes, expected);
        let mut no = if let Some(no) = no {
            self.value_expr(&mut no_env, no, expected)
        } else if implicit_else_unsat {
            Ty::Never
        } else {
            Ty::Unit
        };
        if let Some(exp) = expected {
            if is_meta && exp.has_computed_type() {
                self.require(&yes_env, span, &yes, exp);
                self.require(&no_env, span, &no, exp);
                if yes != Ty::Never {
                    yes = exp.clone();
                }
                if no != Ty::Never {
                    no = exp.clone();
                }
            } else {
                yes = self.reabstract_refined_ty(env, &yes_env, &yes, exp);
                no = self.reabstract_refined_ty(env, &no_env, &no, exp);
            }
        } else {
            yes = self.reabstract_refined_ty(env, &yes_env, &yes, &no);
            no = self.reabstract_refined_ty(env, &no_env, &no, &yes);
        }
        env.flow.refinements = self.merge_refinements(&yes_env, &no_env, &yes, &no);
        env.merge_effects_from(&yes_env);
        env.merge_effects_from(&no_env);
        self.join(env, span, yes, no)
    }

    pub(super) fn check_guard_match(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        arms: &[syntax::GuardArm],
        ctx: ExprCheckCtx<'_>,
    ) -> Ty {
        let ExprCheckCtx {
            expected,
            span,
            check_tail,
            ..
        } = ctx;
        let static_meta = is_meta || env.ctx.phase != Phase::Runtime;
        if static_meta {
            let mut remaining = env.clone();
            let mut dependent = false;
            for (idx, arm) in arms.iter().enumerate() {
                match arm {
                    syntax::GuardArm::Wildcard(body) => {
                        self.staging.record_meta_match(span, idx);
                        let mut arm_env = remaining;
                        arm_env.flags.checking_fn_tail = check_tail;
                        let ty = self.value_expr(&mut arm_env, *body, expected);
                        env.merge_effects_from(&arm_env);
                        env.flow.refinements = arm_env.flow.refinements;
                        return ty;
                    }
                    syntax::GuardArm::Cond { condition, body } => {
                        let mut cond_env = remaining.clone();
                        cond_env.ctx.phase = if env.ctx.phase == Phase::Runtime {
                            Phase::MetaValue
                        } else {
                            env.ctx.phase
                        };
                        if env.ctx.phase == Phase::Runtime {
                            cond_env.flags.static_boundary = Some(condition.span);
                        }
                        let cond_no =
                            self.check_condition_chain(&remaining, &mut cond_env, condition, false);
                        let mut concrete = remaining.clone();
                        concrete.ctx.phase = if env.ctx.phase == Phase::Runtime {
                            Phase::MetaValue
                        } else {
                            env.ctx.phase
                        };
                        concrete.flags.require_concrete_types = true;
                        let mut bindings = Default::default();
                        match self.evaluate_condition_with_bindings(
                            &mut concrete,
                            condition,
                            &mut bindings,
                        ) {
                            Ok(true) => {
                                self.staging.record_meta_match(span, idx);
                                let mut arm_env = remaining;
                                arm_env.generics_mut().values = concrete.generics.values.clone();
                                arm_env.flow.refinements = cond_env.flow.refinements;
                                arm_env.flags.checking_fn_tail = check_tail;
                                let ty = self.value_expr(&mut arm_env, *body, expected);
                                env.merge_effects_from(&arm_env);
                                env.flow.refinements = arm_env.flow.refinements;
                                return ty;
                            }
                            Ok(false) => {
                                remaining.flow.refinements = cond_no.flow.refinements;
                                continue;
                            }
                            Err(crate::eval::Signal::Dependent(_)) => {
                                dependent = true;
                                break;
                            }
                            Err(failure) => {
                                if is_meta {
                                    let diag = failure.diagnostic(condition.span);
                                    self.diagnostics.push(diag);
                                    return Ty::Unknown;
                                }
                                dependent = true;
                                break;
                            }
                        }
                    }
                }
            }
            if !dependent {
                if !env.flags.shadow {
                    self.error(
                        Code::E0303,
                        span,
                        "non-exhaustive meta guard match; add a '_ -> ...' arm or cover all reachable cases",
                    );
                }
                return Ty::Unit;
            }
        }
        let mut remaining = env.clone();
        let mut exhausted = false;
        let mut result_ty: Option<Ty> = None;
        let mut exit_refinements: Option<crate::narrowing::Refinements> = None;
        for arm in arms {
            match arm {
                syntax::GuardArm::Wildcard(body) => {
                    let mut arm_env = remaining.clone();
                    arm_env.flags.checking_fn_tail = check_tail;
                    self.record_drained_containers(
                        &arm_env.flow.refinements.dbm,
                        self.ast(env.ctx.file).expr(*body).span,
                    );
                    let mut ty = self.value_expr(&mut arm_env, *body, expected);
                    if static_meta {
                        if let Some(exp) = expected {
                            ty = self.reabstract_refined_ty(env, &arm_env, &ty, exp);
                        } else if let Some(prev) = &result_ty {
                            ty = self.reabstract_refined_ty(env, &arm_env, &ty, prev);
                        }
                    }
                    if !arm_env.flow.refinements.dbm.unsat && self.normalize(&ty) != Ty::Never {
                        exit_refinements = Some(match exit_refinements {
                            None => arm_env.flow.refinements.clone(),
                            Some(cur) => {
                                self.merge_refinement_states(&cur, &arm_env.flow.refinements)
                            }
                        });
                    }
                    result_ty = Some(match result_ty {
                        None => ty,
                        Some(prev) => {
                            self.join(env, self.ast(env.ctx.file).expr(*body).span, prev, ty)
                        }
                    });
                    env.merge_effects_from(&arm_env);
                    exhausted = true;
                    remaining.flow.refinements.dbm.unsat = true;
                }
                syntax::GuardArm::Cond { condition, body } => {
                    let mut arm_env = remaining.clone();
                    let next_remaining =
                        self.check_condition_chain(&remaining, &mut arm_env, condition, true);
                    if !is_meta
                        && !env.flags.shadow
                        && env.ctx.phase == Phase::Runtime
                        && !remaining.flow.refinements.dbm.unsat
                        && (next_remaining.flow.refinements.dbm.unsat
                            || arm_env.flow.refinements.dbm.unsat)
                        && let Some(cond_expr) = condition.as_single_expr()
                        && !matches!(
                            self.ast(env.ctx.file).expr(cond_expr).value,
                            Expr::Literal(_)
                        )
                        && !arm_env.has_effects_seen()
                    {
                        let mut mv = HashSet::new();
                        let mut rc = HashSet::new();
                        let mut ho = false;
                        self.collect_loop_mutations(env, cond_expr, &mut mv, &mut rc, &mut ho);
                        if mv.is_empty() && rc.is_empty() && !ho {
                            let cond_span = self.ast(env.ctx.file).expr(cond_expr).span;
                            self.proofs
                                .proved_conditions
                                .insert(cond_span, next_remaining.flow.refinements.dbm.unsat);
                        }
                    }
                    if static_meta {
                        for item in &condition.items {
                            if let syntax::ConditionItem::Expr(expr_id) = item {
                                self.relate_type_guards(&mut arm_env, *expr_id, true);
                            }
                        }
                    }
                    self.record_drained_containers(
                        &arm_env.flow.refinements.dbm,
                        self.ast(env.ctx.file).expr(*body).span,
                    );
                    arm_env.flags.checking_fn_tail = check_tail;
                    let mut ty = self.value_expr(&mut arm_env, *body, expected);
                    if static_meta {
                        if let Some(exp) = expected {
                            ty = self.reabstract_refined_ty(env, &arm_env, &ty, exp);
                        } else if let Some(prev) = &result_ty {
                            ty = self.reabstract_refined_ty(env, &arm_env, &ty, prev);
                        }
                    }
                    if !arm_env.flow.refinements.dbm.unsat && self.normalize(&ty) != Ty::Never {
                        exit_refinements = Some(match exit_refinements {
                            None => arm_env.flow.refinements.clone(),
                            Some(cur) => {
                                self.merge_refinement_states(&cur, &arm_env.flow.refinements)
                            }
                        });
                    }
                    result_ty = Some(match result_ty {
                        None => ty,
                        Some(prev) => {
                            self.join(env, self.ast(env.ctx.file).expr(*body).span, prev, ty)
                        }
                    });
                    env.merge_effects_from(&next_remaining);
                    env.merge_effects_from(&arm_env);
                    remaining = next_remaining;
                }
            }
        }
        if !exhausted && !remaining.flow.refinements.dbm.unsat && !env.flags.shadow {
            self.error(
                Code::E0303,
                span,
                "non-exhaustive guard match; add a '_ -> ...' arm or cover all reachable cases",
            );
        }
        if let Some(refs) = exit_refinements {
            env.flow.refinements = refs;
        } else if exhausted || remaining.flow.refinements.dbm.unsat {
            env.flow.refinements.dbm.unsat = true;
        }
        result_ty.unwrap_or(Ty::Unit)
    }
}
