use std::collections::HashSet;

use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{ExprId, MatchArm, Pattern, PatternId, StmtKind, TypeDefinition};

use crate::{
    AdtKind, Ty, Value,
    check::{Checker, Env},
};

impl Checker<'_> {
    pub(crate) fn check_match(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        match_mode: lang_syntax::syntax::Mode,
        arms: &[MatchArm],
        (value, input): (ExprId, &Ty),
        ctx: crate::expr::ExprCheckCtx<'_>,
    ) -> Ty {
        let crate::expr::ExprCheckCtx {
            expected,
            span,
            check_tail,
            ..
        } = ctx;
        let normalized_input = self.normalize(input);
        let static_meta = is_meta || env.ctx.phase != crate::check::Phase::Runtime;
        if static_meta && arms.iter().all(|a| matches!(a, MatchArm::Case { .. })) {
            let mut concrete = env.clone();
            concrete.ctx.phase = if env.ctx.phase == crate::check::Phase::Runtime {
                crate::check::Phase::MetaValue
            } else {
                env.ctx.phase
            };
            concrete.flags.require_concrete_types = true;
            match self.evaluate_static(&concrete, value) {
                Ok(val) => {
                    if !matches!(val, Value::Type(_)) {
                        let val_span = self.ast(env.ctx.file).expr(value).span;
                        self.staging.static_values.insert(val_span, val.clone());
                    }
                    let mut dependent = false;
                    for (index, arm) in arms.iter().enumerate() {
                        let Some((arm_pattern, arm_guard, arm_body)) = arm.as_case() else {
                            continue;
                        };
                        let mut local = env.clone();
                        let mut bindings = Default::default();
                        match self.value_pattern(&mut local, arm_pattern, &val, &mut bindings) {
                            Ok(true) => {}
                            Ok(false) => continue,
                            Err(crate::eval::Signal::Dependent(_)) => {
                                dependent = true;
                                break;
                            }
                            Err(failure) => {
                                if is_meta {
                                    let diag = failure.diagnostic(
                                        self.ast(env.ctx.file).pattern(arm_pattern).span,
                                    );
                                    self.diagnostics.push(diag);
                                    return Ty::Unknown;
                                }
                                dependent = true;
                                break;
                            }
                        }
                        if let Some(guard) = arm_guard {
                            let mut guard_eval = local.clone();
                            guard_eval.ctx.phase = if env.ctx.phase == crate::check::Phase::Runtime
                            {
                                crate::check::Phase::MetaValue
                            } else {
                                env.ctx.phase
                            };
                            match self.evaluate_condition_with_bindings(
                                &mut guard_eval,
                                guard,
                                &mut bindings,
                            ) {
                                Ok(true) => {
                                    local.generics_mut().values =
                                        guard_eval.generics.values.clone();
                                }
                                Ok(false) => continue,
                                Err(crate::eval::Signal::Dependent(_)) => {
                                    dependent = true;
                                    break;
                                }
                                Err(failure) => {
                                    if is_meta {
                                        let diag = failure.diagnostic(guard.span);
                                        self.diagnostics.push(diag);
                                        return Ty::Unknown;
                                    }
                                    dependent = true;
                                    break;
                                }
                            }
                        }
                        self.staging.record_meta_match(span, index);
                        let bound_types: std::collections::BTreeMap<_, _> = local
                            .generics
                            .values
                            .iter()
                            .filter_map(|(&id, gv)| match gv {
                                crate::GenericValue::Type(t)
                                    if !env.generics.values.contains_key(&id) =>
                                {
                                    Some((id, self.finalize(t)))
                                }
                                _ => None,
                            })
                            .collect();
                        if !bound_types.is_empty()
                            && !self.staging.meta_match_conflicts.contains(&span)
                        {
                            self.staging.meta_match_bindings.insert(span, bound_types);
                        }
                        self.pattern(&mut local, arm_pattern, input);
                        self.refine_type_arm(&mut local, arm_pattern, input, &HashSet::new());
                        if let Some(guard) = arm_guard {
                            let mut guard_env = local.clone();
                            guard_env.ctx.phase = if env.ctx.phase == crate::check::Phase::Runtime {
                                crate::check::Phase::MetaValue
                            } else {
                                env.ctx.phase
                            };
                            if env.ctx.phase == crate::check::Phase::Runtime {
                                let arm_span = self
                                    .ast(env.ctx.file)
                                    .pattern(arm_pattern)
                                    .span
                                    .join(guard.span);
                                guard_env.flags.static_boundary = Some(arm_span);
                            }
                            let _ =
                                self.check_condition_chain(&local, &mut guard_env, guard, false);
                            local.flow.refinements = guard_env.flow.refinements;
                        }
                        if check_tail {
                            local.flags.checking_fn_tail = true;
                        }
                        let found = self.expr(&mut local, arm_body, expected);
                        env.merge_effects_from(&local);
                        return found;
                    }
                    // No arm matched (unless a dependent pattern/guard broke out above).
                    if !dependent
                        && !arms
                            .iter()
                            .any(|a| a.as_case().is_some_and(|(_, g, _)| g.is_some()))
                    {
                        self.error(
                            Code::E0303,
                            span,
                            "meta match does not cover the compile-time value",
                        );
                        return Ty::Unknown;
                    }
                }
                Err(crate::eval::Signal::Dependent(_)) => {}
                Err(failure) => {
                    if is_meta {
                        let diag = failure.diagnostic(self.ast(env.ctx.file).expr(value).span);
                        self.diagnostics.push(diag);
                    }
                }
            }
        } else if !is_meta && env.ctx.phase == crate::check::Phase::Runtime {
            let has_type_pat = arms
                .iter()
                .any(|arm| arm.any_case(&mut |pat, _, _| self.pattern_contains_type(env, pat)));
            if matches!(normalized_input, Ty::TypeValue(_)) || has_type_pat {
                self.error(
                    Code::E0816,
                    span,
                    "matching a type value in runtime code requires 'meta match'",
                );
            }
        }

        let staged = is_meta
            && arms.iter().all(|a| matches!(a, MatchArm::Case { .. }))
            && self.stage_match(env, span, value, arms);
        let entry = (!is_meta
            && env.ctx.phase == crate::check::Phase::Runtime
            && env.frame.staging_owner.is_some()
            && !env.flags.shadow
            && !env.flags.require_concrete_types
            && !env.flags.checking_mapped_dependent
            && arms.iter().any(|arm| !matches!(arm, MatchArm::Case { .. })))
        .then(|| env.clone());
        let mut state = MatchCheckState::new(env);
        let arm_ctx = MatchArmCheckCtx {
            is_meta,
            match_mode,
            value,
            input,
            expected,
            span,
            check_tail,
            staged,
        };
        self.check_match_arms_list(env, &arm_ctx, arms, &mut state);
        if state.saw_dependent_meta_arms
            && let Some(entry) = entry
        {
            self.stage_type_check(
                &entry,
                span,
                crate::staging::StaticObligation::MatchCoverage(Box::new(
                    crate::staging::MatchCoverage {
                        value,
                        input: normalized_input,
                        expected: expected.cloned(),
                        mode: match_mode,
                        arms: arms.to_vec(),
                        function: entry.fn_ctx.clone(),
                    },
                )),
            );
        }
        self.require_match_coverage(env, &state, is_meta, input, span);
        let value_span = self.ast(env.ctx.file).expr(value).span;
        if let Some((_, pre)) = env.flow.refinements.pop_pre_lens.remove(&value_span)
            && let Some(dbm) = state.merged_dbm.as_mut()
        {
            dbm.project_out(|a| *a == pre);
        }
        if let Some(dbm) = state.merged_dbm {
            env.flow.refinements.dbm = dbm;
            env.flow.refinements.unpacked = state.merged_unpacked;
        }
        state.result
    }

    fn require_match_coverage(
        &mut self,
        env: &Env,
        state: &MatchCheckState,
        is_meta: bool,
        input: &Ty,
        span: Span,
    ) {
        let is_ext_extensible = matches!(
            input,
            Ty::Adt(adt) if adt.kind == AdtKind::Sum
                && self.match_domain(env, input).is_none()
        );
        let dbm_exhaustive =
            !is_meta && state.remaining_env.flow.refinements.dbm.unsat && !is_ext_extensible;
        if !dbm_exhaustive
            && !state.saw_dependent_meta_arms
            && !state.saw_meta_arm_error
            && self.useful(env, &state.prior, crate::coverage::Shape::Any, input)
            && !matches!(input, Ty::Unknown | Ty::Never | Ty::Infer(_))
        {
            self.error(
                Code::E0303,
                span,
                "match does not cover every possible value",
            );
        }
    }

    /// Replay the entire ordered match, including ordinary siblings and
    /// guards. An isolated iteration cannot establish exhaustiveness.
    pub(crate) fn check_specialized_match(
        &mut self,
        env: &mut Env,
        plan: &crate::staging::MatchCoverage,
        input: &Ty,
        expected: Option<&Ty>,
        span: Span,
    ) -> Vec<crate::SpecializedMatchArm> {
        let mut state = MatchCheckState::new(env);
        state.instances = Some(Vec::new());
        let arm_ctx = MatchArmCheckCtx {
            is_meta: false,
            match_mode: plan.mode,
            value: plan.value,
            input,
            expected,
            span,
            check_tail: false,
            staged: false,
        };
        self.check_match_arms_list(env, &arm_ctx, &plan.arms, &mut state);
        if state.saw_dependent_meta_arms {
            self.error(
                Code::E0814,
                span,
                "match branches require concrete static inputs",
            );
        } else {
            self.require_match_coverage(env, &state, false, input, span);
        }
        state.instances.unwrap_or_default()
    }

    pub(crate) fn check_match_arms_for_staging(
        &mut self,
        env: &mut Env,
        arms: &[MatchArm],
        match_mode: lang_syntax::syntax::Mode,
        value: ExprId,
        input: &Ty,
        match_span: Span,
    ) {
        let mut state = MatchCheckState::new(env);
        let arm_ctx = MatchArmCheckCtx {
            is_meta: false,
            match_mode,
            value,
            input,
            expected: None,
            span: match_span,
            check_tail: false,
            staged: false,
        };
        self.check_match_arms_list(env, &arm_ctx, arms, &mut state);
    }

    fn check_match_arms_list(
        &mut self,
        env: &mut Env,
        arm_ctx: &MatchArmCheckCtx<'_>,
        arms: &[MatchArm],
        state: &mut MatchCheckState,
    ) {
        let MatchArmCheckCtx {
            is_meta,
            match_mode,
            value,
            input,
            expected,
            span,
            check_tail,
            staged,
        } = *arm_ctx;
        for (index, arm) in arms.iter().enumerate() {
            match arm {
                MatchArm::Case {
                    pattern,
                    guard,
                    body,
                } => {
                    let mut local = state.remaining_env.clone();
                    if staged {
                        local
                            .frame
                            .staging_gates
                            .push(crate::staging::StaticGate::Match {
                                span,
                                expected: index,
                            });
                    }
                    self.pattern(&mut local, *pattern, input);
                    self.mark_pattern_live_mode(&local, *pattern, match_mode);
                    self.seed_pattern_proofs(&mut local, *pattern, value);
                    self.record_structural_subterms(&mut local, *pattern, value);
                    let gadt_eqs = self.gadt_arm_equations(&local, *pattern, input);
                    let has_gadt_narrowing = self.apply_gadt_equations(&mut local, &gadt_eqs);
                    if is_meta || env.ctx.phase != crate::check::Phase::Runtime {
                        self.refine_type_arm(&mut local, *pattern, input, &state.covered);
                    }
                    let (_, pattern_tags) = self.pattern_tags(env, *pattern, input);
                    let shape = self.pattern_shape(env, *pattern, input);
                    let mut reported_unreachable = false;
                    if !self.useful(env, &state.prior, shape.clone(), input)
                        && !env.flags.shadow
                        && !state.saw_dependent_meta_arms
                    {
                        self.staging
                            .unreachable_match_arms
                            .push(self.ast(env.ctx.file).pattern(*pattern).span);
                        reported_unreachable = true;
                    }
                    if let Some(guard) = guard {
                        if is_meta {
                            let mut guard_env = local.clone();
                            guard_env.ctx.phase = crate::check::Phase::MetaValue;
                            if env.ctx.phase == crate::check::Phase::Runtime {
                                let arm_span = self
                                    .ast(env.ctx.file)
                                    .pattern(*pattern)
                                    .span
                                    .join(guard.span);
                                guard_env.flags.static_boundary = Some(arm_span);
                            }
                            let _ =
                                self.check_condition_chain(&local, &mut guard_env, guard, false);
                            local.flow.refinements = guard_env.flow.refinements;
                        } else {
                            let base = local.clone();
                            let _ = self.check_condition_chain(&base, &mut local, guard, false);
                        }
                    } else {
                        state.covered.extend(pattern_tags);
                        state.prior.push(shape);
                        self.negate_pattern_proofs(&mut state.remaining_env, *pattern, value);
                    }
                    if !reported_unreachable
                        && !is_meta
                        && !env.flags.shadow
                        && !state.entry_unsat
                        && !state.saw_dependent_meta_arms
                        && local.flow.refinements.dbm.unsat
                    {
                        self.staging
                            .unreachable_match_arms
                            .push(self.ast(env.ctx.file).pattern(*pattern).span);
                    }
                    if !matches!(
                        self.ast(env.ctx.file).pattern(*pattern).value,
                        Pattern::Or(_)
                    ) {
                        self.apply_pop_branch_proof(&mut local, *pattern, value, true);
                    }
                    self.record_drained_containers(
                        &local.flow.refinements.dbm,
                        self.ast(env.ctx.file).expr(*body).span,
                    );
                    if check_tail {
                        local.flags.checking_fn_tail = true;
                    }
                    let arm_expected_owned = if has_gadt_narrowing {
                        expected.map(|e| crate::subst::substitute(e, &local.generics.values))
                    } else {
                        None
                    };
                    let arm_expected = arm_expected_owned.as_ref().or(expected);
                    let mut found = self.expr(&mut local, *body, arm_expected);
                    if let Some(instances) = state.instances.as_mut() {
                        let ast = self.ast(env.ctx.file);
                        let extent = ast.pattern(*pattern).span.join(ast.expr(*body).span);
                        let included = |span: Span| {
                            span.file == extent.file
                                && extent.start <= span.start
                                && span.end <= extent.end
                        };
                        instances.push(crate::SpecializedMatchArm {
                            arm: arm.clone(),
                            types: self
                                .types
                                .local_entries()
                                .filter(|(span, _)| included(**span))
                                .map(|(&span, ty)| (span, ty.clone()))
                                .collect(),
                            bindings: self
                                .bindings
                                .local_entries()
                                .filter(|(id, _)| included(self.hir.definition(**id).name.span))
                                .map(|(&id, ty)| (id, ty.clone()))
                                .collect(),
                            dynamic_tags: self
                                .staging
                                .concrete_dynamic_tags
                                .iter()
                                .filter(|(span, _)| included(**span))
                                .map(|(&span, name)| (span, name.clone()))
                                .collect(),
                            // A different iteration may select the opposite
                            // branch at this very same template span.
                            meta_if_decisions: self
                                .staging
                                .meta_if_decisions
                                .extract_if(|span, _| included(*span))
                                .collect(),
                            meta_match_decisions: self
                                .staging
                                .meta_match_decisions
                                .extract_if(|span, _| included(*span))
                                .collect(),
                        });
                    }
                    if has_gadt_narrowing {
                        state.saw_gadt_narrowing = true;
                        if let Some(exp) = expected {
                            found = self.reabstract_refined_ty(env, &local, &found, exp);
                        }
                    } else if is_meta || env.ctx.phase != crate::check::Phase::Runtime {
                        if let Some(exp) = expected {
                            found = self.reabstract_refined_ty(env, &local, &found, exp);
                        } else if state.result != Ty::Never {
                            found = self.reabstract_refined_ty(env, &local, &found, &state.result);
                        }
                    }
                    env.merge_effects_from(&local);
                    if found != Ty::Never {
                        state
                            .merged_unpacked
                            .extend(local.flow.refinements.tables.unpacked.iter().cloned());
                        state.merged_dbm = Some(match state.merged_dbm.take() {
                            None => local.flow.refinements.dbm,
                            Some(cur) => {
                                crate::narrowing::CowDbm::join(&cur, &local.flow.refinements.dbm)
                            }
                        });
                    }
                    if expected.is_none() && found != Ty::Never {
                        let arm_eqs: std::collections::HashMap<
                            lang_hir::DefinitionId,
                            crate::GenericValue,
                        > = gadt_eqs
                            .iter()
                            .map(|(&pid, ty)| (pid, crate::GenericValue::Type(ty.clone())))
                            .collect();
                        state.arm_gadt_results.push((found.clone(), arm_eqs));
                    }
                    if expected.is_none()
                        && state.saw_gadt_narrowing
                        && state.result != Ty::Never
                        && found != Ty::Never
                        && !self.fits(env, &found, &state.result)
                        && !self.fits(env, &state.result, &found)
                    {
                        // Attempt inverse GADT reabstraction to a single `Ty::Param` from the
                        // union of per-arm GADT equations only when direct join fails.
                        let mut candidates: Vec<lang_hir::DefinitionId> = Vec::new();
                        for (_, eqs) in &state.arm_gadt_results {
                            for &pid in eqs.keys() {
                                if !candidates.contains(&pid) {
                                    candidates.push(pid);
                                }
                            }
                        }
                        let mut matched_param: Option<Ty> = None;
                        for pid in candidates {
                            let cand = Ty::Param(pid);
                            let ok = state.arm_gadt_results.iter().all(|(arm_ty, eqs)| {
                                let inst = crate::subst::substitute(&cand, eqs);
                                self.equiv(env, arm_ty, &inst)
                            });
                            if ok {
                                if matched_param.is_some() {
                                    matched_param = None;
                                    break;
                                }
                                matched_param = Some(cand);
                            }
                        }
                        if let Some(reabs) = matched_param {
                            state.result = reabs;
                        } else {
                            state.result = self.join(env, span, state.result.clone(), found);
                        }
                    } else {
                        state.result = self.join(env, span, state.result.clone(), found);
                    }
                }
                MatchArm::MetaPer {
                    is_meta: arm_is_meta,
                    pattern,
                    source,
                    arms: inner_arms,
                    span: mr_span,
                } => {
                    if !*arm_is_meta
                        && env.ctx.phase == crate::check::Phase::Runtime
                        && !env.flags.shadow
                    {
                        let insert_span = Span::new(mr_span.file, mr_span.start, mr_span.start);
                        let fix = lang_source::fix::Fix {
                            id: format!("E0810:meta_per_arm:{}:{}", mr_span.file.0, mr_span.start),
                            title: "Insert `meta ` prefix".to_owned(),
                            safety: lang_source::fix::FixSafety::Safe,
                            kind: lang_source::fix::FixKind::SyntaxForm,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![lang_source::fix::TextEdit::new(insert_span, "meta ")],
                            delta: None,
                        };
                        self.diagnostics.push(
                            lang_source::diag::Diagnostic::error(
                                Code::E0810,
                                *mr_span,
                                "compile-time 'per' arm in runtime 'match' requires 'meta per'",
                            )
                            .with_fix(fix),
                        );
                    }
                    if !env.flags.shadow {
                        self.staging.static_match_recurs.insert(
                            *mr_span,
                            crate::staging::StaticMatchRecur {
                                caller: crate::env::StagingEnv::from_env(env),
                                iterable: *source,
                                pattern: *pattern,
                                arms: inner_arms.clone(),
                                value,
                                match_mode,
                                match_span: span,
                            },
                        );
                    }
                    let elem_ty = self.infer_iterable_element_ty(env, *source);
                    let defs = self.pattern_binding_defs(env.ctx.file, *pattern);
                    for &def_id in &defs {
                        self.staging.meta_parameters.insert(def_id);
                    }
                    match self.eval_static_iterable_raw(env, *source, *mr_span) {
                        Ok(items) => {
                            if !env.flags.shadow {
                                self.staging.concrete_mapped.insert(*mr_span, items.clone());
                            }
                            let mut linear_pat_types: std::collections::HashMap<Span, Ty> =
                                std::collections::HashMap::new();
                            let mut linear_bindings: std::collections::HashMap<
                                lang_hir::DefinitionId,
                                Ty,
                            > = std::collections::HashMap::new();
                            let multi_or_empty = items.len() != 1;
                            for item in items {
                                let saved_remaining_generics = state.remaining_env.generics.clone();
                                let mut iter_env = env.clone();
                                self.pattern(&mut iter_env, *pattern, &elem_ty);
                                self.map_static_bindings(&mut iter_env, *pattern, &item);
                                state.remaining_env.generics = iter_env.generics.clone();
                                self.check_match_arms_list(
                                    &mut iter_env,
                                    arm_ctx,
                                    inner_arms,
                                    state,
                                );
                                env.merge_effects_from(&iter_env);
                                state.remaining_env.generics = saved_remaining_generics;
                                for arm_in in inner_arms {
                                    arm_in.for_each_case(&mut |pat, _, _| {
                                        for pat_def in self.pattern_binding_defs(env.ctx.file, pat)
                                        {
                                            if let Some(bty) = self.bindings.get(&pat_def).cloned()
                                                && self.is_must_consume_ty(env, &bty)
                                            {
                                                linear_bindings.entry(pat_def).or_insert(bty);
                                            }
                                            let def_span = self.hir.definition(pat_def).name.span;
                                            if let Some(pty) = self.types.get(&def_span).cloned()
                                                && self.is_must_consume_ty(env, &pty)
                                            {
                                                linear_pat_types.entry(def_span).or_insert(pty);
                                            }
                                        }
                                    });
                                }
                            }
                            if multi_or_empty {
                                let ast_for_clear = self.ast(env.ctx.file);
                                for arm_in in inner_arms {
                                    arm_in.for_each_case(&mut |pat, _, _| {
                                        let pat_span = ast_for_clear.pattern(pat).span;
                                        self.staging.concrete_dynamic_tags.remove(&pat_span);
                                    });
                                }
                            }
                            for (def_id, ty) in linear_bindings {
                                self.bindings.insert(def_id, ty);
                            }
                            for (sp, ty) in linear_pat_types {
                                self.types.insert(sp, ty);
                            }
                        }
                        Err(crate::eval::Signal::Dependent(_)) => {
                            state.saw_dependent_meta_arms = true;
                            let saved_remaining = state.remaining_env.clone();
                            let mut dep_env = env.clone();
                            dep_env.flags.checking_mapped_dependent = true;
                            self.pattern(&mut dep_env, *pattern, &elem_ty);
                            state.remaining_env.flags.checking_mapped_dependent = true;
                            self.check_match_arms_list(&mut dep_env, arm_ctx, inner_arms, state);
                            env.merge_effects_from(&dep_env);
                            state.remaining_env = saved_remaining;
                        }
                        Err(failure) => {
                            state.saw_meta_arm_error = true;
                            self.diagnostics.push(failure.diagnostic(*mr_span));
                        }
                    }
                }
                MatchArm::MetaIf {
                    is_meta: arm_is_meta,
                    condition,
                    yes,
                    no,
                    span: mi_span,
                } => {
                    if !*arm_is_meta
                        && env.ctx.phase == crate::check::Phase::Runtime
                        && !env.flags.shadow
                    {
                        let insert_span = Span::new(mi_span.file, mi_span.start, mi_span.start);
                        let fix = lang_source::fix::Fix {
                            id: format!("E0810:meta_if_arm:{}:{}", mi_span.file.0, mi_span.start),
                            title: "Insert `meta ` prefix".to_owned(),
                            safety: lang_source::fix::FixSafety::Safe,
                            kind: lang_source::fix::FixKind::SyntaxForm,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![lang_source::fix::TextEdit::new(insert_span, "meta ")],
                            delta: None,
                        };
                        self.diagnostics.push(
                            lang_source::diag::Diagnostic::error(
                                Code::E0810,
                                *mi_span,
                                "compile-time 'if' arm in runtime 'match' requires 'meta if'",
                            )
                            .with_fix(fix),
                        );
                    }
                    let mut cond_env = env.clone();
                    cond_env.ctx.phase = if env.ctx.phase == crate::check::Phase::Runtime {
                        crate::check::Phase::MetaValue
                    } else {
                        env.ctx.phase
                    };
                    if env.ctx.phase == crate::check::Phase::Runtime {
                        cond_env.flags.static_boundary = Some(condition.span);
                    }
                    let eval_outcome = if let Some(test) = condition.as_single_expr() {
                        self.condition(&mut cond_env, condition);
                        let mut concrete = cond_env.clone();
                        concrete.flags.require_concrete_types = true;
                        match self.evaluate_static(&concrete, test) {
                            Ok(Value::Bool(b)) => Ok(b),
                            Ok(_) => {
                                state.saw_meta_arm_error = true;
                                continue;
                            }
                            Err(sig) => Err(sig),
                        }
                    } else {
                        let _ = self.check_condition_chain(env, &mut cond_env, condition, false);
                        let mut concrete = env.clone();
                        concrete.ctx.phase = cond_env.ctx.phase;
                        concrete.flags.require_concrete_types = true;
                        let mut bindings = Default::default();
                        self.evaluate_condition_with_bindings(
                            &mut concrete,
                            condition,
                            &mut bindings,
                        )
                        .inspect(|&taken| {
                            if taken {
                                cond_env.generics_mut().values = concrete.generics.values.clone();
                            }
                        })
                    };
                    match eval_outcome {
                        Ok(taken) => {
                            self.staging.record_meta_if(*mi_span, taken);
                            if taken {
                                let saved_gen = state.remaining_env.generics.clone();
                                let mut yes_env = env.clone();
                                yes_env.generics = cond_env.generics.clone();
                                state.remaining_env.generics = cond_env.generics;
                                self.check_match_arms_list(&mut yes_env, arm_ctx, yes, state);
                                env.merge_effects_from(&yes_env);
                                state.remaining_env.generics = saved_gen;
                            } else {
                                self.check_match_arms_list(env, arm_ctx, no, state);
                            }
                        }
                        Err(crate::eval::Signal::Dependent(_)) => {
                            if let Some(test) = condition.as_single_expr() {
                                let _ = self.stage_condition(&cond_env, test, true);
                            }
                            state.saw_dependent_meta_arms = true;
                            let saved_remaining = state.remaining_env.clone();
                            let mut yes_env = env.clone();
                            yes_env.flags.checking_mapped_dependent = true;
                            yes_env.generics = cond_env.generics;
                            state.remaining_env.flags.checking_mapped_dependent = true;
                            self.check_match_arms_list(&mut yes_env, arm_ctx, yes, state);
                            env.merge_effects_from(&yes_env);
                            state.remaining_env = saved_remaining.clone();
                            let mut no_env = env.clone();
                            no_env.flags.checking_mapped_dependent = true;
                            state.remaining_env.flags.checking_mapped_dependent = true;
                            self.check_match_arms_list(&mut no_env, arm_ctx, no, state);
                            env.merge_effects_from(&no_env);
                            state.remaining_env = saved_remaining;
                        }
                        Err(failure) => {
                            state.saw_meta_arm_error = true;
                            self.diagnostics.push(failure.diagnostic(condition.span));
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn apply_gadt_equations(
        &self,
        local: &mut Env,
        eqs: &std::collections::BTreeMap<lang_hir::DefinitionId, Ty>,
    ) -> bool {
        if eqs.is_empty() {
            return false;
        }
        for (&pid, ty) in eqs {
            local
                .generics_mut()
                .values
                .insert(pid, crate::GenericValue::Type(ty.clone()));
            local.generics_mut().pattern_narrowed.insert(pid);
        }
        true
    }

    pub(crate) fn gadt_arm_equations(
        &mut self,
        env: &Env,
        pat: PatternId,
        scrutinee: &Ty,
    ) -> std::collections::BTreeMap<lang_hir::DefinitionId, Ty> {
        let mut out = std::collections::BTreeMap::new();
        self.collect_gadt_equations(env, pat, scrutinee, &mut out);
        out
    }

    fn collect_gadt_equations(
        &mut self,
        env: &Env,
        pat: PatternId,
        scrutinee: &Ty,
        out: &mut std::collections::BTreeMap<lang_hir::DefinitionId, Ty>,
    ) {
        let mut subst_map = env.generics.values.clone();
        for (&k, v) in out.iter() {
            subst_map.insert(k, crate::GenericValue::Type(v.clone()));
        }
        let scrut = self.normalize(&crate::subst::substitute(scrutinee, &subst_map));
        let base_scrut = scrut.base_ty().clone();
        let ast_pat = self.ast(env.ctx.file).pattern(pat);
        let pat_span = ast_pat.span;
        let pat_val = ast_pat.value.clone();
        match pat_val {
            Pattern::Constructor(path, payload) => {
                let Ty::Adt(adt) = base_scrut else {
                    return;
                };
                if adt.kind != AdtKind::Sum || !self.adts.gadt_sums.contains(&adt.definition) {
                    return;
                }
                let variant_name = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.clone())
                    .or_else(|| path.segments.last().map(|s| s.name.value.clone()));
                let Some(variant_name) = variant_name else {
                    return;
                };
                self.collect_gadt_variant_equations(
                    env,
                    &adt,
                    &variant_name,
                    payload.as_deref(),
                    out,
                );
            }
            Pattern::DynamicConstructor { payload, .. } => {
                let Ty::Adt(adt) = base_scrut else {
                    return;
                };
                if adt.kind != AdtKind::Sum || !self.adts.gadt_sums.contains(&adt.definition) {
                    return;
                }
                let Some(tag_name) = self.staging.concrete_dynamic_tags.get(&pat_span).cloned()
                else {
                    return;
                };
                let pats = payload.map(|p| vec![p]);
                self.collect_gadt_variant_equations(env, &adt, &tag_name, pats.as_deref(), out);
            }
            Pattern::Tuple(items) => {
                if let Ty::Tuple(elems) = base_scrut {
                    let ast = self.ast(env.ctx.file);
                    let (before, rest, after_raw) = ast.slice_parts(&items);
                    let after: Vec<PatternId> = after_raw
                        .iter()
                        .copied()
                        .filter(|&id| !matches!(ast.pattern(id).value, Pattern::Rest(_)))
                        .collect();
                    if rest.is_some() {
                        let tail_start = elems.len().saturating_sub(after.len());
                        for (&p, m) in before.iter().zip(elems.iter()) {
                            self.collect_gadt_equations(env, p, &m.ty, out);
                        }
                        for (&p, m) in after.iter().zip(elems.get(tail_start..).unwrap_or(&[])) {
                            self.collect_gadt_equations(env, p, &m.ty, out);
                        }
                    } else {
                        for (&p, m) in items.iter().zip(elems.iter()) {
                            self.collect_gadt_equations(env, p, &m.ty, out);
                        }
                    }
                }
            }
            Pattern::Record { fields, .. } => {
                if let Ty::Record(rec_fields, _) = base_scrut {
                    for field in fields {
                        if let Some(sub_pat) = field.pattern
                            && let Some(member) = rec_fields.get(&field.name.value)
                        {
                            self.collect_gadt_equations(env, sub_pat, &member.ty, out);
                        }
                    }
                }
            }
            Pattern::Wrap(_, items) => {
                if let Ty::Adt(adt) = base_scrut
                    && adt.kind == AdtKind::Nominal
                    && let Some(rep) = self.representation(env, &adt)
                {
                    let slots: Vec<Ty> = match self.normalize(&rep).erased_base() {
                        Ty::Tuple(elems) => elems.into_iter().map(|m| m.ty).collect(),
                        inner => vec![inner],
                    };
                    for (&p, slot_ty) in items.iter().zip(slots.iter()) {
                        self.collect_gadt_equations(env, p, slot_ty, out);
                    }
                }
            }
            Pattern::Typed { pattern, .. } => {
                self.collect_gadt_equations(env, pattern, &scrut, out);
            }
            Pattern::Or(items) => {
                let mut iter = items.iter();
                let Some(&first) = iter.next() else {
                    return;
                };
                let mut common = self.gadt_arm_equations(env, first, &scrut);
                if common.is_empty() {
                    return;
                }
                for &alt in iter {
                    let alt_eqs = self.gadt_arm_equations(env, alt, &scrut);
                    common.retain(|k, v| alt_eqs.get(k) == Some(v));
                    if common.is_empty() {
                        return;
                    }
                }
                for (k, v) in common {
                    out.entry(k).or_insert(v);
                }
            }
            _ => {}
        }
    }

    fn collect_gadt_variant_equations(
        &mut self,
        env: &Env,
        adt: &crate::Adt,
        variant_name: &str,
        payload_pats: Option<&[PatternId]>,
        out: &mut std::collections::BTreeMap<lang_hir::DefinitionId, Ty>,
    ) {
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return;
        };
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return;
        };
        let decl_param_ids: Vec<lang_hir::DefinitionId> = decl
            .type_params()
            .iter()
            .filter_map(|p| self.resolve(p.name.span))
            .collect();
        let result_ty_id = match &decl.definition {
            TypeDefinition::Sum(variants) => variants.iter().find_map(|v| match v {
                lang_syntax::syntax::Variant::Constructor { name, result, .. }
                    if name.value == variant_name =>
                {
                    *result
                }
                _ => None,
            }),
            _ => None,
        };
        let v_indices = self.gadt_variant_indices_for(
            adt.definition,
            variant_name,
            result_ty_id,
            &decl_param_ids,
        );
        let Some(unified) = crate::program::unify_gadt_variant(
            &decl_param_ids,
            &v_indices,
            &adt.arguments,
            Some(&env.generics.domains),
        ) else {
            return;
        };
        for (pid, ty) in unified.outer_eqs {
            if decl_param_ids.contains(&pid) {
                continue;
            }
            let already_narrowed = env.generics.values.get(&pid).is_some_and(
                |v| !matches!(v, crate::GenericValue::Type(Ty::Param(q)) if *q == pid),
            );
            if !already_narrowed {
                out.entry(pid).or_insert(ty);
            }
        }
        if let Some(pats) = payload_pats
            && !pats.is_empty()
        {
            let mut narrowed_subst = env.generics.values.clone();
            for (&k, v) in out.iter() {
                narrowed_subst.insert(k, crate::GenericValue::Type(v.clone()));
            }
            let narrowed_adt_ty = crate::subst::substitute(
                &Ty::Adt(std::sync::Arc::new(adt.clone())),
                &narrowed_subst,
            );
            if let Ty::Adt(narrowed_adt) = narrowed_adt_ty
                && let Some(payload_tys) = self.sum_variants(&narrowed_adt).remove(variant_name)
            {
                for (&p, pty) in pats.iter().zip(payload_tys.iter()) {
                    self.collect_gadt_equations(env, p, pty, out);
                }
            }
        }
    }

    pub(super) fn pattern_contains_type(&self, env: &Env, pattern: PatternId) -> bool {
        match &self.ast(env.ctx.file).pattern(pattern).value {
            Pattern::Type(_) | Pattern::TypeBinding(_) => true,
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => self.pattern_contains_type(env, *p),
            Pattern::Or(items) | Pattern::Tuple(items) | Pattern::Wrap(_, items) => items
                .iter()
                .any(|&item| self.pattern_contains_type(env, item)),
            _ => false,
        }
    }

    pub(crate) fn match_domain(&mut self, _env: &Env, input: &Ty) -> Option<HashSet<String>> {
        Some(match input {
            Ty::Bool => ["true", "false"].into_iter().map(str::to_owned).collect(),
            Ty::Unit => HashSet::from(["()".into()]),
            Ty::Adt(adt) if adt.kind == AdtKind::Sum => {
                self.sum_variants(adt).into_keys().collect()
            }
            _ => return None,
        })
    }

    pub(crate) fn bare_subset_type(
        &mut self,
        env: &Env,
        path: &lang_syntax::syntax::Path,
    ) -> Option<Ty> {
        let id = self.resolve(path.span)?;
        let def = self.hir.definition(id);
        match def.kind {
            lang_hir::DefinitionKind::Sum(_) => Some(self.named_type(&mut env.clone(), path)),
            lang_hir::DefinitionKind::Type => {
                let is_alias_or_fn = def.stmt.is_some_and(|stmt| {
                    matches!(
                        &self.ast(def.name.span.file).stmt(stmt).value.kind,
                        StmtKind::Type(decl)
                            if decl.kind == lang_syntax::syntax::TypeKind::Alias
                                || matches!(decl.definition, TypeDefinition::Function(..))
                    )
                });
                if !is_alias_or_fn {
                    return None;
                }
                let ty = self.named_type(&mut env.clone(), path);
                matches!(
                    &ty,
                    Ty::Adt(adt) if adt.kind == AdtKind::Sum
                )
                .then_some(ty)
            }
            _ => None,
        }
    }

    pub(super) fn check_subset_pattern(
        &mut self,
        env: &mut Env,
        span: Span,
        subset: &Ty,
        normalized: &Ty,
        binding: Option<PatternId>,
    ) {
        let input_sealed = matches!(
            normalized,
            Ty::Adt(adt) if adt.kind == AdtKind::Sum && !adt.is_payload_accessible_in(self.hir, env.ctx.scope)
        );
        let subset_sealed = matches!(
            subset,
            Ty::Adt(adt) if adt.kind == AdtKind::Sum && !adt.is_payload_accessible_in(self.hir, env.ctx.scope)
        );
        if input_sealed || subset_sealed {
            self.error(Code::E0308, span, "type representation is sealed");
            if let Some(binding) = binding {
                self.pattern(env, binding, subset);
            }
            return;
        }
        if !matches!(normalized, Ty::Unknown | Ty::Never)
            && !self.sum_subset(env, subset, normalized)
        {
            self.error(
                Code::E0301,
                span,
                "subset pattern requires a sum included in the input",
            );
        }
        if let Ty::Adt(adt) = subset {
            let tags = self.sum_variants(adt).into_keys().collect();
            self.subset_tags.insert(span, tags);
            self.subset_types.insert(span, subset.clone());
        }
        if let Some(binding) = binding {
            self.pattern(env, binding, subset);
        }
    }

    pub(super) fn pattern_tags(
        &mut self,
        env: &Env,
        pattern: PatternId,
        input: &Ty,
    ) -> (bool, HashSet<String>) {
        match &self.ast(env.ctx.file).pattern(pattern).value {
            Pattern::Binding(..) | Pattern::Wildcard | Pattern::Rest(_) => (true, HashSet::new()),
            Pattern::Unit => (input == &Ty::Unit, HashSet::from(["()".into()])),
            Pattern::Literal(literal) => (false, HashSet::from([literal.text.clone()])),
            Pattern::Constructor(path, parts)
                if parts
                    .iter()
                    .flatten()
                    .all(|&part| self.irrefutable(env, part)) =>
            {
                if parts.is_none()
                    && let Some(Ty::Adt(subset)) = self.bare_subset_type(env, path)
                {
                    if subset.kind == AdtKind::Sum
                        && !subset.is_payload_accessible_in(self.hir, env.ctx.scope)
                    {
                        return (false, HashSet::new());
                    }
                    return (false, self.sum_variants(&subset).into_keys().collect());
                }
                let tag = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.clone())
                    .or_else(|| path.segments.last().map(|s| s.name.value.clone()));
                (
                    false,
                    tag.map_or_else(HashSet::new, |name| HashSet::from([name])),
                )
            }
            Pattern::DynamicConstructor { payload, .. } => {
                let pat_span = self.ast(env.ctx.file).pattern(pattern).span;
                let covers_payload = payload.is_none_or(|p| self.irrefutable(env, p));
                if covers_payload
                    && let Some(tag) = self.staging.concrete_dynamic_tags.get(&pat_span)
                {
                    (false, HashSet::from([tag.clone()]))
                } else {
                    (false, HashSet::new())
                }
            }
            Pattern::Wrap(_, parts) if parts.iter().all(|&part| self.irrefutable(env, part)) => {
                (true, HashSet::new())
            }
            Pattern::Tuple(_) | Pattern::Record { .. } if self.irrefutable(env, pattern) => {
                (true, HashSet::new())
            }
            Pattern::Or(items) => {
                let mut all = false;
                let mut tags = HashSet::new();
                for &item in items {
                    let (covers, known) = self.pattern_tags(env, item, input);
                    all |= covers;
                    tags.extend(known);
                }
                (all, tags)
            }
            Pattern::Type(id) => {
                let mut local = env.clone();
                local.flags.allow_domain = true;
                if let Ty::TypeValue(Some(inner)) = input {
                    if matches!(**inner, Ty::Param(_)) && !self.is_pattern_only_type(env, *id) {
                        let ty = self.type_expr(&mut local, *id);
                        let keys = match self.normalize(&ty) {
                            Ty::Domain(members) => members
                                .into_iter()
                                .map(|m| m.display(self.hir).to_string())
                                .collect(),
                            other => HashSet::from([other.display(self.hir).to_string()]),
                        };
                        (false, keys)
                    } else {
                        (false, HashSet::new())
                    }
                } else {
                    (false, HashSet::new())
                }
            }
            _ => (false, HashSet::new()),
        }
    }

    pub(crate) fn irrefutable(&self, env: &Env, pattern: PatternId) -> bool {
        match &self.ast(env.ctx.file).pattern(pattern).value {
            Pattern::Wildcard | Pattern::Binding(..) | Pattern::Unit | Pattern::Rest(_) => true,
            Pattern::Tuple(items) | Pattern::Wrap(_, items) => {
                items.iter().all(|&item| self.irrefutable(env, item))
            }
            Pattern::Record { fields, .. } => fields
                .iter()
                .all(|field| field.pattern.is_none_or(|p| self.irrefutable(env, p))),
            Pattern::Or(items) => items.iter().any(|&item| self.irrefutable(env, item)),
            _ => false,
        }
    }
}

struct MatchArmCheckCtx<'a> {
    is_meta: bool,
    match_mode: lang_syntax::syntax::Mode,
    value: ExprId,
    input: &'a Ty,
    expected: Option<&'a Ty>,
    span: Span,
    check_tail: bool,
    staged: bool,
}

impl MatchCheckState {
    fn new(env: &Env) -> Self {
        let entry_unsat = env.flow.refinements.dbm.unsat;
        Self {
            instances: None,
            prior: Vec::new(),
            covered: HashSet::new(),
            result: Ty::Never,
            remaining_env: env.clone(),
            merged_dbm: None,
            merged_unpacked: HashSet::new(),
            saw_dependent_meta_arms: false,
            saw_meta_arm_error: false,
            saw_gadt_narrowing: false,
            arm_gadt_results: Vec::new(),
            entry_unsat,
        }
    }
}

struct MatchCheckState {
    instances: Option<Vec<crate::SpecializedMatchArm>>,
    prior: Vec<crate::coverage::Shape>,
    covered: HashSet<String>,
    result: Ty,
    remaining_env: Env,
    merged_dbm: Option<crate::narrowing::CowDbm>,
    merged_unpacked: HashSet<crate::solver::Place>,
    saw_dependent_meta_arms: bool,
    saw_meta_arm_error: bool,
    saw_gadt_narrowing: bool,
    arm_gadt_results: Vec<(
        Ty,
        std::collections::HashMap<lang_hir::DefinitionId, crate::GenericValue>,
    )>,
    entry_unsat: bool,
}
