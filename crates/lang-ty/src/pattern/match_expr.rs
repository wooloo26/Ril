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
        if is_meta {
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
                        let mut local = env.clone();
                        let mut bindings = Default::default();
                        match self.value_pattern(&mut local, arm.pattern, &val, &mut bindings) {
                            Ok(true) => {}
                            Ok(false) => continue,
                            Err(crate::eval::Signal::Dependent(_)) => {
                                dependent = true;
                                break;
                            }
                            Err(failure) => {
                                let diag = failure
                                    .diagnostic(self.ast(env.ctx.file).pattern(arm.pattern).span);
                                self.diagnostics.push(diag);
                                return Ty::Unknown;
                            }
                        }
                        if let Some(guard) = &arm.guard {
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
                                    let diag = failure.diagnostic(guard.span);
                                    self.diagnostics.push(diag);
                                    return Ty::Unknown;
                                }
                            }
                        }
                        self.staging.meta_match_decisions.insert(span, index);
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
                        if !bound_types.is_empty() {
                            self.staging.meta_match_bindings.insert(span, bound_types);
                        }
                        self.pattern(&mut local, arm.pattern, input);
                        self.refine_type_arm(&mut local, arm.pattern, input, &HashSet::new());
                        if let Some(guard) = &arm.guard {
                            let mut guard_env = local.clone();
                            guard_env.ctx.phase = crate::check::Phase::MetaValue;
                            if env.ctx.phase == crate::check::Phase::Runtime {
                                let arm_span = self
                                    .ast(env.ctx.file)
                                    .pattern(arm.pattern)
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
                        let found = self.expr(&mut local, arm.body, expected);
                        env.merge_effects_from(&local);
                        return found;
                    }
                    // No arm matched (unless a dependent pattern/guard broke out above).
                    if !dependent && !arms.iter().any(|a| a.guard.is_some()) {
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
                    let diag = failure.diagnostic(self.ast(env.ctx.file).expr(value).span);
                    self.diagnostics.push(diag);
                }
            }
        } else if env.ctx.phase == crate::check::Phase::Runtime {
            let has_type_pat = arms
                .iter()
                .any(|arm| self.pattern_contains_type(env, arm.pattern));
            if matches!(normalized_input, Ty::TypeValue(_)) || has_type_pat {
                self.error(
                    Code::E0816,
                    span,
                    "matching a type value in runtime code requires 'meta match'",
                );
            }
        }

        let mut prior = Vec::new();
        let mut covered = HashSet::new();
        let mut result = Ty::Never;
        let staged = is_meta && self.stage_match(env, span, value, arms);
        let mut remaining_env = env.clone();
        let mut merged_dbm: Option<crate::narrowing::CowDbm> = None;
        let mut merged_unpacked: HashSet<crate::solver::Place> = HashSet::new();
        for (index, arm) in arms.iter().enumerate() {
            let mut local = remaining_env.clone();
            if staged {
                local
                    .frame
                    .staging_gates
                    .push(crate::staging::StaticGate::Match {
                        span,
                        expected: index,
                    });
            }
            self.pattern(&mut local, arm.pattern, input);
            self.mark_pattern_live_mode(&local, arm.pattern, match_mode);
            self.seed_pattern_proofs(&mut local, arm.pattern, value);
            self.record_structural_subterms(&mut local, arm.pattern, value);
            if is_meta || env.ctx.phase != crate::check::Phase::Runtime {
                self.refine_type_arm(&mut local, arm.pattern, input, &covered);
            }
            let (_, pattern_tags) = self.pattern_tags(env, arm.pattern, input);
            let shape = self.pattern_shape(env, arm.pattern, input);
            if !self.useful(env, &prior, shape.clone(), input) && !env.flags.shadow {
                self.staging
                    .unreachable_match_arms
                    .push(self.ast(env.ctx.file).pattern(arm.pattern).span);
            }
            if let Some(guard) = &arm.guard {
                if is_meta {
                    let mut guard_env = local.clone();
                    guard_env.ctx.phase = crate::check::Phase::MetaValue;
                    if env.ctx.phase == crate::check::Phase::Runtime {
                        let arm_span = self
                            .ast(env.ctx.file)
                            .pattern(arm.pattern)
                            .span
                            .join(guard.span);
                        guard_env.flags.static_boundary = Some(arm_span);
                    }
                    let _ = self.check_condition_chain(&local, &mut guard_env, guard, false);
                    local.flow.refinements = guard_env.flow.refinements;
                } else {
                    let base = local.clone();
                    let _ = self.check_condition_chain(&base, &mut local, guard, false);
                }
            } else {
                covered.extend(pattern_tags);
                prior.push(shape);
                self.negate_pattern_proofs(&mut remaining_env, arm.pattern, value);
            }
            if !matches!(
                self.ast(env.ctx.file).pattern(arm.pattern).value,
                Pattern::Or(_)
            ) {
                self.apply_pop_branch_proof(&mut local, arm.pattern, value, true);
            }
            self.record_drained_containers(
                &local.flow.refinements.dbm,
                self.ast(env.ctx.file).expr(arm.body).span,
            );
            if check_tail {
                local.flags.checking_fn_tail = true;
            }
            let mut found = self.expr(&mut local, arm.body, expected);
            if is_meta || env.ctx.phase != crate::check::Phase::Runtime {
                if let Some(exp) = expected {
                    found = self.reabstract_refined_ty(env, &local, &found, exp);
                } else if result != Ty::Never {
                    found = self.reabstract_refined_ty(env, &local, &found, &result);
                }
            }
            env.merge_effects_from(&local);
            if found != Ty::Never {
                merged_unpacked.extend(local.flow.refinements.tables.unpacked.iter().cloned());
                merged_dbm = Some(match merged_dbm {
                    None => local.flow.refinements.dbm,
                    Some(cur) => crate::narrowing::CowDbm::join(&cur, &local.flow.refinements.dbm),
                });
            }
            result = self.join(env, span, result, found);
        }
        let value_span = self.ast(env.ctx.file).expr(value).span;
        if let Some((_, pre)) = env.flow.refinements.pop_pre_lens.remove(&value_span)
            && let Some(dbm) = merged_dbm.as_mut()
        {
            dbm.project_out(|a| *a == pre);
        }
        if let Some(dbm) = merged_dbm {
            env.flow.refinements.dbm = dbm;
            env.flow.refinements.unpacked = merged_unpacked;
        }
        let is_ext_extensible = matches!(
            input,
            Ty::Adt(adt) if adt.kind == AdtKind::Sum
                && self.match_domain(env, input).is_none()
        );
        let dbm_exhaustive =
            !is_meta && remaining_env.flow.refinements.dbm.unsat && !is_ext_extensible;
        if !dbm_exhaustive
            && self.useful(env, &prior, crate::coverage::Shape::Any, input)
            && !matches!(input, Ty::Unknown | Ty::Never | Ty::Infer(_))
        {
            self.error(
                Code::E0303,
                span,
                "match does not cover every possible value",
            );
        }
        result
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
