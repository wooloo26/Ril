use std::collections::HashSet;

use lang_syntax::syntax::{Mode, Type, TypeId};

use crate::{
    AdtKind, GenericValue, Ty, Value,
    check::{Checker, Env},
    literal,
};

impl Checker<'_> {
    pub(super) fn match_member_mode(
        &mut self,
        env: &mut Env,
        storage: &lang_syntax::syntax::Storage,
        actual: crate::MemberMode,
    ) -> bool {
        if storage.bind_slot || storage.bind_mode {
            let slot_val = Value::Tag(
                if actual.variable { "Var" } else { "Let" }.into(),
                Vec::new(),
            );
            let access_val = Value::Tag(
                match actual.mode {
                    Mode::Ref => "Ref",
                    Mode::Mut => "Mut",
                    Mode::Shared => "SharedMut",
                    _ => "Immutable",
                }
                .into(),
                Vec::new(),
            );
            if storage.bind_slot
                && let Some(path) = &storage.slot_path
                && let Some(id) = self.resolve(path.span)
            {
                env.generics_mut()
                    .values
                    .insert(id, GenericValue::Data(slot_val));
            }
            if storage.bind_mode
                && let Some(path) = &storage.mode_path
                && let Some(id) = self.resolve(path.span)
            {
                env.generics_mut()
                    .values
                    .insert(id, GenericValue::Data(access_val));
            }
            return true;
        }
        let expected = self.member_mode(env, storage);
        expected == actual
    }

    pub(crate) fn match_type_pattern(
        &mut self,
        env: &mut Env,
        pattern: TypeId,
        target: &Ty,
    ) -> bool {
        self.match_type_pattern_inner(env, pattern, target, false)
            .unwrap_or(true)
    }

    pub(super) fn match_type_pattern_eval(
        &mut self,
        env: &mut Env,
        pattern: TypeId,
        target: &Ty,
    ) -> crate::eval::Eval<bool> {
        self.match_type_pattern_inner(env, pattern, target, true)
    }

    pub(super) fn match_type_pattern_inner(
        &mut self,
        env: &mut Env,
        pattern: TypeId,
        target: &Ty,
        strict_eval: bool,
    ) -> crate::eval::Eval<bool> {
        use lang_hir::DefinitionKind;
        use lang_syntax::syntax::{FieldTail, GenericArg};
        let target = self.normalize(target);
        let pattern_span = self.ast(env.ctx.file).ty(pattern).span;
        match (&self.ast(env.ctx.file).ty(pattern).value, &target) {
            (Type::PatternWildcard, _) => Ok(true),
            (Type::PatternBinding(name), _) => {
                if let Some(id) = self.resolve(name.span) {
                    env.generics_mut()
                        .values
                        .insert(id, GenericValue::Type(target.clone()));
                }
                Ok(true)
            }
            (_, Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown) => {
                if strict_eval {
                    Err(crate::eval::Signal::Dependent(pattern_span))
                } else {
                    Ok(true)
                }
            }
            (Type::Option(item), target) => match target.as_option(self.hir).cloned() {
                Some(inner) => self.match_type_pattern_inner(env, *item, &inner, strict_eval),
                None => Ok(false),
            },
            (Type::Result(ok, err), target) => {
                match target
                    .as_result(self.hir)
                    .map(|(a, b)| (a.clone(), b.clone()))
                {
                    Some((a, b)) => Ok(self.match_type_pattern_inner(env, *ok, &a, strict_eval)?
                        && self.match_type_pattern_inner(env, *err, &b, strict_eval)?),
                    None => Ok(false),
                }
            }
            (Type::Array(storage, item), Ty::Array(target)) => {
                if self.is_bare_wildcard_slot(env, storage, *item) {
                    Ok(true)
                } else {
                    Ok(self.match_member_mode(env, storage, target.mode)
                        && self.match_type_pattern_inner(env, *item, &target.ty, strict_eval)?)
                }
            }
            (Type::TypeSet(members), _) => {
                let members = members.clone();
                for member in members {
                    let mut attempt = env.clone();
                    if self.match_type_pattern_inner(&mut attempt, member, &target, strict_eval)? {
                        *env = attempt;
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (pat_kind, Ty::Refined(base, _))
                if !matches!(
                    pat_kind,
                    Type::Refined(..) | Type::SizedArray { .. } | Type::Range { .. }
                ) =>
            {
                // Named refined aliases such as `<U8>` or `<U62>` must match the full
                // refined target rather than stripping `target` down to its unrefined base `int`.
                if let Type::Named(path) = pat_kind
                    && path
                        .segments
                        .last()
                        .is_none_or(|seg| seg.arguments.is_empty())
                {
                    let prev = env.flags.allow_domain;
                    env.flags.allow_domain = true;
                    let pat_ty = self.type_expr(env, pattern);
                    env.flags.allow_domain = prev;
                    let pat_ty = self.normalize(&pat_ty);
                    if matches!(pat_ty, Ty::Refined(..)) {
                        return Ok(pat_ty == target);
                    }
                }
                self.match_type_pattern_inner(env, pattern, base, strict_eval)
            }
            (Type::Map(key, storage, val), Ty::Map(tk, tv)) => {
                if self.is_bare_wildcard_slot(env, storage, *val) {
                    self.match_type_pattern_inner(env, *key, tk, strict_eval)
                } else {
                    Ok(self.match_type_pattern_inner(env, *key, tk, strict_eval)?
                        && self.match_member_mode(env, storage, tv.mode)
                        && self.match_type_pattern_inner(env, *val, &tv.ty, strict_eval)?)
                }
            }
            (Type::TupleAny, Ty::Tuple(_)) => Ok(true),
            (
                Type::TypeFn {
                    any_params,
                    params,
                    result,
                },
                Ty::TypeFn {
                    params: target_params,
                    result: target_result,
                },
            ) => {
                if !*any_params {
                    if params.len() != target_params.len() {
                        return Ok(false);
                    }
                    for (&pat_p, target_p) in params.iter().zip(target_params) {
                        if !self.match_type_pattern_inner(env, pat_p, target_p, strict_eval)? {
                            return Ok(false);
                        }
                    }
                }
                self.match_type_pattern_inner(env, *result, target_result, strict_eval)
            }
            (
                Type::CallablePattern {
                    any_params,
                    params,
                    obligations,
                    result_mode,
                    result,
                },
                Ty::Callable(target_call),
            ) => {
                if !*any_params {
                    if params.len() != target_call.parameters.len() {
                        return Ok(false);
                    }
                    for ((pat_mode, pat_ty), target_param) in
                        params.iter().zip(&target_call.parameters)
                    {
                        if target_param.optional || target_param.is_meta {
                            return Ok(false);
                        }
                        if *pat_mode != Mode::Via && *pat_mode != target_param.mode {
                            return Ok(false);
                        }
                        if !self.match_type_pattern_inner(
                            env,
                            *pat_ty,
                            &target_param.ty,
                            strict_eval,
                        )? {
                            return Ok(false);
                        }
                    }
                }
                let expected_row = self.effect_row_from_paths(env, &obligations.effects);
                let (forbid_row, forbid_behavior_spans, forbid_all_span) =
                    self.expand_effect_paths(env, &obligations.forbids, true, true);
                let pat_open = obligations.open_effects || expected_row.open;
                for req in &expected_row.concrete {
                    if !target_call
                        .effects
                        .iter()
                        .any(|e| self.effect_covers(e, req))
                    {
                        return Ok(false);
                    }
                }
                for req_var in &expected_row.vars {
                    if !target_call.effect_vars.contains(req_var) {
                        return Ok(false);
                    }
                }
                if forbid_all_span.is_some()
                    && !target_call.forbid_all_effects
                    && (target_call.open_effects
                        || !target_call.effects.is_empty()
                        || !target_call.effect_vars.is_empty()
                        || !target_call.effect_infers.is_empty())
                {
                    return Ok(false);
                }
                for &(behavior, _) in &forbid_behavior_spans {
                    if behavior == lang_syntax::syntax::ForbiddenBehavior::Ctl {
                        if !target_call
                            .forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
                        {
                            if target_call.open_effects {
                                return Ok(false);
                            }
                            let extra_ctl = target_call.effects.iter().any(|eff| {
                                !expected_row
                                    .concrete
                                    .iter()
                                    .any(|req| self.effect_covers(eff, req))
                                    && self.effect_label_has_ctl(eff)
                            }) || target_call
                                .effect_vars
                                .iter()
                                .any(|v| !expected_row.vars.contains(v));
                            if extra_ctl {
                                return Ok(false);
                            }
                        }
                    } else if !target_call.forbids_behavior(behavior) {
                        return Ok(false);
                    }
                }
                for forbid_eff in &forbid_row.concrete {
                    let target_forbids_it = target_call.forbid_all_effects
                        || target_call.forbid_effects.iter().any(|af| {
                            self.effect_covers(af, forbid_eff) || self.effect_covers(forbid_eff, af)
                        });
                    if !target_forbids_it
                        && (target_call.open_effects
                            || !target_call.effect_vars.is_empty()
                            || target_call.effects.iter().any(|eff| {
                                self.effect_covers(forbid_eff, eff)
                                    || self.effect_covers(eff, forbid_eff)
                            }))
                    {
                        return Ok(false);
                    }
                }
                if !pat_open
                    && expected_row.concrete.is_empty()
                    && expected_row.vars.is_empty()
                    && (target_call.open_effects
                        || !target_call.effects.is_empty()
                        || !target_call.effect_vars.is_empty()
                        || !target_call.effect_infers.is_empty())
                {
                    return Ok(false);
                }
                let expected_state = self.state_clauses_from_obligations(env, obligations);
                let req_detach = expected_state.contains(&crate::StateClause::Detach);
                let req_no_up = expected_state.contains(&crate::StateClause::NoUp);
                let req_env = expected_state.contains(&crate::StateClause::Env);
                if req_no_up && (!target_call.is_no_up() || target_call.has_live_state()) {
                    return Ok(false);
                }
                if req_detach && !(target_call.is_no_up() || target_call.is_detach()) {
                    return Ok(false);
                }
                if req_env && !target_call.has_env() {
                    return Ok(false);
                }
                if !req_env && !obligations.open_state && target_call.has_env() {
                    return Ok(false);
                }
                let expected_up_level = expected_state
                    .iter()
                    .filter_map(crate::StateClause::capture_level)
                    .max();
                if let Some(req_level) = expected_up_level {
                    if target_call.capture_level() > req_level {
                        return Ok(false);
                    }
                    if req_level >= 2 && target_call.capture_level() < 2 {
                        return Ok(false);
                    }
                } else if !obligations.open_state
                    && ((expected_state.is_empty()
                        && (target_call.open_state || !target_call.state.is_empty()))
                        || (!req_no_up && target_call.has_live_state()))
                {
                    return Ok(false);
                }
                if let Some(rm) = result_mode
                    && *rm != target_call.result_mode
                {
                    return Ok(false);
                }
                self.match_type_pattern_inner(env, *result, &target_call.result, strict_eval)
            }
            (Type::Tuple(items), Ty::Tuple(targets)) => {
                if items.len() != targets.len() {
                    return Ok(false);
                }
                for ((_, id), target) in items.iter().zip(targets) {
                    if !self.match_type_pattern_inner(env, *id, &target.ty, strict_eval)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Type::Record { fields, tail }, Ty::Record(target, open)) => {
                if tail.is_none() && fields.len() != target.len() {
                    return Ok(false);
                }
                let mut matched = HashSet::new();
                for field in fields {
                    let Some(member) = target.get(&field.name.value) else {
                        return Ok(false);
                    };
                    if !self.is_bare_wildcard_slot(env, &field.storage, field.ty)
                        && (!self.match_member_mode(env, &field.storage, member.mode)
                            || !self.match_type_pattern_inner(
                                env,
                                field.ty,
                                &member.ty,
                                strict_eval,
                            )?)
                    {
                        return Ok(false);
                    }
                    matched.insert(field.name.value.as_str());
                }
                if let Some(FieldTail::Named(name)) = tail
                    && let Some(id) = self.resolve(name.span)
                {
                    let rest: std::collections::BTreeMap<_, _> = target
                        .iter()
                        .filter(|(k, _)| !matched.contains(k.as_str()))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect();
                    env.generics_mut()
                        .values
                        .insert(id, GenericValue::Type(Ty::Record(rest, *open)));
                }
                Ok(true)
            }
            (Type::NominalPattern { outer, payload }, _) => {
                let Ty::Adt(adt) = &target else {
                    return Ok(false);
                };
                if adt.kind != AdtKind::Nominal {
                    return Ok(false);
                }
                if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                    self.sealed_type_match_hit = true;
                    return Ok(false);
                }
                let rep = if self.hir.unit_constructor(adt.definition) {
                    Ty::Unit
                } else if let Some(rep) = self.representation(env, adt) {
                    rep
                } else {
                    return Ok(false);
                };
                if let Some(name) = outer
                    && let Some(id) = self.resolve(name.span)
                {
                    env.generics_mut()
                        .values
                        .insert(id, GenericValue::Type(target.clone()));
                }
                self.match_type_pattern_inner(env, *payload, &rep, strict_eval)
            }
            (
                Type::SumPattern {
                    outer,
                    variants,
                    rest,
                },
                _,
            ) => {
                let Ty::Adt(adt) = &target else {
                    return Ok(false);
                };
                if adt.kind != AdtKind::Sum {
                    return Ok(false);
                }
                if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                    self.sealed_type_match_hit = true;
                    return Ok(false);
                }
                let actual_variants = self.sum_variants(adt);
                if !*rest && variants.len() != actual_variants.len() {
                    return Ok(false);
                }
                for pat_variant in variants {
                    let Some(actual_payload) = actual_variants.get(&pat_variant.name.value) else {
                        return Ok(false);
                    };
                    match (&pat_variant.payload, actual_payload.as_slice()) {
                        (None, []) => {}
                        (Some(pat_args), [Ty::Unit]) if pat_args.is_empty() => {}
                        (Some(pat_args), actual_args) if pat_args.len() == actual_args.len() => {
                            for (&pat_arg, actual_arg) in pat_args.iter().zip(actual_args) {
                                if !self.match_type_pattern_inner(
                                    env,
                                    pat_arg,
                                    actual_arg,
                                    strict_eval,
                                )? {
                                    return Ok(false);
                                }
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(name) = outer
                    && let Some(id) = self.resolve(name.span)
                {
                    env.generics_mut()
                        .values
                        .insert(id, GenericValue::Type(target.clone()));
                }
                Ok(true)
            }
            (Type::Named(path), _)
                if path
                    .segments
                    .last()
                    .is_some_and(|seg| !seg.arguments.is_empty()) =>
            {
                let Some(id) = self.resolve(path.span) else {
                    return Ok(false);
                };
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |s| s.arguments.as_slice());
                if matches!(self.hir.definition(id).kind, DefinitionKind::Primitive(_))
                    && self.hir.definition(id).name.value == "Type"
                {
                    return match (args, &target) {
                        ([GenericArg::Type(p)], Ty::TypeValue(Some(t))) => {
                            self.match_type_pattern_inner(env, *p, t, strict_eval)
                        }
                        _ => Ok(false),
                    };
                }
                if self.hir.std_type(id) == Some(lang_hir::StdType::Set) {
                    return match (args, &target) {
                        ([GenericArg::Type(p)], Ty::Set(elem)) => {
                            self.match_type_pattern_inner(env, *p, elem, strict_eval)
                        }
                        _ => Ok(false),
                    };
                }
                let Ty::Adt(adt) = &target else {
                    return Ok(false);
                };
                if adt.definition != id || args.len() != adt.arguments.len() {
                    return Ok(false);
                }
                for (pat_arg, target_arg) in args.iter().zip(&adt.arguments) {
                    let ok = match (pat_arg, target_arg) {
                        (GenericArg::Type(pat_ty), GenericValue::Type(target_ty)) => {
                            self.match_type_pattern_inner(env, *pat_ty, target_ty, strict_eval)?
                        }
                        (GenericArg::Type(pat_ty), GenericValue::Data(target_val)) => {
                            match &self.ast(env.ctx.file).ty(*pat_ty).value {
                                Type::PatternWildcard => true,
                                Type::PatternBinding(name) => {
                                    if let Some(bid) = self.resolve(name.span) {
                                        env.generics_mut()
                                            .values
                                            .insert(bid, GenericValue::Data(target_val.clone()));
                                    }
                                    true
                                }
                                Type::PatternLiteral(lit) => literal(lit)
                                    .is_ok_and(|v| crate::value::ieee_equal(&v, target_val)),
                                Type::Named(path) => self
                                    .resolve_mode_path_value(env, path)
                                    .is_some_and(|v| crate::value::ieee_equal(&v, target_val)),
                                _ => false,
                            }
                        }
                        (GenericArg::Mode(storage), GenericValue::Data(target_val)) => {
                            let mm = self.member_mode(env, storage);
                            if let Some(is_var) = Self::value_as_slot(target_val) {
                                mm.variable == is_var && mm.mode == Mode::Plain
                            } else if let Some(acc) = Self::value_as_access(target_val) {
                                !mm.variable && mm.mode == acc
                            } else {
                                false
                            }
                        }
                        (GenericArg::Value(expr), GenericValue::Data(target_val)) => self
                            .eval_root(env, *expr, false)
                            .is_some_and(|v| crate::value::ieee_equal(&v, target_val)),
                        _ => false,
                    };
                    if !ok {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                let prev = env.flags.allow_domain;
                env.flags.allow_domain = true;
                let pat_ty = self.type_expr(env, pattern);
                env.flags.allow_domain = prev;
                let pat_ty = self.normalize(&pat_ty);
                match (&pat_ty, &target) {
                    (Ty::Domain(members), Ty::Domain(_)) => {
                        Ok(pat_ty == target
                            || members.len() == 1 && members.first() == Some(&target))
                    }
                    (Ty::Domain(members), _) => Ok(members.iter().any(|m| m == &target)),
                    _ => Ok(pat_ty == target),
                }
            }
        }
    }
}
