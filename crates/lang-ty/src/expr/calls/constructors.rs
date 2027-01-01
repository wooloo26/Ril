use std::collections::HashSet;

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, ExprId, Mode};

use crate::{
    AdtKind, Member, Parameter, Ty,
    check::{Checker, Env, Phase},
};

impl Checker<'_> {
    pub(in crate::expr) fn wrap(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if let Some(id) = self.resolve(path.span) {
            let kind = self.hir.definition(id).kind;
            if kind == DefinitionKind::Generic {
                if let Some(crate::GenericValue::Type(concrete)) =
                    env.generics.values.get(&id).cloned()
                {
                    let ty = self.normalize(&concrete);
                    self.types.insert(path.span, ty.clone());
                    return self.nominal_constructor(env, ty, args, span);
                }
                if let Some(inner_ty) = env
                    .generics
                    .nominal_inner
                    .as_deref()
                    .and_then(|map| map.get(&id))
                    .cloned()
                {
                    if args.len() != 1 {
                        for arg in args {
                            self.expr(env, arg.value, None);
                        }
                        self.error(Code::E0314, span, "invalid constructor payload arity");
                    } else if let Some(arg) = args.first() {
                        let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                        if arg.name.is_some() {
                            self.error(
                                Code::E0339,
                                arg_span,
                                "positional constructor does not accept named arguments",
                            );
                        }
                        self.expect(env, arg.value, &inner_ty);
                    }
                    if !env.flags.shadow {
                        self.staging.static_generic_wraps.insert(
                            span,
                            crate::staging::StaticGenericWrap {
                                caller: crate::env::StagingEnv::from_env(env),
                                param_id: id,
                                span,
                            },
                        );
                    }
                    let ty = Ty::Param(id);
                    self.types.insert(path.span, ty.clone());
                    return ty;
                }
                for arg in args {
                    self.expr(env, arg.value, None);
                }
                self.error(
                    Code::E0338,
                    span,
                    "'::(...)' on a generic type parameter requires narrowing it with '<_::(let Inner)>'",
                );
                return Ty::Unknown;
            }
            if kind != DefinitionKind::Type {
                for arg in args {
                    self.expr(env, arg.value, None);
                }
                self.error(
                    Code::E0338,
                    span,
                    "'::(...)' construction is only valid for nominal wrapper types",
                );
                return Ty::Unknown;
            }
        }
        let ty = self.constructor_type(env, path, expected);
        let result = self.nominal_constructor(env, ty, args, span);
        self.types.insert(path.span, result.clone());
        result
    }

    #[inline(never)]
    pub(crate) fn dynamic_member(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        tag: ExprId,
        args: Option<&[Argument]>,
        expected: Option<&Ty>,
        expr: ExprId,
    ) -> Ty {
        let span = self.ast(env.ctx.file).expr(expr).span;
        if !env.flags.shadow {
            self.staging.static_dynamic_members.insert(
                span,
                crate::staging::StaticDynamicMember {
                    caller: crate::env::StagingEnv::from_env(env),
                    path: path.clone(),
                    tag,
                    pending: None,
                },
            );
        }
        let mut tag_env = env.clone();
        tag_env.ctx.phase = Phase::MetaValue;
        self.expect(&mut tag_env, tag, &Ty::Str);
        let tag_eval = self.evaluate_static(&tag_env, tag);
        if !env.flags.shadow
            && matches!(tag_eval, Err(crate::eval::Signal::Dependent(_)))
            && let Some(plan) = self.staging.static_dynamic_members.get_mut(&span)
        {
            plan.pending = Some(crate::staging::PendingSelection {
                expr,
                arguments: args.map(<[_]>::to_vec),
            });
        }

        // Check if `path` refers to a `sub` or `module` namespace (for `Api::[name]`).
        let namespace_scope = match self.hir.resolve(path.span) {
            Some(
                lang_hir::Resolution::Module(scope) | lang_hir::Resolution::TypeAndModule(_, scope),
            ) => Some(scope),
            Some(lang_hir::Resolution::Definition(def_id)) => {
                match self.hir.definition(def_id).kind {
                    DefinitionKind::Namespace(scope) => Some(scope),
                    _ => None,
                }
            }
            _ => None,
        };
        let variant = match &tag_eval {
            Ok(crate::Value::Str(name)) => self
                .hir
                .sum_selector(path.span, env.effective_scope(), name)
                .map(|(id, tag)| (id, tag.to_owned())),
            _ => None,
        };
        if let Some(target_scope) = namespace_scope
            && variant.is_none()
        {
            match tag_eval {
                Ok(crate::Value::Str(member_name)) => {
                    let found = self
                        .hir
                        .qualified_entries(target_scope, env.effective_scope())
                        .into_iter()
                        .find_map(|(name, res, vis)| {
                            if name == member_name {
                                res.definition().map(|id| (id, vis))
                            } else {
                                None
                            }
                        });
                    if let Some((member_id, vis)) = found {
                        if !self
                            .hir
                            .is_visible(target_scope, env.effective_scope(), vis)
                        {
                            self.error(
                                Code::E0201,
                                span,
                                format!("member '{member_name}' is not visible in this scope"),
                            );
                            return Ty::Unknown;
                        }
                        if !env.flags.shadow {
                            self.staging
                                .concrete_dynamic_targets
                                .insert(span, member_id);
                        }
                        if let Some(args) = args
                            && matches!(
                                self.hir.definition(member_id).kind,
                                DefinitionKind::Function | DefinitionKind::Primitive(_)
                            )
                        {
                            return self.call(env, expr, expr, args, expected, Some(member_id));
                        }
                        let member_ty = self.def_type(env, member_id, span, None, args.is_some());
                        if let Some(args) = args {
                            return self.call_resolved_dynamic(
                                env, member_id, &member_ty, args, expected, span,
                            );
                        }
                        return member_ty;
                    }
                    self.error(Code::E0209, span, format!("unknown member '{member_name}'"));
                    return Ty::Unknown;
                }
                Err(crate::eval::Signal::Dependent(_)) => {
                    if let Some(args) = args {
                        for arg in args {
                            self.expr(env, arg.value, None);
                        }
                    }
                    return expected.cloned().unwrap_or(Ty::Unknown);
                }
                Ok(_) => {
                    self.error(
                        Code::E0301,
                        span,
                        "dynamic member selector must evaluate to str",
                    );
                    return Ty::Unknown;
                }
                Err(failure) => {
                    self.diagnostics.push(failure.diagnostic(span));
                    return Ty::Unknown;
                }
            }
        }

        // Otherwise `path` must resolve to a Sum type (concrete or generic param).
        let target_ty = if let Some(def_id) = self.resolve(path.span)
            && self.hir.definition(def_id).kind == DefinitionKind::Generic
        {
            match env.generics.values.get(&def_id).cloned() {
                Some(crate::GenericValue::Type(t)) => self.normalize(&t),
                _ => Ty::Param(def_id),
            }
        } else {
            self.selected_sum_type(env, path, variant.as_ref().map(|(id, _)| *id), expected)
        };
        let norm_target = self.normalize(&target_ty);
        self.types.insert(path.span, norm_target.clone());
        if let Ty::Adt(adt) = &norm_target
            && adt.kind == AdtKind::Sum
            && !self.is_fully_accessible_in(adt, env.effective_scope())
        {
            self.error(Code::E0308, span, "sum variants are sealed");
            return Ty::Unknown;
        }

        let tag_str = match tag_eval {
            Ok(crate::Value::Str(s)) => Some(variant.map_or(s, |(_, tag)| tag)),
            Err(crate::eval::Signal::Dependent(_)) => None,
            Ok(_) => {
                self.error(
                    Code::E0301,
                    span,
                    "dynamic variant selector must evaluate to str",
                );
                return Ty::Unknown;
            }
            Err(failure) => {
                self.diagnostics.push(failure.diagnostic(span));
                return Ty::Unknown;
            }
        };

        let (Ty::Adt(adt), Some(tag_str)) = (&norm_target, tag_str) else {
            if matches!(norm_target, Ty::Param(_) | Ty::Unknown | Ty::Infer(_)) {
                if let Some(args) = args {
                    for arg in args {
                        self.expr(env, arg.value, None);
                    }
                }
                return norm_target;
            }
            if !matches!(norm_target, Ty::Adt(_)) {
                self.error(
                    Code::E0301,
                    span,
                    "dynamic variant '::[...]' requires a sum type",
                );
                return Ty::Unknown;
            }
            if let Some(args) = args {
                for arg in args {
                    self.expr(env, arg.value, None);
                }
            }
            return norm_target;
        };

        if adt.kind != AdtKind::Sum {
            self.error(
                Code::E0301,
                span,
                "dynamic variant '::[...]' requires a sum type",
            );
            return Ty::Unknown;
        }
        let variants = self.sum_variants(adt);
        let Some(payloads) = variants.get(&tag_str) else {
            self.error(Code::E0336, span, format!("unknown sum variant {tag_str}"));
            return Ty::Unknown;
        };
        if !env.flags.shadow {
            self.staging
                .concrete_dynamic_tags
                .insert(span, tag_str.clone());
        }
        match args {
            None => {
                if !payloads.is_empty() {
                    self.error(
                        Code::E0314,
                        span,
                        "payload variant requires '(...)' arguments",
                    );
                }
            }
            Some([]) => {
                if !(payloads.is_empty() || payloads.as_slice() == [Ty::Unit]) {
                    self.error(Code::E0314, span, "invalid variant payload arity");
                }
            }
            Some([single]) => {
                if single.name.is_some() {
                    self.error(
                        Code::E0339,
                        self.ast(env.ctx.file).expr(single.value).span,
                        "variant constructor does not accept named arguments",
                    );
                }
                match payloads.as_slice() {
                    [] => {
                        self.expect(env, single.value, &Ty::Unit);
                    }
                    [one] => {
                        self.expect_variant_payload(env, single.value, one);
                    }
                    many => {
                        let modes = self
                            .adts
                            .sum_variant_member_modes
                            .get(&adt.definition)
                            .and_then(|m| m.get(&tag_str));
                        let tuple_ty = Ty::Tuple(
                            many.iter()
                                .enumerate()
                                .map(|(i, ty)| Member {
                                    mode: modes
                                        .and_then(|ms| ms.get(i))
                                        .copied()
                                        .unwrap_or(crate::MemberMode::PLAIN),
                                    ty: ty.clone(),
                                })
                                .collect(),
                        );
                        self.expect_variant_payload(env, single.value, &tuple_ty);
                        if !env.flags.shadow {
                            self.tuple_payloads.insert(span, many.len());
                        }
                    }
                }
            }
            Some(many) => {
                if many.len() != payloads.len() {
                    for arg in many {
                        self.expr(env, arg.value, None);
                    }
                    self.error(Code::E0314, span, "invalid variant payload arity");
                } else {
                    for (arg, payload_ty) in many.iter().zip(payloads) {
                        if arg.name.is_some() {
                            self.error(
                                Code::E0339,
                                self.ast(env.ctx.file).expr(arg.value).span,
                                "variant constructor does not accept named arguments",
                            );
                        }
                        self.expect_variant_payload(env, arg.value, payload_ty);
                    }
                }
            }
        }
        norm_target
    }

    pub(crate) fn selected_sum_type(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        selected: Option<DefinitionId>,
        expected: Option<&Ty>,
    ) -> Ty {
        if let Some(parent) = selected
            && self.resolve(path.span) != Some(parent)
        {
            if let Some(ty) = expected
                && matches!(ty.base_ty(), Ty::Adt(a) if a.definition == parent)
            {
                return ty.clone();
            }
            let args = path
                .segments
                .last()
                .map_or(&[][..], |segment| segment.arguments.as_slice());
            return self
                .resolve_variant_adt(env, parent, args, path.span)
                .map_or(Ty::Unknown, Ty::Adt);
        }
        self.constructor_type(env, path, expected)
    }

    fn call_resolved_dynamic(
        &mut self,
        env: &mut Env,
        _member_id: lang_hir::DefinitionId,
        member_ty: &Ty,
        args: &[Argument],
        _expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let norm = self.normalize(member_ty);
        let Ty::Callable(sig) = norm else {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            self.error(Code::E0301, span, "selected member is not callable");
            return Ty::Unknown;
        };
        if args.len() != sig.parameters.len() {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            self.error(Code::E0314, span, "wrong number of arguments");
            return sig.result.clone();
        }
        for (arg, param) in args.iter().zip(&sig.parameters) {
            self.expect(env, arg.value, &param.ty);
        }
        sig.result.clone()
    }

    pub(super) fn nominal_constructor(
        &mut self,
        env: &mut Env,
        ty: Ty,
        args: &[Argument],
        span: Span,
    ) -> Ty {
        if let Ty::Refined(base, refs) = self.normalize(&ty) {
            let inner = self.nominal_constructor(env, (*base).clone(), args, span);
            if inner == Ty::Unknown {
                return Ty::Unknown;
            }
            if !env.flags.shadow
                && !env.flow.refinements.dbm.unsat
                && let [arg] = args
            {
                for r in &refs {
                    if let crate::TypeRefinement::Pred(pred) = r {
                        let payload_pred = pred
                            .map_atoms(&mut |a| match a {
                                crate::RefinementAtom::SelfVal(steps) => {
                                    if let Some((crate::solver::PathStep::Inner, rest)) =
                                        steps.split_first()
                                    {
                                        Some(crate::RefinementAtom::SelfVal(rest.to_vec()))
                                    } else {
                                        Some(a.clone())
                                    }
                                }
                                crate::RefinementAtom::SelfLen(steps) => {
                                    if let Some((crate::solver::PathStep::Inner, rest)) =
                                        steps.split_first()
                                    {
                                        Some(crate::RefinementAtom::SelfLen(rest.to_vec()))
                                    } else {
                                        Some(a.clone())
                                    }
                                }
                                other => Some(other.clone()),
                            })
                            .unwrap_or_else(|| pred.clone());
                        self.verify_refinement_pred_on_expr(
                            env,
                            arg.value,
                            &payload_pred,
                            span,
                            "constructed value does not satisfy refined type",
                            Code::E0364,
                        );
                    }
                }
            }
            return Ty::Refined(Box::new(inner), refs);
        }
        let Ty::Adt(adt) = &ty else {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            if ty != Ty::Unknown {
                self.error(Code::E0338, span, "type is not a nominal wrapper");
            }
            return Ty::Unknown;
        };
        if adt.kind == AdtKind::Sum {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            self.error(
                Code::E0338,
                span,
                "sum types do not use nominal '::(...)' construction",
            );
            return Ty::Unknown;
        }
        if !self.is_fully_accessible_in(adt, env.ctx.scope) {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::PanicReport) {
                self.error(
                    Code::E0301,
                    span,
                    "Panic::Report has no accessible constructor",
                );
            } else {
                self.error(Code::E0308, span, "type constructor is sealed");
            }
            return Ty::Unknown;
        }
        let is_unit_nominal = self.hir.unit_constructor(adt.definition);
        let rep = self.representation(env, adt);
        if is_unit_nominal || rep.is_none() {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            self.error(
                Code::E0338,
                span,
                "unit nominal type does not use '::(...)' wrap syntax",
            );
            return Ty::Unknown;
        }
        let had_inferred_generics = adt.arguments.iter().any(|a| match a {
            crate::GenericValue::Type(t) => self.contains_infer(t),
            _ => false,
        });
        let has_invariants = self.has_type_invariants(adt.definition)
            || rep
                .as_ref()
                .is_some_and(|r| matches!(self.normalize(r), Ty::Refined(..) | Ty::Literal(_)));
        if has_invariants
            && !had_inferred_generics
            && !self.adts.mutable_invariant_adts.contains(&adt.definition)
            && let Some(ref rep_ty) = rep
            && self.contains_live_member_schema_deep(env, rep_ty, &mut HashSet::new())
        {
            self.error(
                Code::E0356,
                span,
                "type with static invariant cannot be instantiated with mutable, var, ref, or live member storage",
            );
        }
        let is_non_writable_target = !had_inferred_generics && self.is_non_writable_ty(env, &ty);
        let finalize_inferred = |checker: &mut Self, env: &mut Env, raw_ty: &Ty| -> Ty {
            let norm = checker.normalize(raw_ty);
            if had_inferred_generics && let Ty::Adt(norm_adt) = &norm {
                if !env.flags.shadow {
                    checker.validate_type_generic_uses(
                        env,
                        norm_adt.definition,
                        &norm_adt.arguments,
                        span,
                    );
                }
                if has_invariants
                    && !checker
                        .adts
                        .mutable_invariant_adts
                        .contains(&norm_adt.definition)
                    && let Some(norm_rep) = checker.representation(env, norm_adt)
                    && checker.contains_live_member_schema_deep(env, &norm_rep, &mut HashSet::new())
                {
                    checker.error(
                        Code::E0356,
                        span,
                        "type with static invariant cannot be instantiated with mutable, var, ref, or live member storage",
                    );
                }
            }
            norm
        };
        let rep_base = rep.as_ref().map(|r| self.normalize(r).base_ty().clone());
        if let Some(Ty::Record(required, open)) = rep_base {
            if args.len() != 1 {
                for arg in args {
                    self.expr(env, arg.value, None);
                }
                self.error(Code::E0314, span, "invalid constructor payload arity");
                return ty;
            }
            let Some(arg) = args.first() else {
                return ty;
            };
            let arg_node = self.ast(env.ctx.file).expr(arg.value).clone();
            if arg.name.is_some() {
                self.error(
                    Code::E0339,
                    arg_node.span,
                    "positional constructor does not accept named arguments",
                );
            }
            let record_mode_ok = if is_non_writable_target {
                arg.mode == Mode::Plain
            } else {
                matches!(arg.mode, Mode::Plain | Mode::Ref | Mode::Shared)
            };
            if !record_mode_ok {
                self.error(
                    Code::E0406,
                    arg_node.span,
                    "constructor argument has an unsupported access mode",
                );
            }
            if let syntax::Expr::Record {
                name: None,
                fields,
                spread,
            } = &arg_node.value
            {
                let spread_info = spread.map(|sid| self.eval_record_spread(env, sid));
                let inner_ty = self.record_literal_against_schema(
                    env,
                    fields,
                    spread_info,
                    crate::expr::composites::RecordSchema {
                        required,
                        open,
                        named_schema: true,
                        nominal_adt: Some(&ty),
                    },
                    arg_node.span,
                );
                self.verify_record_dependencies(
                    env,
                    arg.value,
                    &inner_ty,
                    arg_node.span,
                    Code::E0364,
                );
                self.types.insert(arg_node.span, inner_ty);
            } else {
                let rep_ty = Ty::Record(required, open);
                self.expect(env, arg.value, &rep_ty);
                if rep_ty.is_sigma_record() {
                    self.verify_ty_refinements(
                        env,
                        arg.value,
                        &rep_ty,
                        arg_node.span,
                        "nominal payload does not satisfy refined type",
                    );
                }
            }
            let norm_ty = finalize_inferred(self, env, &ty);
            if had_inferred_generics
                && self.is_non_writable_ty(env, &norm_ty)
                && arg.mode != Mode::Plain
            {
                self.error(
                    Code::E0406,
                    arg_node.span,
                    "constructor argument has an unsupported access mode",
                );
            }
            if has_invariants && !env.flags.shadow {
                let norm_adt = match &norm_ty {
                    Ty::Adt(a) => a,
                    _ => adt,
                };
                self.verify_type_invariants(
                    env,
                    norm_adt,
                    crate::proofs::ProofArgVal::Expr(arg.value),
                    span,
                );
            }
            return norm_ty;
        }
        if let Some(Ty::Tuple(fields)) = &rep_base
            && let [arg] = args
            && fields.len() >= 2
        {
            let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
            if arg.name.is_some() {
                self.error(
                    Code::E0339,
                    arg_span,
                    "positional constructor does not accept named arguments",
                );
            }
            let tuple_mode_ok = if is_non_writable_target {
                arg.mode == Mode::Plain
            } else {
                matches!(arg.mode, Mode::Plain | Mode::Ref | Mode::Shared)
            };
            if !tuple_mode_ok {
                self.error(
                    Code::E0406,
                    arg_span,
                    "constructor argument has an unsupported access mode",
                );
            }
            let tuple_ty = Ty::Tuple(fields.clone());
            self.expect(env, arg.value, &tuple_ty);
            let norm_ty = finalize_inferred(self, env, &ty);
            if had_inferred_generics
                && self.is_non_writable_ty(env, &norm_ty)
                && arg.mode != Mode::Plain
            {
                self.error(
                    Code::E0406,
                    arg_span,
                    "constructor argument has an unsupported access mode",
                );
            }
            if has_invariants && !env.flags.shadow {
                let norm_adt = match &norm_ty {
                    Ty::Adt(a) => a,
                    _ => adt,
                };
                self.verify_type_invariants(
                    env,
                    norm_adt,
                    crate::proofs::ProofArgVal::Expr(arg.value),
                    span,
                );
            }
            return norm_ty;
        }
        if args.is_empty() && matches!(rep_base, Some(Ty::Unit)) {
            return ty;
        }
        let params = match rep_base {
            Some(Ty::Tuple(fields)) => fields.into_iter().map(|m| m.ty).collect(),
            Some(_) => vec![rep.unwrap_or_else(|| unreachable!())],
            None => unreachable!(),
        };
        if args.len() != params.len() {
            self.error(Code::E0314, span, "invalid constructor payload arity");
        }
        let single = params.len() == 1;
        for (arg, param_ty) in args.iter().zip(params) {
            let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
            if arg.name.is_some() {
                self.error(
                    Code::E0339,
                    arg_span,
                    "positional constructor does not accept named arguments",
                );
            }
            let allowed_mode = if single && !is_non_writable_target {
                matches!(arg.mode, Mode::Plain | Mode::Ref | Mode::Shared | Mode::New)
            } else {
                arg.mode == Mode::Plain
            };
            if !allowed_mode {
                self.error(
                    Code::E0406,
                    arg_span,
                    "constructor argument has an unsupported access mode",
                );
            }
            self.expect(env, arg.value, &param_ty);
            if matches!(arg.mode, Mode::Mut | Mode::Shared | Mode::Ref | Mode::New)
                && let Some(arg_ty) = self.types.get(&arg_span).cloned()
            {
                let is_no_borrow = self.is_no_borrow_ty(env, &arg_ty);
                let is_linear_root = self.is_linear_root_ty(env, &arg_ty);
                let is_user_linear = is_linear_root && !is_no_borrow;
                let is_non_writable_arg = self.is_non_writable_ty(env, &arg_ty);
                if arg.mode == Mode::New {
                    if is_non_writable_arg {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "non-writable argument does not use new mode",
                        );
                    }
                } else if is_no_borrow {
                    self.error(
                        Code::E0553,
                        arg_span,
                        "consume-only linear type cannot carry live authority",
                    );
                } else if is_user_linear && arg.mode == Mode::Shared {
                    self.error(
                        Code::E0553,
                        arg_span,
                        "linear type cannot carry shared ^mut authority",
                    );
                } else if !is_user_linear && is_non_writable_arg {
                    self.error(
                        Code::E0401,
                        arg_span,
                        "non-writable argument cannot carry live authority",
                    );
                }
            }
        }
        let norm_ty = finalize_inferred(self, env, &ty);
        if had_inferred_generics {
            let final_non_writable = self.is_non_writable_ty(env, &norm_ty);
            for arg in args {
                let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                let allowed = if single && !final_non_writable {
                    matches!(arg.mode, Mode::Plain | Mode::Ref | Mode::Shared | Mode::New)
                } else {
                    arg.mode == Mode::Plain
                };
                if !allowed {
                    self.error(
                        Code::E0406,
                        arg_span,
                        "constructor argument has an unsupported access mode",
                    );
                }
            }
        }
        if has_invariants && !env.flags.shadow && !args.is_empty() {
            let subject = if single && let Some(first) = args.first() {
                crate::proofs::ProofArgVal::Expr(first.value)
            } else {
                crate::proofs::ProofArgVal::TupleExprs(args.iter().map(|a| a.value).collect())
            };
            let norm_adt = match &norm_ty {
                Ty::Adt(a) => a,
                _ => adt,
            };
            self.verify_type_invariants(env, norm_adt, subject, span);
        }
        norm_ty
    }

    pub(crate) fn constructor_type(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        expected: Option<&Ty>,
    ) -> Ty {
        let no_explicit_args = path
            .segments
            .last()
            .is_some_and(|segment| segment.arguments.is_empty());
        if let Some(exp) = expected
            && no_explicit_args
        {
            let norm_exp = self.normalize(exp);
            let base_adt = match &norm_exp {
                Ty::Adt(adt) => Some(adt),
                Ty::Refined(base, _) => match base.as_ref() {
                    Ty::Adt(adt) => Some(adt),
                    _ => None,
                },
                _ => None,
            };
            if let Some(adt) = base_adt
                && let Some(resolved) = self.resolve(path.span)
                && resolved == adt.definition
            {
                return norm_exp;
            }
        }
        if no_explicit_args
            && let Some(resolved) = self.resolve(path.span)
            && self.hir.definition(resolved).kind == DefinitionKind::Type
            && let Some(stmt) = self.hir.definition(resolved).stmt
        {
            let def_file = self.hir.definition(resolved).name.span.file;
            if let syntax::StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind
                && decl.kind == syntax::TypeKind::Nominal
                && !decl.generics.is_empty()
                && matches!(decl.definition, syntax::TypeDefinition::Data(_))
                && decl
                    .generics
                    .iter()
                    .all(|p| !crate::forms::is_value_generic_param(p) && !p.is_effect)
            {
                let decl = decl.clone();
                let fresh_args = decl
                    .generics
                    .iter()
                    .map(|_| crate::GenericValue::Type(self.fresh()))
                    .collect();
                return self.adt(resolved, &decl, fresh_args);
            }
        }
        self.named_type(env, path)
    }

    fn expect_variant_payload(&mut self, env: &mut Env, expr: ExprId, expected: &Ty) {
        self.expect(env, expr, expected);
        self.verify_variant_payload(env, expr, expected);
    }

    pub(super) fn verify_variant_payload(&mut self, env: &mut Env, expr: ExprId, expected: &Ty) {
        if !env.flags.shadow && Self::ty_contains_refinement(&self.normalize(expected)) {
            self.verify_ty_refinements(
                env,
                expr,
                expected,
                self.ast(env.ctx.file).expr(expr).span,
                crate::proofs::VARIANT_PAYLOAD_PROOF,
            );
        }
    }

    pub(super) fn check_tuple_payload(
        &mut self,
        env: &mut Env,
        arguments: &[Argument],
        parts: &[Ty],
        span: Span,
    ) -> bool {
        let [argument] = arguments else { return false };
        if parts.len() < 2 {
            return false;
        }
        let tuple = Ty::Tuple(parts.iter().cloned().map(Member::plain).collect());
        if argument.mode != Mode::Plain {
            self.error(
                Code::E0406,
                self.ast(env.ctx.file).expr(argument.value).span,
                "tuple payload must be plain",
            );
        }
        self.expect_variant_payload(env, argument.value, &tuple);
        self.tuple_payloads.insert(span, parts.len());
        true
    }

    pub(super) fn check_packed_tuple_payload(
        &mut self,
        env: &mut Env,
        arguments: &[Argument],
        parameters: &[Parameter],
        span: Span,
    ) -> bool {
        if arguments.len() < 2 {
            return false;
        }
        let [parameter] = parameters else {
            return false;
        };
        let mut expected_base = self.normalize(&parameter.ty);
        while let Ty::Refined(base, _) = expected_base {
            expected_base = self.normalize(&base);
        }
        let expected_elems = match &expected_base {
            Ty::Tuple(elems) if elems.len() == arguments.len() => Some(elems.clone()),
            Ty::Infer(_) | Ty::Unknown => None,
            _ => return false,
        };
        let mut members = Vec::with_capacity(arguments.len());
        for (i, arg) in arguments.iter().enumerate() {
            let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
            if let Some(name) = &arg.name {
                self.error(
                    Code::E0339,
                    name.span,
                    "variant constructor does not accept named arguments",
                );
            }
            if arg.mode != Mode::Plain {
                self.error(Code::E0406, arg_span, "tuple payload must be plain");
            }
            let elem_expected = expected_elems.as_ref().and_then(|e| e.get(i));
            let ty = self.value_expr(env, arg.value, elem_expected.map(|m| &m.ty));
            if !env.flags.shadow
                && let Some(m) = elem_expected
                && Self::ty_contains_refinement(&self.normalize(&m.ty))
            {
                self.verify_ty_refinements(
                    env,
                    arg.value,
                    &m.ty,
                    arg_span,
                    crate::proofs::VARIANT_PAYLOAD_PROOF,
                );
            }
            members.push(Member::plain(ty));
        }
        let tuple = Ty::Tuple(members);
        self.require(env, span, &tuple, &parameter.ty);
        self.packed_tuple_payloads.insert(span);
        true
    }

    pub(crate) fn check_quote_target(
        &mut self,
        env: &mut Env,
        target: &lang_syntax::syntax::QuoteTarget,
        span: Span,
    ) -> Ty {
        use crate::value::QuotedEntity;
        use lang_syntax::syntax::{ForbiddenBehavior, QuoteTarget, Type};
        match target {
            QuoteTarget::Type(ty_id) => {
                if let Type::Named(path) = &self.ast(env.ctx.file).ty(*ty_id).value
                    && path.segments.last().is_some_and(|s| s.arguments.is_empty())
                {
                    match self.hir.resolve(path.span) {
                        Some(lang_hir::Resolution::Module(scope)) => {
                            return Ty::Entity(Some(QuotedEntity::Module(scope)));
                        }
                        Some(lang_hir::Resolution::Definition(id)) => {
                            match self.hir.definition(id).kind {
                                DefinitionKind::Function | DefinitionKind::Namespace(_) => {
                                    return Ty::Entity(Some(QuotedEntity::Def(id)));
                                }
                                DefinitionKind::Variant(sum_id) => {
                                    let tag = self.hir.definition(id).name.value.clone();
                                    let parent_args = path
                                        .segments
                                        .len()
                                        .checked_sub(2)
                                        .and_then(|i| path.segments.get(i))
                                        .map_or(&[][..], |seg| seg.arguments.as_slice());
                                    if let Some(adt) =
                                        self.resolve_variant_adt(env, sum_id, parent_args, span)
                                    {
                                        if !self.is_fully_accessible_in(&adt, env.effective_scope())
                                        {
                                            self.error(
                                                Code::E0308,
                                                span,
                                                "type representation is sealed",
                                            );
                                            return Ty::Unknown;
                                        }
                                        return Ty::Entity(Some(QuotedEntity::Variant(adt, tag)));
                                    }
                                    return Ty::Entity(None);
                                }
                                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias => {
                                    self.error(
                                        Code::E0818,
                                        span,
                                        "effect quotation requires '@' prefix: write '<@Eff>'",
                                    );
                                    return Ty::Unknown;
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
                let prev = env.flags.allow_domain;
                env.flags.allow_domain = true;
                let inner = self.type_expr(env, *ty_id);
                env.flags.allow_domain = prev;
                Ty::TypeValue(Some(Box::new(inner)))
            }
            QuoteTarget::Effect(path) => {
                if let [seg] = path.segments.as_slice()
                    && seg.arguments.is_empty()
                    && (seg.name.value == "io"
                        || seg.name.value == "all"
                        || ForbiddenBehavior::from_name(&seg.name.value).is_some())
                {
                    self.error(
                        Code::E0818,
                        span,
                        "cannot quote built-in behavior or '@io' as a declared effect",
                    );
                    return Ty::Unknown;
                }
                if let Some(id) = self.resolve(path.span)
                    && matches!(
                        self.hir.definition(id).kind,
                        DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                    )
                {
                    Ty::Entity(Some(QuotedEntity::Def(id)))
                } else {
                    self.error(
                        Code::E0818,
                        span,
                        "effect quotation requires a declared effect or effect alias",
                    );
                    Ty::Unknown
                }
            }
            QuoteTarget::DynamicMember {
                is_effect,
                path,
                member,
            } => {
                self.expect(env, *member, &Ty::Str);
                let res = self.hir.resolve(path.span);
                let valid = if *is_effect {
                    res.and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(
                                self.hir.definition(id).kind,
                                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                            )
                        })
                } else {
                    matches!(
                        res,
                        Some(
                            lang_hir::Resolution::Module(_)
                                | lang_hir::Resolution::TypeAndModule(_, _)
                        )
                    ) || res
                        .and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(
                                self.hir.definition(id).kind,
                                DefinitionKind::Effect(_)
                                    | DefinitionKind::EffectAlias
                                    | DefinitionKind::Namespace(_)
                                    | DefinitionKind::Sum(_)
                                    | DefinitionKind::Type
                                    | DefinitionKind::Generic
                            )
                        })
                };
                if !valid {
                    self.error(
                        Code::E0818,
                        path.span,
                        if *is_effect {
                            "dynamic effect quotation requires a declared effect or effect alias"
                        } else {
                            "dynamic declaration quotation requires an effect, sum type, sub, or module namespace"
                        },
                    );
                } else if !*is_effect
                    && !matches!(res, Some(lang_hir::Resolution::TypeAndModule(_, _)))
                    && res
                        .and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(
                                self.hir.definition(id).kind,
                                DefinitionKind::Sum(_) | DefinitionKind::Type
                            )
                        })
                {
                    let raw_sum = self.named_type(env, path);
                    let sum_ty = self.normalize(&raw_sum);
                    match sum_ty {
                        Ty::Adt(adt) if adt.kind == crate::AdtKind::Sum => {
                            if !self.is_fully_accessible_in(&adt, env.effective_scope()) {
                                self.error(Code::E0308, path.span, "type representation is sealed");
                            }
                        }
                        Ty::Param(_) | Ty::Infer(_) | Ty::Unknown => {}
                        _ => {
                            self.error(
                                Code::E0818,
                                path.span,
                                "dynamic declaration quotation requires an effect, sum type, sub, or module namespace",
                            );
                        }
                    }
                }
                Ty::Entity(None)
            }
        }
    }

    pub(crate) fn resolve_variant_adt(
        &mut self,
        env: &mut Env,
        sum_id: lang_hir::DefinitionId,
        parent_args: &[lang_syntax::syntax::GenericArg],
        span: Span,
    ) -> Option<std::sync::Arc<crate::Adt>> {
        let def = self.hir.definition(sum_id);
        let stmt = def.stmt?;
        let decl = match &self.ast(def.name.span.file).stmt(stmt).value.kind {
            lang_syntax::syntax::StmtKind::Type(decl) => decl.clone(),
            _ => return None,
        };
        let (arguments, _) = self.type_arguments(env, sum_id, &decl.generics, parent_args, span);
        match self.adt(sum_id, &decl, arguments) {
            Ty::Adt(adt) => Some(adt),
            _ => None,
        }
    }

    pub(super) fn quote_field_entity(
        &mut self,
        env: &mut Env,
        base: lang_syntax::syntax::TypeId,
        field: &lang_syntax::syntax::Member,
        span: Span,
    ) -> Ty {
        use crate::value::QuotedEntity;
        let base_node = self.ast(env.ctx.file).ty(base);
        let base_span = base_node.span;
        let (is_raw, inner_base) = match base_node.value {
            lang_syntax::syntax::Type::Raw(inner) => (true, inner),
            _ => (false, base),
        };
        let raw_base = self.type_expr(env, inner_base);
        let base_ty = self.normalize(&raw_base);
        if !is_raw
            && let Ty::Adt(adt) = &base_ty
            && adt.kind == crate::AdtKind::Nominal
        {
            if !adt.is_payload_accessible_in(self.hir, env.effective_scope()) {
                self.error(Code::E0308, span, "type representation is sealed");
            } else {
                let adt_name = &self.hir.definition(adt.definition).name.value;
                let mut diag = lang_source::diag::Diagnostic::error(
                    Code::E0337,
                    span,
                    format!("nominal type '{adt_name}' requires '._' to access its representation"),
                )
                .with_help("insert '._' before projecting into a nominal type");
                if let Some(fix) = self.build_insert_raw_fix(span.file, base_span.end, span) {
                    diag = diag.with_fix(fix);
                }
                self.error_diag(diag);
            }
            return Ty::Entity(None);
        }
        let static_key = match field {
            lang_syntax::syntax::Member::Name(name) => Some(name.value.clone()),
            lang_syntax::syntax::Member::Computed(expr) => {
                self.expect(env, *expr, &Ty::Str);
                let mut meta_env = env.clone();
                meta_env.ctx.phase = Phase::MetaValue;
                match self.eval_root(&meta_env, *expr, false) {
                    Some(crate::Value::Str(s)) => Some(s),
                    _ => None,
                }
            }
            lang_syntax::syntax::Member::Index(_) => {
                self.error(
                    Code::E0818,
                    span,
                    "Meta::attrs field target requires a nominal record type",
                );
                return Ty::Entity(None);
            }
        };
        let ty = match base_ty {
            Ty::Adt(adt) => {
                if !self.is_fully_accessible_in(&adt, env.effective_scope()) {
                    self.error(Code::E0308, span, "type representation is sealed");
                    Ty::Entity(None)
                } else if !self.is_nominal_record(env, &adt) {
                    self.error(
                        Code::E0818,
                        span,
                        "Meta::attrs field target requires a nominal record type",
                    );
                    Ty::Entity(None)
                } else if let Some(key) = static_key {
                    let has_field = self.nominal_record_has_field(env, &adt, &key);
                    if !has_field {
                        self.error(Code::E0818, span, "invalid metadata coordinate");
                        Ty::Entity(None)
                    } else {
                        Ty::Entity(Some(QuotedEntity::Field(adt, key)))
                    }
                } else {
                    Ty::Entity(None)
                }
            }
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => {
                Ty::Entity(None)
            }
            _ => {
                self.error(
                    Code::E0818,
                    span,
                    "Meta::attrs field target requires a nominal record type",
                );
                Ty::Entity(None)
            }
        };
        self.types.insert(span, ty.clone());
        ty
    }

    pub(super) fn validate_reflect_call(
        &mut self,
        env: &Env,
        def_id: Option<lang_hir::DefinitionId>,
        arg_by_formal: &[Option<lang_syntax::syntax::ExprId>],
        span: Span,
    ) {
        use crate::value::QuotedEntity;
        use lang_hir::Intrinsic;
        let Some(id) = def_id else {
            return;
        };
        let Some(intrinsic) = self.hir.intrinsic(id) else {
            return;
        };
        if !matches!(
            intrinsic,
            Intrinsic::ReflectAttrs | Intrinsic::ReflectOps | Intrinsic::ReflectFns
        ) || env.flags.shadow
        {
            return;
        }
        let Some(Some(target_expr)) = arg_by_formal.first() else {
            return;
        };
        let target_span = self.ast(env.ctx.file).expr(*target_expr).span;
        let Some(raw_ty) = self.types.get(&target_span).cloned() else {
            return;
        };
        let target_ty = self.normalize(&raw_ty);
        match intrinsic {
            Intrinsic::ReflectAttrs => match target_ty {
                Ty::Entity(_) | Ty::TypeValue(None) | Ty::Param(_) | Ty::Infer(_) | Ty::Unknown => {
                }
                Ty::TypeValue(Some(inner)) => {
                    let base = self.normalize(&inner);
                    if !matches!(
                        base,
                        Ty::Adt(_)
                            | Ty::Param(_)
                            | Ty::Infer(_)
                            | Ty::Projection(..)
                            | Ty::Computed(_)
                            | Ty::Unknown
                    ) {
                        self.error(
                            Code::E0818,
                            target_span,
                            "Meta::attrs requires a declared type, member, function, effect, effect operation, or sub target",
                        );
                    }
                }
                _ => {
                    self.error(
                        Code::E0818,
                        target_span,
                        "Meta::attrs requires a quoted declaration or member target",
                    );
                }
            },
            Intrinsic::ReflectOps => match target_ty {
                Ty::Entity(Some(QuotedEntity::Def(eff_id))) => {
                    if let Err(sig) =
                        self.eval_effect_leaves_by_id(env.effective_scope(), eff_id, target_span)
                    {
                        self.diagnostics.push(sig.diagnostic(target_span));
                    }
                }
                Ty::Entity(None) | Ty::Param(_) | Ty::Infer(_) | Ty::Unknown => {}
                _ => {
                    self.error(
                        Code::E0818,
                        target_span,
                        "Meta::ops requires a quoted effect '<@Eff>' target",
                    );
                }
            },
            Intrinsic::ReflectFns => match target_ty {
                Ty::Entity(Some(QuotedEntity::Module(_)))
                | Ty::Entity(None)
                | Ty::Param(_)
                | Ty::Infer(_)
                | Ty::Unknown => {}
                Ty::Entity(Some(QuotedEntity::Def(ns_id)))
                    if matches!(
                        self.hir.definition(ns_id).kind,
                        DefinitionKind::Namespace(_)
                    ) => {}
                _ => {
                    self.error(
                        Code::E0818,
                        target_span,
                        "Meta::fns requires a quoted sub or module target",
                    );
                }
            },
            _ => {
                let _ = span;
            }
        }
    }

    fn is_nominal_record(&mut self, env: &Env, adt: &crate::Adt) -> bool {
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let ast = self.ast(file);
        if let lang_syntax::syntax::StmtKind::Type(decl) = &ast.stmt(stmt).value.kind {
            match &decl.definition {
                lang_syntax::syntax::TypeDefinition::Data(rep) => {
                    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
                    matches!(
                        ast.ty(peeled).value,
                        lang_syntax::syntax::Type::Record { .. }
                    )
                }
                lang_syntax::syntax::TypeDefinition::Function(
                    _,
                    lang_syntax::syntax::TypeFnReturn::Nominal,
                    _,
                ) => self
                    .representation(env, adt)
                    .is_some_and(|rep| matches!(rep.erased_base(), Ty::Record(..))),
                _ => false,
            }
        } else {
            false
        }
    }

    fn nominal_record_has_field(&mut self, env: &Env, adt: &crate::Adt, key: &str) -> bool {
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let ast = self.ast(file);
        if let lang_syntax::syntax::StmtKind::Type(decl) = &ast.stmt(stmt).value.kind {
            match &decl.definition {
                lang_syntax::syntax::TypeDefinition::Data(rep) => {
                    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
                    if let lang_syntax::syntax::Type::Record { fields, .. } = &ast.ty(peeled).value
                    {
                        return fields.iter().any(|field| field.name.value == key);
                    }
                }
                lang_syntax::syntax::TypeDefinition::Function(
                    _,
                    lang_syntax::syntax::TypeFnReturn::Nominal,
                    _,
                ) => {
                    if let Some(rep) = self.representation(env, adt)
                        && let Ty::Record(fields, _) = rep.erased_base()
                    {
                        return fields.contains_key(key);
                    }
                }
                _ => {}
            }
        }
        false
    }
}
