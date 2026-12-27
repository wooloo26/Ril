use std::collections::HashSet;

use lang_hir::DefinitionKind;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, ExprId, Mode};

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
        self.types.insert(path.span, ty.clone());
        self.nominal_constructor(env, ty, args, span)
    }

    #[inline(never)]
    pub(in crate::expr) fn dynamic_member(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        tag: ExprId,
        args: Option<&[Argument]>,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if !env.flags.shadow {
            self.staging.static_dynamic_members.insert(
                span,
                crate::staging::StaticDynamicMember {
                    caller: crate::env::StagingEnv::from_env(env),
                    path: path.clone(),
                    tag,
                },
            );
        }
        let mut tag_env = env.clone();
        tag_env.ctx.phase = Phase::MetaValue;
        self.expect(&mut tag_env, tag, &Ty::Str);
        let tag_eval = self.evaluate_static(&tag_env, tag);

        // Check if `path` refers to a `sub` or `module` namespace (for `Api::[name]`).
        let namespace_scope = match self.hir.resolve(path.span) {
            Some(lang_hir::Resolution::Module(scope)) => Some(scope),
            Some(lang_hir::Resolution::Definition(def_id)) => {
                match self.hir.definition(def_id).kind {
                    DefinitionKind::Namespace(scope) => Some(scope),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(target_scope) = namespace_scope {
            match tag_eval {
                Ok(crate::Value::Str(member_name)) => {
                    let found = self.hir.scope_entries(target_scope).into_iter().find_map(
                        |(name, res, vis)| {
                            if name == member_name {
                                res.definition().map(|id| (id, vis))
                            } else {
                                None
                            }
                        },
                    );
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
                        let member_ty = self.def_type(env, member_id, span, None, args.is_some());
                        if let Some(args) = args {
                            return self.call_resolved_dynamic(
                                env, member_id, &member_ty, args, expected, span,
                            );
                        }
                        return member_ty;
                    }
                    self.error(Code::E0202, span, format!("unknown member '{member_name}'"));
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
            self.constructor_type(env, path, expected)
        };
        let norm_target = self.normalize(&target_ty);
        self.types.insert(path.span, norm_target.clone());

        let tag_str = match tag_eval {
            Ok(crate::Value::Str(s)) => Some(s),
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
        if !self.is_fully_accessible_in(adt, env.effective_scope()) {
            self.error(Code::E0308, span, "sum variants are sealed");
            return Ty::Unknown;
        }
        let variants = self.sum_variants(adt);
        let Some(payloads) = variants.get(&tag_str) else {
            self.error(Code::E0336, span, format!("unknown sum variant {tag_str}"));
            return Ty::Unknown;
        };
        if !env.flags.shadow {
            self.staging.concrete_dynamic_tags.insert(span, tag_str);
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
                        self.expect(env, single.value, one);
                    }
                    many => {
                        let tuple_ty = Ty::Tuple(many.iter().cloned().map(Member::plain).collect());
                        self.expect(env, single.value, &tuple_ty);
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
                        self.expect(env, arg.value, payload_ty);
                    }
                }
            }
        }
        norm_target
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
                        self.verify_refinement_pred_on_expr(
                            env,
                            arg.value,
                            pred,
                            span,
                            "constructed value does not satisfy refined type",
                            Code::E0323,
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
        let has_invariants = self.has_type_invariants(adt.definition)
            || rep
                .as_ref()
                .is_some_and(|r| matches!(self.normalize(r), Ty::Refined(..) | Ty::Literal(_)));
        if has_invariants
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
        let is_let_target = self.is_let_type_ty(env, &ty);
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
            let record_mode_ok = if is_let_target {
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
                self.types.insert(arg_node.span, inner_ty);
            } else {
                let rep_ty = Ty::Record(required, open);
                self.expect(env, arg.value, &rep_ty);
            }
            if has_invariants && !env.flags.shadow {
                self.verify_type_invariants(
                    env,
                    adt,
                    crate::proofs::ProofArgVal::Expr(arg.value),
                    span,
                );
            }
            return ty;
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
            let tuple_mode_ok = if is_let_target {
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
            if has_invariants && !env.flags.shadow {
                self.verify_type_invariants(
                    env,
                    adt,
                    crate::proofs::ProofArgVal::Expr(arg.value),
                    span,
                );
            }
            return ty;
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
            let allowed_mode = if single && !is_let_target {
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
                let is_let_arg = self.is_let_type_ty(env, &arg_ty);
                if arg.mode == Mode::New {
                    if is_let_arg {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "let type argument does not use new mode",
                        );
                    }
                } else if is_no_borrow {
                    self.error(
                        Code::E0401,
                        arg_span,
                        "non-borrowable linear type cannot carry live authority",
                    );
                } else if is_user_linear && arg.mode == Mode::Shared {
                    self.error(
                        Code::E0401,
                        arg_span,
                        "linear type cannot carry shared ^mut authority",
                    );
                } else if !is_user_linear && self.is_value_ty(env, &arg_ty) {
                    self.error(
                        Code::E0401,
                        arg_span,
                        "value-type argument cannot carry live authority",
                    );
                } else if matches!(arg.mode, Mode::Mut | Mode::Shared) && is_let_arg {
                    self.error(
                        Code::E0401,
                        arg_span,
                        "let type argument cannot carry mutable or shared ^mut authority",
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
            self.verify_type_invariants(env, adt, subject, span);
        }
        ty
    }

    pub(crate) fn constructor_type(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        expected: Option<&Ty>,
    ) -> Ty {
        if let Some(exp) = expected
            && path
                .segments
                .last()
                .is_some_and(|segment| segment.arguments.is_empty())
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
                && (resolved == adt.definition
                    || self.hir.type_where_owner(adt.definition) == Some(resolved))
            {
                return norm_exp;
            }
        }
        self.named_type(env, path)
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
        self.expect(env, argument.value, &tuple);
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
            let ty = self.expr(env, arg.value, elem_expected.map(|m| &m.ty));
            if !env.flags.shadow
                && let Some(m) = elem_expected
                && matches!(self.normalize(&m.ty), Ty::Refined(..) | Ty::Literal(_))
            {
                self.verify_ty_refinements(
                    env,
                    arg.value,
                    &m.ty,
                    arg_span,
                    "tuple element does not satisfy refined type",
                );
            }
            members.push(Member::plain(ty));
        }
        let tuple = Ty::Tuple(members);
        self.require(env, span, &tuple, &parameter.ty);
        self.packed_tuple_payloads.insert(span);
        true
    }

    #[inline(never)]
    pub(super) fn check_tier2_reflect_call(
        &mut self,
        env: &mut Env,
        intrinsic: lang_hir::Intrinsic,
        args: &[Argument],
        span: Span,
    ) -> Ty {
        use lang_hir::Intrinsic;
        let expected_arity = match intrinsic {
            Intrinsic::ReflectEffOps | Intrinsic::ReflectSubFnNames => 1,
            Intrinsic::ReflectFnAttrs => 2,
            Intrinsic::ReflectEffOpAttrs | Intrinsic::ReflectSubFnAttrs => 3,
            _ => 0,
        };
        if args.len() != expected_arity {
            self.error(Code::E0314, span, "wrong number of arguments");
            return Ty::Unknown;
        }
        let Some(target_arg) = args.first() else {
            return Ty::Unknown;
        };
        let target_span = self.ast(env.ctx.file).expr(target_arg.value).span;
        let target_res = match &self.ast(env.ctx.file).expr(target_arg.value).value {
            Expr::Path(path) => self.hir.resolve(path.span),
            _ => None,
        };
        match intrinsic {
            Intrinsic::ReflectFnAttrs => {
                if !target_res
                    .and_then(lang_hir::Resolution::definition)
                    .is_some_and(|id| self.hir.definition(id).kind == DefinitionKind::Function)
                {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::fn_attrs requires a named function target",
                    );
                }
                let Some(attr_arg) = args.get(1) else {
                    return Ty::Unknown;
                };
                let attr_ty = self.expr(env, attr_arg.value, None);
                let elem = match self.normalize(&attr_ty) {
                    Ty::TypeValue(Some(inner)) => *inner,
                    _ => {
                        self.error(
                            Code::E0301,
                            self.ast(env.ctx.file).expr(attr_arg.value).span,
                            "Meta::fn_attrs requires a quoted attribute type <Attr>",
                        );
                        Ty::Unknown
                    }
                };
                Ty::Array(Box::new(Member::plain(elem)))
            }
            Intrinsic::ReflectEffOps => {
                let target_path = match &self.ast(env.ctx.file).expr(target_arg.value).value {
                    Expr::Path(path) => Some(path.clone()),
                    _ => None,
                };
                if let Some(path) = target_path
                    && target_res
                        .and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(
                                self.hir.definition(id).kind,
                                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                            )
                        })
                {
                    let _ = self.expand_effect_target_leaves(env, &path, target_span, false);
                } else {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::eff_ops requires a declared effect or effect alias target",
                    );
                }
                Ty::Array(Box::new(Member::plain(Ty::Str)))
            }
            Intrinsic::ReflectEffOpAttrs => {
                let target_path = match &self.ast(env.ctx.file).expr(target_arg.value).value {
                    Expr::Path(path) => Some(path.clone()),
                    _ => None,
                };
                if let Some(path) = target_path
                    && target_res
                        .and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(
                                self.hir.definition(id).kind,
                                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                            )
                        })
                {
                    let _ = self.expand_effect_target_leaves(env, &path, target_span, false);
                } else {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::eff_op_attrs requires a declared effect or effect alias target",
                    );
                }
                let (Some(op_arg), Some(attr_arg)) = (args.get(1), args.get(2)) else {
                    return Ty::Unknown;
                };
                self.expect(env, op_arg.value, &Ty::Str);
                let attr_ty = self.expr(env, attr_arg.value, None);
                let elem = match self.normalize(&attr_ty) {
                    Ty::TypeValue(Some(inner)) => *inner,
                    _ => {
                        self.error(
                            Code::E0301,
                            self.ast(env.ctx.file).expr(attr_arg.value).span,
                            "Meta::eff_op_attrs requires a quoted attribute type <Attr>",
                        );
                        Ty::Unknown
                    }
                };
                Ty::Array(Box::new(Member::plain(elem)))
            }
            Intrinsic::ReflectSubFnNames => {
                let valid_ns = matches!(target_res, Some(lang_hir::Resolution::Module(_)))
                    || target_res
                        .and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(self.hir.definition(id).kind, DefinitionKind::Namespace(_))
                        });
                if !valid_ns {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::sub_fn_names requires a sub or module namespace target",
                    );
                }
                Ty::Array(Box::new(Member::plain(Ty::Str)))
            }
            Intrinsic::ReflectSubFnAttrs => {
                let valid_ns = matches!(target_res, Some(lang_hir::Resolution::Module(_)))
                    || target_res
                        .and_then(lang_hir::Resolution::definition)
                        .is_some_and(|id| {
                            matches!(self.hir.definition(id).kind, DefinitionKind::Namespace(_))
                        });
                if !valid_ns {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::sub_fn_attrs requires a sub or module namespace target",
                    );
                }
                let (Some(name_arg), Some(attr_arg)) = (args.get(1), args.get(2)) else {
                    return Ty::Unknown;
                };
                self.expect(env, name_arg.value, &Ty::Str);
                let attr_ty = self.expr(env, attr_arg.value, None);
                let elem = match self.normalize(&attr_ty) {
                    Ty::TypeValue(Some(inner)) => *inner,
                    _ => {
                        self.error(
                            Code::E0301,
                            self.ast(env.ctx.file).expr(attr_arg.value).span,
                            "Meta::sub_fn_attrs requires a quoted attribute type <Attr>",
                        );
                        Ty::Unknown
                    }
                };
                Ty::Array(Box::new(Member::plain(elem)))
            }
            _ => Ty::Unknown,
        }
    }
}
