use std::{
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, StdType};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, Mode};

use crate::{
    Adt, AdtKind, Callable, GenericValue, Member, Parameter, Ty, Value,
    check::{Checker, Env, Phase, substitute, unknown_callable},
};

#[derive(Default)]
struct CloneProof {
    active: Vec<Arc<Adt>>,
    visited: HashSet<DefinitionId>,
    unresolved: bool,
}

impl Checker<'_> {
    pub(crate) fn primitive_type(
        &mut self,
        _env: &Env,
        name: &str,
        span: Span,
        callee: bool,
    ) -> Ty {
        match name {
            "bool" | "int" | "f64" | "str" | "bytes" | "never" | "Type" | "Set" | "Derived"
                if !callee =>
            {
                self.error(Code::E0319, span, "type value requires angle quotation");
                Ty::Unknown
            }
            _ => Ty::Unknown,
        }
    }

    fn check_derive_root(&mut self, env: &Env, ty: &Ty, span: Span, inline_closure: bool) {
        let mut ty = self.normalize(ty);
        if self.is_must_consume_ty(env, &ty) {
            self.error(
                Code::E0536,
                span,
                "derive cannot operate on a must-consume type",
            );
            return;
        }
        if self.is_value_ty(env, &ty) {
            self.error(
                Code::E0536,
                span,
                "derive requires a shared-object snapshot",
            );
            return;
        }
        if self.is_shared_object_ty(env, &ty) == Some(false) {
            self.error(
                Code::E0536,
                span,
                "derive requires a shared-object snapshot",
            );
            return;
        }
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &ty {
            if self.has_type_invariants(adt.definition) {
                let can_recheck = inline_closure
                    && self.is_fully_accessible_in(adt, env.ctx.scope)
                    && self.representation(env, adt).is_some();
                if !can_recheck {
                    self.error(
                        Code::E0536,
                        span,
                        "derive cannot mutate a type with a static invariant unless using an inline closure with accessible representation",
                    );
                    return;
                }
            }
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            let Some(representation) = self.representation(env, adt) else {
                break;
            };
            ty = self.normalize(&representation);
        }
        if ty.is_sigma_record() && !inline_closure {
            self.error(
                Code::E0536,
                span,
                "derive cannot mutate a dependent record unless using an inline closure",
            );
            return;
        }
        if ty.is_primitive_value() || matches!(ty, Ty::Callable(_) | Ty::Draft(_)) {
            self.error(
                Code::E0536,
                span,
                "derive requires a shared-object snapshot",
            );
        }
    }

    pub(crate) fn check_clone(&mut self, env: &Env, ty: &Ty, span: Span, can_defer: bool) {
        let mut proof = CloneProof::default();
        if self.nonclonable(env, ty, true, &mut proof) || proof.unresolved && !can_defer {
            self.error(Code::E0301, span, "clone requires a clonable shared object");
        } else if proof.unresolved {
            self.pending_clone_checks
                .push((env.clone(), ty.clone(), span));
        }
    }

    fn nonclonable(&mut self, env: &Env, ty: &Ty, root: bool, proof: &mut CloneProof) -> bool {
        let ty = self.normalize(ty);
        if root
            && (ty.is_primitive_value()
                || matches!(ty, Ty::Callable(_))
                || self.is_value_ty(env, &ty)
                || self.is_let_type_ty(env, &ty))
        {
            return true;
        }
        match ty {
            Ty::Draft(_) | Ty::TypeValue(_) => true,
            Ty::Callable(c) if c.is_ctl => true,
            Ty::Param(id) => {
                // A type match can select one type from the declared domain.
                if let Some(GenericValue::Type(ty)) = env.generics.values.get(&id)
                    && *ty != Ty::Param(id)
                {
                    return self.nonclonable(env, ty, root, proof);
                }
                env.generics.domains.get(&id).is_none_or(|domain| {
                    domain
                        .iter()
                        .any(|ty| self.nonclonable(env, ty, root, proof))
                })
            }
            Ty::Projection(..) => true,
            Ty::Infer(_) => {
                proof.unresolved = true;
                false
            }
            Ty::Adt(adt) => {
                if adt.is_linear {
                    return true;
                }
                if !root && adt.arguments.is_empty() && !proof.visited.insert(adt.definition) {
                    return false;
                }
                if proof
                    .active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !crate::nested_type_argument(outer, &adt))
                {
                    return false;
                }
                proof.active.push(Arc::clone(&adt));
                let invalid = match adt.kind {
                    AdtKind::Sum => {
                        let variants = self.sum_variants(&adt);
                        if variants.is_empty()
                            && let Some(meta) = self.imported.type_meta.get(&adt.definition)
                        {
                            !meta.clonable
                        } else {
                            variants
                                .values()
                                .flatten()
                                .any(|ty| self.nonclonable(env, ty, false, proof))
                        }
                    }
                    AdtKind::Nominal => {
                        if let Some(ty) = self.representation(env, &adt) {
                            self.nonclonable(env, &ty, root, proof)
                        } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                            let root_bad = root
                                && matches!(
                                    meta.shared_object,
                                    Some(crate::SharedObjectKind::Value)
                                );
                            root_bad || !meta.clonable
                        } else {
                            false
                        }
                    }
                };
                proof.active.pop();
                invalid
            }
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.nonclonable(env, &item.ty, false, proof)),
            Ty::Record(_, true) => true,
            Ty::Record(fields, false) => fields
                .values()
                .any(|field| self.nonclonable(env, &field.ty, false, proof)),
            Ty::Array(item) => self.nonclonable(env, &item.ty, false, proof),
            Ty::Map(key, item) => {
                self.nonclonable(env, &key, false, proof)
                    || self.nonclonable(env, &item.ty, false, proof)
            }
            _ => false,
        }
    }

    pub(super) fn primitive_call(
        &mut self,
        env: &mut Env,
        intrinsic: Option<Intrinsic>,
        name: &str,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if intrinsic == Some(Intrinsic::MetaDispatch) {
            return self.check_meta_dispatch(env, args, expected, span);
        }
        if intrinsic == Some(Intrinsic::Derive)
            && let [base_arg, update] = args
        {
            let base = self.expr(env, base_arg.value, expected);
            let is_inline_closure = matches!(
                self.ast(env.ctx.file).expr(update.value).value,
                syntax::Expr::Closure { .. }
            );
            self.check_derive_root(env, &base, span, is_inline_closure);
            let callback = Ty::Callable(Arc::new(Callable {
                parameters: vec![Parameter {
                    label: None,
                    mode: Mode::Mut,
                    ty: Ty::Draft(Box::new(base.clone())),
                    optional: false,
                    is_meta: false,
                }],
                result: Ty::Unit,
                result_mode: Mode::Infer,
                open_state: true,
                direct_open_effects: true,
                ..unknown_callable()
            }));
            let mut cb_env = env.clone();
            if let syntax::Expr::Closure { params, .. } =
                &self.ast(env.ctx.file).expr(update.value).value
                && let Some(first_param) = params.first()
                && let Some(param_name) = &first_param.name
                && let Some(draft_id) = self.resolve(param_name.span)
            {
                let mut dbm = cb_env.flow.refinements.dbm.clone();
                let target = crate::dbm::Atom::Len(crate::dbm::Place::local(draft_id));
                self.constrain_len_expr(env.dbm_ctx(), &mut dbm, &target, base_arg.value);
                cb_env.flow.refinements.dbm = dbm;
                self.seed_type_invariants(&mut cb_env, &crate::dbm::Place::local(draft_id), &base);
            }
            let actual_cb = if env.ctx.phase == Phase::MetaValue
                && let syntax::Expr::Path(path) = &self.ast(env.ctx.file).expr(update.value).value
                && let Some(fn_id) = self.resolve(path.span)
                && self.hir.definition(fn_id).kind == DefinitionKind::Function
                && self.is_meta_fn(fn_id)
                && !self
                    .declare_function(fn_id)
                    .parameters
                    .iter()
                    .any(|p| p.is_meta)
            {
                let path = path.clone();
                let update_span = self.ast(env.ctx.file).expr(update.value).span;
                let fn_ty = self.path_expr(&mut cb_env, &path, Some(&callback), true);
                let fn_ty = if let Some(seg) = path.segments.last()
                    && !seg.arguments.is_empty()
                {
                    let generic =
                        self.call_argument_types(&mut cb_env, fn_id, &seg.arguments, path.span);
                    substitute(&fn_ty, &generic)
                } else {
                    fn_ty
                };
                self.types.insert(update_span, fn_ty.clone());
                self.require(&cb_env, update_span, &fn_ty, &callback);
                fn_ty
            } else {
                self.expect(&mut cb_env, update.value, &callback)
            };
            self.invalidate_live(
                env,
                Code::E0533,
                span,
                crate::NarrowDropCause::OpenStateCall,
            );
            if !env.flags.shadow {
                env.merge_effects_from(&cb_env);
                self.collect_open_callback_effects_seen(env, &callback, &actual_cb);
            }
            return base;
        }
        let context_arg = if intrinsic == Some(Intrinsic::Clone) {
            expected
        } else {
            None
        };
        let mut types = Vec::new();
        for arg in args {
            types.push(self.expr(env, arg.value, context_arg));
        }
        let first = types.first().cloned().unwrap_or(Ty::Unknown);
        let arity = match intrinsic {
            Some(
                Intrinsic::Len
                | Intrinsic::Clone
                | Intrinsic::Fields
                | Intrinsic::RecoverPanic
                | Intrinsic::UnwindCtl,
            ) => Some(1..=1),
            Some(Intrinsic::Derive) => Some(2..=2),
            _ => None,
        };
        if arity.is_some_and(|range| !range.contains(&args.len())) {
            self.error(
                Code::E0314,
                span,
                format!("invalid argument count for {name}"),
            );
        }
        match intrinsic {
            Some(Intrinsic::Len) => {
                if let Some(arg) = args.first()
                    && arg.mode != Mode::Plain
                {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    if self.is_value_ty(env, &first) {
                        self.error(
                            Code::E0401,
                            arg_span,
                            "value-type argument cannot carry live authority",
                        );
                    } else if arg.mode != Mode::Ref {
                        self.error(Code::E0406, arg_span, "len accepts plain or ref access");
                    }
                }
                let len_target = match first.erased_base() {
                    Ty::Draft(inner) => inner.erased_base(),
                    other => other,
                };
                if !matches!(
                    &len_target,
                    Ty::Str | Ty::Bytes | Ty::Array(_) | Ty::Map(..) | Ty::Unknown | Ty::Param(_)
                ) && !len_target.is_set(self.hir)
                {
                    self.error(
                        Code::E0301,
                        span,
                        "len requires text, bytes, or a collection",
                    );
                }
                Ty::Int
            }
            Some(Intrinsic::Clone) => {
                self.check_clone(env, &first, span, true);
                first
            }
            Some(Intrinsic::UnwindCtl) => {
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    if arg.mode != Mode::Plain {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "Ctl::unwind takes a plain ctl(...) continuation without an access mode",
                        );
                    }
                    let norm = self.normalize(&first);
                    if !matches!(&norm, Ty::Callable(c) if c.is_ctl)
                        && !matches!(norm, Ty::Unknown | Ty::Infer(_))
                    {
                        self.error(
                            Code::E0301,
                            arg_span,
                            "Ctl::unwind requires a ctl(...) continuation",
                        );
                    }
                }
                Ty::Unit
            }
            Some(Intrinsic::Derive) => first,
            Some(Intrinsic::RecoverPanic) => match self.normalize(&first) {
                Ty::Callable(call) if call.parameters.is_empty() => {
                    if args.first().is_some_and(|arg| {
                        !matches!(
                            self.ast(env.ctx.file).expr(arg.value).value,
                            Expr::Closure { .. }
                        )
                    }) && (call.open_effects
                        || call.direct_open_effects
                        || !call.effects.is_empty()
                        || !call.effect_vars.is_empty())
                    {
                        self.error(
                            Code::E0608,
                            span,
                            "panic action requires a closed empty effect set",
                        );
                    }
                    self.make_result(
                        call.result.clone(),
                        self.std_adt(StdType::PanicError, Vec::new()),
                    )
                }
                Ty::Callable(_) => {
                    self.error(
                        Code::E0314,
                        span,
                        "Panic::recover action must take zero arguments",
                    );
                    Ty::Unknown
                }
                Ty::Unknown | Ty::Infer(_) | Ty::Never => Ty::Unknown,
                _ => {
                    self.error(
                        Code::E0338,
                        span,
                        "Panic::recover requires a zero-argument callable",
                    );
                    Ty::Unknown
                }
            },
            _ => Ty::Unknown,
        }
    }

    pub(crate) fn bind_dispatch_param(
        &mut self,
        env: &mut Env,
        param: &syntax::Parameter,
        ty: &Ty,
        static_val: Option<&Value>,
    ) {
        if let Some(pat) = param.pattern {
            self.pattern(env, pat, ty);
            if let Some(val) = static_val {
                self.map_static_bindings(env, pat, val);
            }
            if param.is_meta {
                let mut ids = Vec::new();
                self.collect_pattern_defs(env, pat, &mut ids);
                for id in ids {
                    self.staging.meta_parameters.insert(id);
                }
            }
        } else if let Some(name) = &param.name {
            self.define_name(name, ty.clone());
            if let Some(id) = self.resolve(name.span) {
                if param.is_meta {
                    self.staging.meta_parameters.insert(id);
                }
                if let Some(val) = static_val {
                    env.generics_mut()
                        .values
                        .insert(id, GenericValue::Data(val.clone()));
                }
            }
        }
    }

    #[inline(never)]
    fn check_meta_dispatch(
        &mut self,
        env: &mut Env,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let [value_arg, handler_arg] = args else {
            self.error(
                Code::E0314,
                span,
                "Meta::dispatch requires 2 arguments: (value, \\meta c, payload -> ...)",
            );
            for arg in args {
                self.expr(env, arg.value, None);
            }
            return Ty::Unknown;
        };
        if value_arg.mode != Mode::Plain {
            let arg_span = self.ast(env.ctx.file).expr(value_arg.value).span;
            self.error(
                Code::E0406,
                arg_span,
                "Meta::dispatch requires a plain sum value without an access mode",
            );
        }
        let val_ty = self.expr(env, value_arg.value, None);
        let norm = self.normalize(&val_ty).erased_base();
        let concrete_cases = match &norm {
            Ty::Adt(adt) => {
                if adt.kind != AdtKind::Sum {
                    self.error(Code::E0301, span, "Meta::dispatch requires a sum type");
                    return Ty::Unknown;
                }
                if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                    self.error(Code::E0308, span, "type representation is sealed");
                    return Ty::Unknown;
                }
                Some(self.sum_variants(adt))
            }
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => None,
            _ => {
                self.error(Code::E0301, span, "Meta::dispatch requires a sum type");
                return Ty::Unknown;
            }
        };

        let handler_span = self.ast(env.ctx.file).expr(handler_arg.value).span;
        let (params, body) = match &self.ast(env.ctx.file).expr(handler_arg.value).value {
            Expr::Closure { params, body, .. } => (params.clone(), *body),
            _ => {
                self.error(
                    Code::E0301,
                    handler_span,
                    "Meta::dispatch requires an inline closure handler '\\meta c, payload -> ...'",
                );
                let _ = self.expr(env, handler_arg.value, None);
                return Ty::Unknown;
            }
        };
        let [case_param, payload_param] = params.as_slice() else {
            self.error(
                Code::E0314,
                handler_span,
                "Meta::dispatch handler must take 2 parameters: (\\meta c, payload -> ...)",
            );
            return Ty::Unknown;
        };
        if !case_param.is_meta {
            self.error(
                Code::E0301,
                handler_span,
                "first Meta::dispatch handler parameter must be 'meta'",
            );
        }
        if payload_param.is_meta {
            self.error(
                Code::E0301,
                handler_span,
                "second Meta::dispatch handler parameter cannot be 'meta'",
            );
        }
        if payload_param.mode != Mode::Plain {
            self.error(
                Code::E0406,
                handler_span,
                "Meta::dispatch payload parameter cannot carry an access mode",
            );
        }

        if !env.flags.shadow {
            self.staging.static_sum_dispatches.insert(
                span,
                crate::staging::StaticSumDispatch {
                    caller: crate::env::StagingEnv::from_env(env),
                    subject: value_arg.value,
                    case_param: case_param.clone(),
                    payload_param: payload_param.clone(),
                    body,
                },
            );
        }

        let case_ty = Ty::Record(
            BTreeMap::from([
                ("arity".into(), Member::plain(Ty::Int)),
                ("tag".into(), Member::plain(Ty::Str)),
            ]),
            false,
        );
        if let Some(explicit_case_ty) = case_param.ty {
            let annotated = self.type_expr(env, explicit_case_ty);
            self.require(env, handler_span, &case_ty, &annotated);
        }

        let mut linear_payload_ty: Option<Ty> = None;
        let result = if let Some(cases) = concrete_cases {
            if !env.flags.shadow {
                self.staging.concrete_sum_dispatches.insert(
                    span,
                    cases.iter().map(|(t, ps)| (t.clone(), ps.len())).collect(),
                );
            }
            let mut joined = Ty::Never;
            let body_span = self.ast(env.ctx.file).expr(body).span;
            for (tag, payloads) in cases {
                let mut local = env.clone();
                local.fn_ctx_mut().expected_return = expected.cloned();
                local.fn_ctx_mut().inferred_return = if expected.is_none() {
                    Some(self.implicit_exits.len())
                } else {
                    None
                };
                if local.fn_ctx.inferred_return.is_some() {
                    self.implicit_exits.push(Default::default());
                }
                local.fn_ctx_mut().current_fn = None;
                local.fn_ctx_mut().return_scope = Some(body_span);
                local.frame.recur_frame = None;
                local.flags.checking_fn_tail = false;
                local.frame.active_defers.clear();
                local.fn_ctx_mut().return_proofs.clear();
                local.fn_ctx_mut().exit_where_proofs.clear();

                let case_val = Value::Record(BTreeMap::from([
                    ("arity".into(), Value::Int(payloads.len().into())),
                    ("tag".into(), Value::Str(tag)),
                ]));
                let payload_ty = match payloads.as_slice() {
                    [] => Ty::Unit,
                    [one] => one.clone(),
                    many => Ty::Tuple(many.iter().cloned().map(Member::plain).collect()),
                };
                if linear_payload_ty.is_none() && self.is_must_consume_ty(&local, &payload_ty) {
                    linear_payload_ty = Some(payload_ty.clone());
                }
                self.bind_dispatch_param(&mut local, case_param, &case_ty, Some(&case_val));
                if let Some(explicit_payload_ty) = payload_param.ty {
                    let annotated = self.type_expr(&mut local, explicit_payload_ty);
                    self.require(&local, handler_span, &payload_ty, &annotated);
                }
                self.bind_dispatch_param(&mut local, payload_param, &payload_ty, None);
                let arm_body_ty = self.expr(&mut local, body, expected);
                let mut arm_ty = arm_body_ty;
                if let Some(exit_idx) = local.fn_ctx.inferred_return
                    && let Some(returns) = self
                        .implicit_exits
                        .get(exit_idx)
                        .map(|exits| exits.returns.clone())
                {
                    for (at, ret_ty) in returns {
                        arm_ty = self.join(&local, at, arm_ty, ret_ty);
                    }
                }
                env.merge_effects_from(&local);
                joined = self.join(env, span, joined, arm_ty);
            }
            joined
        } else {
            let mut local = env.clone();
            local.fn_ctx_mut().expected_return = expected.cloned();
            local.fn_ctx_mut().inferred_return = if expected.is_none() {
                Some(self.implicit_exits.len())
            } else {
                None
            };
            if local.fn_ctx.inferred_return.is_some() {
                self.implicit_exits.push(Default::default());
            }
            local.fn_ctx_mut().current_fn = None;
            local.fn_ctx_mut().return_scope = Some(self.ast(env.ctx.file).expr(body).span);
            local.frame.recur_frame = None;
            local.flags.checking_fn_tail = false;
            local.frame.active_defers.clear();
            local.fn_ctx_mut().return_proofs.clear();
            local.fn_ctx_mut().exit_where_proofs.clear();

            self.bind_dispatch_param(&mut local, case_param, &case_ty, None);
            let payload_ty = if let Some(explicit_payload_ty) = payload_param.ty {
                self.type_expr(&mut local, explicit_payload_ty)
            } else {
                Ty::Unknown
            };
            self.bind_dispatch_param(&mut local, payload_param, &payload_ty, None);
            let mut arm_ty = self.expr(&mut local, body, expected);
            if let Some(exit_idx) = local.fn_ctx.inferred_return
                && let Some(returns) = self
                    .implicit_exits
                    .get(exit_idx)
                    .map(|exits| exits.returns.clone())
            {
                for (at, ret_ty) in returns {
                    arm_ty = self.join(&local, at, arm_ty, ret_ty);
                }
            }
            env.merge_effects_from(&local);
            arm_ty
        };

        // Ensure payload param span reflects linear status if any concrete case has a linear payload.
        if let Some(lin_ty) = linear_payload_ty {
            if let Some(name) = &payload_param.name {
                self.define_name(name, lin_ty.clone());
            }
            if let Some(pat) = payload_param.pattern {
                self.types
                    .insert(self.ast(env.ctx.file).pattern(pat).span, lin_ty);
            }
        }

        let synthetic_cb = Ty::Callable(Arc::new(Callable {
            parameters: vec![
                Parameter {
                    label: None,
                    mode: Mode::Plain,
                    ty: case_ty,
                    optional: false,
                    is_meta: true,
                },
                Parameter {
                    label: None,
                    mode: Mode::Plain,
                    ty: Ty::Unknown,
                    optional: false,
                    is_meta: false,
                },
            ],
            result: result.clone(),
            result_mode: Mode::Plain,
            open_state: false,
            open_effects: false,
            ..unknown_callable()
        }));
        self.types.insert(handler_span, synthetic_cb);
        result
    }
}
