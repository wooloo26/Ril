use std::{
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, Intrinsic, StdType};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, Mode};

use crate::{
    Adt, AdtKind, Callable, GenericValue, Member, Parameter, Ty, Value,
    check::{Checker, Env, unknown_callable},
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
            "bool" | "int" | "f64" | "str" | "bytes" | "never" | "Type" | "Set" if !callee => {
                self.error(Code::E0319, span, "type value requires angle quotation");
                Ty::Unknown
            }
            _ => Ty::Unknown,
        }
    }

    pub(crate) fn check_derive_expr(
        &mut self,
        env: &mut Env,
        base: syntax::ExprId,
        draft: &syntax::Name,
        body: syntax::ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let base_ty = self.expr(env, base, expected);
        self.check_derive_root(env, &base_ty, span);
        let prev_defers = env.frame.active_defers.len();
        let prev_drafts = env.fn_ctx.draft_params.len();
        let mut body_env = env.clone();
        let draft_id = if draft.value != "_" {
            self.hir.def_by_name_span(draft.span)
        } else {
            None
        };
        if let Some(id) = draft_id {
            self.bindings.insert(id, base_ty.clone());
            self.types.insert(draft.span, base_ty.clone());
            self.locals.live.insert(id);
            self.locals.live_mode_defs.insert(id);
            self.locals.exclusive_mut_locals.insert(id);
            if !self.locals.captured_locals.contains(&id) {
                self.locals.confined_locals.insert(id);
            }
            let mut dbm = body_env.flow.refinements.dbm.clone();
            let target = crate::solver::Atom::Len(crate::solver::Place::local(id));
            self.constrain_len_expr(env.dbm_ctx(), &mut dbm, &target, base);
            body_env.flow.refinements.dbm = dbm;
            self.seed_type_invariants(&mut body_env, &crate::solver::Place::local(id), &base_ty);
            body_env
                .fn_ctx_mut()
                .draft_params
                .push((id, base_ty.clone()));
        }
        let body_ty = self.expr(&mut body_env, body, Some(&Ty::Unit));
        let body_span = self.ast(env.ctx.file).expr(body).span;
        if self.normalize(&body_ty) != Ty::Never {
            self.require(&body_env, body_span, &body_ty, &Ty::Unit);
        }
        if !body_env.flags.shadow && !body_env.flow.refinements.dbm.unsat {
            if let Some(inner_defers) = body_env.frame.active_defers.get(prev_defers..) {
                let inner_defers: Vec<_> = inner_defers.to_vec();
                for defer_expr in inner_defers.into_iter().rev() {
                    self.invalidate_loop_mutations(&mut body_env, defer_expr);
                }
            }
            if let Some(added) = body_env.fn_ctx.draft_params.get(prev_drafts..) {
                let added: Vec<_> = added.to_vec();
                self.verify_draft_param_invariants(&mut body_env, &added, body_span);
            }
        }
        body_env.frame.active_defers.truncate(prev_defers);
        body_env.fn_ctx_mut().draft_params.truncate(prev_drafts);
        if !env.flags.shadow {
            env.merge_effects_from(&body_env);
        }
        // A `derive` block is not a closure, so it may directly mutate outer `let mut` locals
        // in `confined_locals`; apply loop-mutation invalidation on `body` before live invalidation.
        self.invalidate_loop_mutations(env, body);
        self.invalidate_live(
            env,
            Code::E0533,
            span,
            crate::NarrowDropCause::OpenStateCall,
        );
        base_ty
    }

    pub(crate) fn active_draft_ty(&self, env: &Env, expr: syntax::ExprId) -> Option<Ty> {
        if env.fn_ctx.draft_params.is_empty() {
            return None;
        }
        let ast = self.ast(env.ctx.file);
        let Expr::Path(path) = &ast.expr(expr).value else {
            return None;
        };
        let id = self.resolve(path.span)?;
        env.fn_ctx
            .draft_params
            .iter()
            .rev()
            .find(|(d, _)| *d == id)
            .map(|(_, ty)| ty.clone())
    }

    fn check_derive_root(&mut self, env: &Env, ty: &Ty, span: Span) {
        let mut ty = self.normalize(ty);
        if self.contains_opaque_ty(env, &ty, &mut HashSet::new()) {
            self.error(
                Code::E0536,
                span,
                "derive cannot operate on a type containing an opaque handle",
            );
            return;
        }
        if self.is_must_consume_ty(env, &ty) {
            self.error(
                Code::E0536,
                span,
                "derive cannot operate on a must-consume type",
            );
            return;
        }
        if self.is_composite_ty(env, &ty) == Some(false) {
            self.error(Code::E0536, span, "derive requires a composite snapshot");
            return;
        }
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &ty {
            if self.has_type_invariants(adt.definition) {
                let can_recheck = self.is_fully_accessible_in(adt, env.ctx.scope)
                    && self.representation(env, adt).is_some();
                if !can_recheck {
                    self.error(
                        Code::E0536,
                        span,
                        "derive cannot mutate a sealed type with a static invariant",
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
        if ty.is_primitive_value() || matches!(ty, Ty::Callable(_)) {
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
        if root && (matches!(ty, Ty::Callable(_)) || self.is_non_writable_ty(env, &ty)) {
            return true;
        }
        match ty {
            Ty::TypeValue(_) | Ty::Entity(_) => true,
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
                if adt.is_linear || self.is_opaque_def(adt.definition) {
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
                            let root_bad =
                                root && matches!(meta.writable, Some(crate::WritableKind::No));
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
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    let ref_param = crate::Parameter {
                        label: None,
                        mode: Mode::Ref,
                        ty: first.clone(),
                        optional: false,
                        is_meta: false,
                    };
                    self.check_call_arg_mode(env, arg, &ref_param, arg_span);
                }
                let len_target = first.erased_base();
                let is_sys_buf = matches!(
                    &len_target,
                    Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition)
                );
                if !matches!(
                    &len_target,
                    Ty::Str | Ty::Bytes | Ty::Array(_) | Ty::Map(..) | Ty::Unknown | Ty::Param(_)
                ) && !len_target.is_set(self.hir)
                    && !is_sys_buf
                {
                    self.error(
                        Code::E0301,
                        span,
                        "len requires text, bytes, a collection, or a Sys::Buffer",
                    );
                }
                Ty::Int
            }
            Some(Intrinsic::Clone) => {
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    let ref_param = crate::Parameter {
                        label: None,
                        mode: Mode::Ref,
                        ty: first.clone(),
                        optional: false,
                        is_meta: false,
                    };
                    self.check_call_arg_mode(env, arg, &ref_param, arg_span);
                }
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
                            "Ctl::unwind takes a plain Ctl<...> continuation without an access mode",
                        );
                    }
                    let norm = self.normalize(&first);
                    if !matches!(&norm, Ty::Adt(adt) if self.hir.is_ctl_type(adt.definition))
                        && !matches!(norm, Ty::Unknown | Ty::Infer(_))
                    {
                        self.error(
                            Code::E0301,
                            arg_span,
                            "Ctl::unwind requires a Ctl<fn(...) -> ...> continuation",
                        );
                    }
                }
                self.invalidate_live(
                    env,
                    Code::E0533,
                    span,
                    crate::NarrowDropCause::OpenStateCall,
                );
                Ty::Unit
            }
            Some(Intrinsic::RecoverPanic) => match self.normalize(&first) {
                Ty::Callable(call) if call.parameters.is_empty() => {
                    if call.is_linear {
                        let err_span = args
                            .first()
                            .map_or(span, |arg| self.ast(env.ctx.file).expr(arg.value).span);
                        self.error(
                            Code::E0625,
                            err_span,
                            "one-shot 'linear fn' cannot satisfy reusable 'fn' type",
                        );
                    }
                    let has_disallowed_effect = call.open_effects
                        || !call.effect_vars.is_empty()
                        || call.effects.iter().any(|eff| {
                            eff == "io"
                                || self.effect_label_has_ctl(eff)
                                || self.effect_definition(eff).is_none_or(|id| {
                                    self.hir.effect_operations(id).next().is_some()
                                })
                        });
                    if args.first().is_some_and(|arg| {
                        !matches!(
                            self.ast(env.ctx.file).expr(arg.value).value,
                            Expr::Closure { .. }
                        )
                    }) && has_disallowed_effect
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
            local.flags.checking_mapped_dependent = true;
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
