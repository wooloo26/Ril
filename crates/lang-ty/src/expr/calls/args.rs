use std::collections::{BTreeMap, HashMap};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Argument, Expr, ExprId, Mode};

use crate::{
    Callable, Ty,
    check::{Checker, Env, Phase},
};

use super::{BoundCallArgs, CallEffectSite, CallMutationKind};

impl Checker<'_> {
    pub(super) fn check_call_arguments(
        &mut self,
        env: &mut Env,
        call: &Callable,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        def_id: Option<DefinitionId>,
        args: &[Argument],
        span: Span,
    ) -> BoundCallArgs {
        let ast = self.ast(env.ctx.file);
        let mut used = vec![false; call.parameters.len()];
        let mut arg_by_formal: Vec<Option<ExprId>> = vec![None; call.parameters.len()];
        let mut metadata = BTreeMap::new();
        let mut meta_param_values: HashMap<DefinitionId, crate::GenericValue> = HashMap::new();
        let formal_param_ids: Vec<Option<DefinitionId>> = def_id
            .and_then(|id| {
                let def = self.hir.definition(id);
                let stmt = def.stmt?;
                let lang_syntax::syntax::StmtKind::Function(fun) =
                    &self.ast(def.name.span.file).stmt(stmt).value.kind
                else {
                    return None;
                };
                Some(
                    fun.signature
                        .params
                        .iter()
                        .map(|p| p.name.as_ref().and_then(|n| self.resolve(n.span)))
                        .collect(),
                )
            })
            .unwrap_or_default();
        // Pass 0: bind every call argument to its formal parameter index in source order.
        let mut bound_pairs: Vec<(&Argument, Option<usize>)> = Vec::with_capacity(args.len());
        for arg in args {
            let location =
                call.argument_index(arg.name.as_ref().map(|name| name.value.as_str()), &used);
            let arg_span = ast.expr(arg.value).span;
            let Some(index) = location else {
                self.error(
                    if arg.name.is_some() {
                        Code::E0339
                    } else {
                        Code::E0314
                    },
                    arg_span,
                    "no parameter matches this argument",
                );
                bound_pairs.push((arg, None));
                continue;
            };
            if used.get(index) == Some(&true) {
                self.error(Code::E0339, arg_span, "parameter was already supplied");
            }
            if let Some(used_slot) = used.get_mut(index) {
                *used_slot = true;
            }
            if let Some(slot) = arg_by_formal.get_mut(index) {
                *slot = Some(arg.value);
            }
            bound_pairs.push((arg, Some(index)));
        }

        // Determine if any closure/accessor argument needs Phase 2 deferral: ONLY when its
        // substituted parameter type still contains `Ty::Infer` AND a later non-closure arg exists.
        let ast = self.ast(env.ctx.file);
        let is_closure_like = |expr_id: ExprId| -> bool {
            matches!(
                ast.expr(expr_id).value,
                Expr::Closure { .. } | Expr::Accessor(_)
            )
        };
        let mut deferred_mask = vec![false; bound_pairs.len()];
        let mut any_deferred = false;
        for (pos, &(arg, opt_idx)) in bound_pairs.iter().enumerate() {
            let Some(index) = opt_idx else { continue };
            let Some(parameter) = call.parameters.get(index) else {
                continue;
            };
            if parameter.is_meta || !is_closure_like(arg.value) {
                continue;
            }
            let has_later_non_closure = bound_pairs
                .get(pos + 1..)
                .is_some_and(|rest| rest.iter().any(|&(a, _)| !is_closure_like(a.value)));
            if !has_later_non_closure {
                continue;
            }
            let sub_ty = self.substitute_ty(&parameter.ty, generics);
            if self.contains_infer(&sub_ty) {
                if let Some(slot) = deferred_mask.get_mut(pos) {
                    *slot = true;
                }
                any_deferred = true;
            }
        }

        let pre_phase1_unsat = env.flow.refinements.dbm.unsat;
        let check_one =
            |checker: &mut Self,
             env: &mut Env,
             arg: &Argument,
             opt_idx: Option<usize>,
             meta_param_values: &mut HashMap<DefinitionId, crate::GenericValue>,
             metadata: &mut BTreeMap<usize, crate::staging::StaticInput>| {
                let Some(index) = opt_idx else {
                    checker.expr(env, arg.value, None);
                    return;
                };
                let arg_span = checker.ast(env.ctx.file).expr(arg.value).span;
                let parameter = call
                    .parameters
                    .get(index)
                    .unwrap_or_else(|| lang_source::ice!("bound argument without parameter"));
                let mut param_ty = checker.substitute_ty(&parameter.ty, generics);
                if !generics.is_empty()
                    && let Some(callee_id) = def_id
                    && crate::check::any_ty(&parameter.ty, &mut |t| matches!(t, Ty::Unknown))
                    && let Some(stmt) = checker.hir.definition(callee_id).stmt
                {
                    let def = checker.hir.definition(callee_id);
                    let def_file = def.name.span.file;
                    if let lang_syntax::syntax::StmtKind::Function(fun) =
                        &checker.ast(def_file).stmt(stmt).value.kind
                        && let Some(fp) = fun.signature.params.get(index)
                        && let Some(fp_ty) = fp.ty
                    {
                        let mut re_env = Env::new(def_file, def.scope);
                        re_env.ctx.caller_scope = Some(env.effective_scope());
                        re_env.ctx.error_span = Some(arg_span);
                        re_env.flags.shadow = env.flags.shadow;
                        if call.has_via_inputs() {
                            re_env.flags.mode_scope = Some(true);
                        }
                        re_env.generics_mut().domains = env.generics.domains.clone();
                        for (&k, v) in generics {
                            let norm_v = match v {
                                crate::GenericValue::Type(t) => {
                                    crate::GenericValue::Type(checker.normalize(t))
                                }
                                other => other.clone(),
                            };
                            re_env.generics_mut().values.insert(k, norm_v);
                        }
                        param_ty = checker.type_expr(&mut re_env, fp_ty);
                    }
                }
                if !meta_param_values.is_empty()
                    && crate::check::any_ty(&param_ty, &mut |t| matches!(t, Ty::Projection(..)))
                {
                    let mut proj_env = env.clone();
                    proj_env.generics_mut().values.extend(
                        generics
                            .iter()
                            .map(|(&k, v)| (k, v.clone()))
                            .chain(meta_param_values.iter().map(|(&k, v)| (k, v.clone()))),
                    );
                    param_ty = checker.specialize_projections(&mut proj_env, &param_ty, arg_span);
                }
                // The remaining meta arguments may appear later in source
                // order. Supply structural context here, then check every
                // dependent slot against the completed binding environment.
                if param_ty.has_computed_type() {
                    param_ty = crate::check::transform(&param_ty, &mut |ty| {
                        matches!(ty, Ty::Computed(_)).then(|| checker.fresh())
                    });
                }
                if matches!(arg.mode, Mode::Mut | Mode::Shared)
                    && let Expr::Raw { base, safe: false } =
                        &checker.ast(env.ctx.file).expr(arg.value).value
                {
                    let base_ty = checker.expr(env, *base, None);
                    let inner_base = checker.normalize(&base_ty);
                    if let Ty::Adt(adt) = &inner_base
                        && checker.has_type_invariants(adt.definition)
                        && (arg.mode == Mode::Shared
                            || !checker
                                .adts
                                .mutable_invariant_adts
                                .contains(&adt.definition))
                    {
                        checker.error(
                        Code::E0406,
                        arg_span,
                        "cannot take mutable access to payload of a type with a static invariant",
                    );
                    }
                }
                let effective_mode = if parameter.is_via_like() {
                    arg.mode
                } else {
                    parameter.mode
                };
                if matches!(effective_mode, Mode::Mut | Mode::Ref)
                    && !matches!(arg.mode, Mode::Shared | Mode::New)
                    && let Some(inner) = checker.active_draft_ty(env, arg.value)
                {
                    let inner_norm = checker.normalize(&inner);
                    if matches!(&inner_norm, Ty::Adt(adt) if checker.has_type_invariants(adt.definition))
                        || inner_norm.is_sigma_record()
                    {
                        checker.error(
                            Code::E0536,
                            arg_span,
                            "cannot pass a draft of a type with a static invariant as ref or mut",
                        );
                    }
                }
                if parameter.is_meta {
                    let mut arg_env = env.clone();
                    arg_env.ctx.phase = Phase::MetaValue;
                    if env.ctx.phase == Phase::Runtime {
                        arg_env.flags.static_boundary = Some(arg_span);
                    }
                    checker.expect(&mut arg_env, arg.value, &param_ty);
                } else {
                    checker.seed_pending_closure_param_proofs(
                        env,
                        def_id,
                        index,
                        arg.value,
                        &arg_by_formal,
                    );
                    let prev_sct_safe = checker.proof_scratch.pending_closure_sct_safe;
                    let prev_preserve_len = std::mem::take(
                        &mut checker.proof_scratch.pending_closure_preserve_len_roots,
                    );
                    let intrinsic = def_id.and_then(|id| checker.hir.intrinsic(id));
                    let is_direct_closure = matches!(
                        checker.ast(env.ctx.file).expr(arg.value).value,
                        Expr::Closure { .. }
                    );
                    checker.proof_scratch.pending_closure_sct_safe = is_direct_closure
                        && matches!(
                            intrinsic,
                            Some(
                                lang_hir::Intrinsic::ParJoin
                                    | lang_hir::Intrinsic::ArraySplitMut
                                    | lang_hir::Intrinsic::SysBufSplitMut
                                    | lang_hir::Intrinsic::SysArenaFixed
                                    | lang_hir::Intrinsic::SysArenaFrame
                                    | lang_hir::Intrinsic::SysArenaScoped
                                    | lang_hir::Intrinsic::SysArenaInRegion
                                    | lang_hir::Intrinsic::RecoverPanic
                            )
                        );
                    if is_direct_closure
                        && matches!(
                            intrinsic,
                            Some(
                                lang_hir::Intrinsic::ArraySplitMut
                                    | lang_hir::Intrinsic::SysBufSplitMut
                            )
                        )
                        && let Some(Some(target_expr)) = arg_by_formal.first()
                        && let Some(place) = checker.resolve_place(env, *target_expr)
                    {
                        checker
                            .proof_scratch
                            .pending_closure_preserve_len_roots
                            .push(place.root);
                    }
                    let prev_allow_cb = env.flags.allow_concrete_via_callback;
                    if matches!(checker.normalize(&param_ty), Ty::Callable(cb) if cb.has_via_inputs())
                    {
                        env.flags.allow_concrete_via_callback = true;
                    }
                    let prev_live_arg = env.flags.in_live_arg;
                    let prev_slice_view = env.flags.slice_view_arg;
                    env.flags.slice_view_arg =
                        matches!(effective_mode, Mode::Ref | Mode::Mut).then_some(arg_span);
                    if matches!(
                        effective_mode,
                        Mode::Mut | Mode::Shared | Mode::Ref | Mode::Via
                    ) {
                        env.flags.in_live_arg = true;
                    }
                    let found = if index == 0
                        && def_id.is_some_and(|id| {
                            checker.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ReflectAttrs)
                        })
                        && let Expr::Quote(lang_syntax::syntax::QuoteTarget::Type(ty_id)) =
                            &checker.ast(env.ctx.file).expr(arg.value).value
                        && let lang_syntax::syntax::Type::Project { base, field } =
                            checker.ast(env.ctx.file).ty(*ty_id).value.clone()
                    {
                        checker.quote_field_entity(env, base, &field, arg_span)
                    } else if matches!(effective_mode, Mode::Plain | Mode::Ref | Mode::New) {
                        checker.value_expr(env, arg.value, Some(&param_ty))
                    } else {
                        checker.expr(env, arg.value, Some(&param_ty))
                    };
                    env.flags.in_live_arg = prev_live_arg;
                    env.flags.slice_view_arg = prev_slice_view;
                    // Once the source is known to be an array, the entire
                    // contextual array type applies. Check its length and
                    // element refinements on this argument in the usual way.
                    if !checker.infer.slice_hints.is_empty()
                        && let Ty::Infer(var) = checker.normalize(&param_ty)
                        && let Some(view) = checker.infer.slice_hints.get(&var).cloned()
                        && matches!(checker.normalize(&found).base_ty(), Ty::Array(_))
                    {
                        checker.bind_variable(var, &view);
                    }
                    let coerced_view = checker.try_coerce_borrowed_slice_view(
                        env,
                        &found,
                        &param_ty,
                        effective_mode,
                    );
                    if let Some(kind) = coerced_view {
                        if !env.flags.shadow {
                            checker.slice_view_coercions.insert(arg_span, kind);
                        }
                    } else {
                        checker.require(env, arg_span, &found, &param_ty);
                    }
                    env.flags.allow_concrete_via_callback = prev_allow_cb;
                    checker.proof_scratch.pending_closure_param_proofs.clear();
                    checker.proof_scratch.pending_closure_sct_safe = prev_sct_safe;
                    checker.proof_scratch.pending_closure_preserve_len_roots = prev_preserve_len;
                    if coerced_view.is_none()
                        && matches!(effective_mode, Mode::Mut | Mode::Shared)
                        && !env.flags.shadow
                        && let Some(actual_ty) = checker.types.get(&arg_span).cloned()
                        && checker.violates_mutable_refinement_invariance(
                            env,
                            &actual_ty,
                            &param_ty,
                            effective_mode,
                        )
                    {
                        let norm_actual = checker.normalize(&actual_ty);
                        checker.error(
                        Code::E0301,
                        arg_span,
                        format!(
                            "mutable argument type '{}' must match parameter type '{}' invariantly",
                            norm_actual.display(checker.hir),
                            checker.normalize(&param_ty).display(checker.hir)
                        ),
                    );
                    }
                }
                checker.record_argument(env, span, index, arg.value, effective_mode);
                checker.check_call_arg_mode(env, arg, parameter, arg_span);
                if matches!(arg.mode, Mode::Mut | Mode::Shared) && !env.flags.shadow {
                    checker.check_sigma_frozen_field_mutation(env, arg.value, arg_span);
                }
                if !env.flags.shadow
                    && (parameter.is_meta
                        || (parameter.mode == Mode::Plain
                            && def_id.is_some_and(|id| checker.is_meta_fn(id))))
                {
                    let staged = if parameter.is_meta {
                        checker.stage_static_argument(env, arg.value, true)
                    } else {
                        checker.stage_static_argument_optional(env, arg.value, true)
                    };
                    if let Some(value) = staged {
                        if let crate::staging::StaticInput::Ready(ref ready) = value
                            && let Some(Some(param_def)) = formal_param_ids.get(index)
                        {
                            meta_param_values
                                .insert(*param_def, crate::GenericValue::Data(ready.clone()));
                        }
                        metadata.insert(index, value);
                    }
                }
            };

        // Phase 1: check all non-deferred arguments in source order.
        for (pos, &(arg, opt_idx)) in bound_pairs.iter().enumerate() {
            if deferred_mask.get(pos).copied().unwrap_or(false) {
                continue;
            }
            check_one(
                self,
                env,
                arg,
                opt_idx,
                &mut meta_param_values,
                &mut metadata,
            );
        }

        // Phase 2: check deferred closure/accessor arguments with isolated `dbm.unsat`.
        if any_deferred {
            let post_phase1_unsat = env.flow.refinements.dbm.unsat;
            for (pos, &(arg, opt_idx)) in bound_pairs.iter().enumerate() {
                if !deferred_mask.get(pos).copied().unwrap_or(false) {
                    continue;
                }
                env.flow.refinements.dbm.unsat = pre_phase1_unsat;
                check_one(
                    self,
                    env,
                    arg,
                    opt_idx,
                    &mut meta_param_values,
                    &mut metadata,
                );
            }
            env.flow.refinements.dbm.unsat |= post_phase1_unsat;
        }

        // Deferred empty-container write/taint tracking for mut/shared collection calls.
        if !env.flags.shadow && !self.proof_scratch.deferred_containers.is_empty() {
            let std_callee = def_id.and_then(|id| {
                let def = self.hir.definition(id);
                if self.hir.is_stdlib_file(def.name.span.file) {
                    Some((self.hir.primitive_module(id), def.name.value.as_str()))
                } else {
                    None
                }
            });
            for &(arg, opt_idx) in &bound_pairs {
                if !matches!(arg.mode, Mode::Mut | Mode::Shared) {
                    continue;
                }
                let Some(local_id) = self.resolve_local_in(env.ctx.file, arg.value) else {
                    continue;
                };
                if !self
                    .proof_scratch
                    .deferred_containers
                    .contains_key(&local_id)
                {
                    continue;
                }
                if opt_idx == Some(0) && arg.mode == Mode::Mut {
                    match std_callee {
                        Some((Some("Array"), "push")) => {
                            if let Some(Some(val_e)) = arg_by_formal.get(1) {
                                self.record_deferred_container_write(env, local_id, *val_e);
                                continue;
                            }
                        }
                        Some((Some("Array"), "insert")) => {
                            if let Some(Some(val_e)) = arg_by_formal.get(2) {
                                self.record_deferred_container_write(env, local_id, *val_e);
                                continue;
                            }
                        }
                        Some((
                            Some("Array"),
                            "pop" | "remove" | "clear" | "swap" | "reverse" | "sort" | "sort_by"
                            | "retain" | "truncate",
                        ))
                        | Some((Some("Map"), "pop_entry" | "remove" | "clear")) => {
                            continue;
                        }
                        _ => {}
                    }
                }
                self.taint_deferred_container(local_id);
            }
        }
        if call
            .parameters
            .iter()
            .zip(&used)
            .any(|(param, supplied)| !supplied && !param.optional)
        {
            self.error(Code::E0314, span, "required argument is missing");
        }
        self.record_callback_call(env, span, def_id, &arg_by_formal);
        if let Some(owner) = def_id
            && used.iter().any(|supplied| !*supplied)
        {
            self.record_default_arguments(env, span, owner, &used);
        }
        if !env.flags.shadow && args.iter().any(|arg| arg.name.is_some()) {
            self.named_call_arguments
                .insert(span, arg_by_formal.clone());
        }
        BoundCallArgs {
            used,
            arg_by_formal,
            metadata,
        }
    }

    fn is_sys_buf_slice_view_elem(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut cur = self.normalize(ty);
        let mut depth = 0usize;
        while let Ty::Adt(adt) = cur.base_ty() {
            if adt.kind != crate::AdtKind::Nominal || depth >= 16 {
                break;
            }
            let Some(rep) = self.representation(env, adt) else {
                break;
            };
            cur = self.normalize(&rep);
            depth += 1;
        }
        match cur.erased_base() {
            Ty::Unit | Ty::Bool | Ty::Int | Ty::F32 | Ty::F64 => true,
            Ty::Adt(adt) if adt.kind == crate::AdtKind::Sum => self.is_pure_tag_sum_adt(&adt),
            _ => false,
        }
    }

    fn try_coerce_borrowed_slice_view(
        &mut self,
        env: &Env,
        found: &Ty,
        param_ty: &Ty,
        effective_mode: Mode,
    ) -> Option<crate::SliceViewKind> {
        if !matches!(effective_mode, Mode::Ref | Mode::Mut) {
            return None;
        }
        let param_norm = self.normalize(param_ty);
        let (elem_member, is_fixed_len) = match &param_norm {
            Ty::Array(m) => (m, false),
            Ty::Refined(base, refs) => {
                let Ty::Array(m) = base.as_ref() else {
                    return None;
                };
                let fixed = Self::is_exact_array_len_refinement(&param_norm)
                    || refs.iter().any(|r| {
                        matches!(
                            r,
                            crate::TypeRefinement::NamedGuard { tf_id, .. }
                                if self.hir.definition(*tf_id).name.value == "LenEquals"
                                    && self
                                        .hir
                                        .is_stdlib_file(self.hir.definition(*tf_id).name.span.file)
                        )
                    });
                (m, fixed)
            }
            _ => return None,
        };
        if elem_member.mode.variable || !matches!(elem_member.mode.mode, Mode::Plain | Mode::Via) {
            return None;
        }
        let found_norm = self.normalize(found);
        match found_norm.base_ty() {
            Ty::Bytes | Ty::Literal(crate::Value::Bytes(_)) => {
                if effective_mode != Mode::Ref {
                    return None;
                }
                let u8_ty = Ty::Refined(
                    Box::new(Ty::Int),
                    vec![crate::TypeRefinement::IntRange {
                        lo: Some(crate::BoundExpr::Const(0)),
                        hi: Some(crate::BoundExpr::Const(255)),
                        inclusive: true,
                    }],
                );
                let target_elem = self.normalize(&elem_member.ty);
                let elem_ok = match &target_elem {
                    Ty::Infer(_) => self.equiv(env, &u8_ty, &target_elem),
                    Ty::Int => true,
                    _ => self.equiv(env, &u8_ty, &target_elem),
                };
                elem_ok.then_some(crate::SliceViewKind::BytesToU8Slice)
            }
            Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition) => {
                if effective_mode == Mode::Mut && !is_fixed_len {
                    return None;
                }
                let Some(crate::GenericValue::Type(elem_arg)) = adt.arguments.first() else {
                    return None;
                };
                if !self.is_sys_buf_slice_view_elem(env, elem_arg) {
                    return None;
                }
                let target_elem = self.normalize(&elem_member.ty);
                let elem_ok = if effective_mode == Mode::Ref {
                    match &target_elem {
                        Ty::Infer(_) => self.equiv(env, elem_arg, &target_elem),
                        Ty::Int if self.normalize(elem_arg).erased_base() == Ty::Int => true,
                        _ => {
                            self.equiv(env, elem_arg, &target_elem)
                                && !self.violates_mutable_refinement_invariance(
                                    env,
                                    elem_arg,
                                    &target_elem,
                                    Mode::Shared,
                                )
                        }
                    }
                } else {
                    self.equiv(env, elem_arg, &target_elem)
                        && !self.violates_mutable_refinement_invariance(
                            env,
                            elem_arg,
                            &target_elem,
                            Mode::Shared,
                        )
                };
                elem_ok.then_some(crate::SliceViewKind::SysBufToSlice)
            }
            _ => None,
        }
    }

    pub(super) fn seed_pending_closure_param_proofs(
        &mut self,
        env: &Env,
        def_id: Option<DefinitionId>,
        index: usize,
        arg_value: ExprId,
        arg_by_formal: &[Option<ExprId>],
    ) {
        if !env.flags.shadow
            && matches!(
                self.ast(env.ctx.file).expr(arg_value).value,
                Expr::Closure { .. }
            )
            && let Some(callee_id) = def_id
            && let Some(stmt) = self.hir.definition(callee_id).stmt
        {
            let def_file = self.hir.definition(callee_id).name.span.file;
            if let lang_syntax::syntax::StmtKind::Function(fun) =
                &self.ast(def_file).stmt(stmt).value.kind
                && let Some(fp) = fun.signature.params.get(index)
                && let Some(ty_id) = fp.ty
                && let lang_syntax::syntax::Type::Callable(cb_sig) =
                    &self.ast(def_file).ty(ty_id).value
            {
                let cb_sig = (**cb_sig).clone();
                let mut formal_to_caller = HashMap::new();
                for (fidx, fparam) in fun.signature.params.iter().enumerate() {
                    if let Some(fname) = &fparam.name
                        && let Some(fid) = self.resolve(fname.span)
                        && let Some(Some(caller_arg)) = arg_by_formal.get(fidx)
                    {
                        formal_to_caller.insert(fid, *caller_arg);
                    }
                }
                for (cb_idx, cb_param) in cb_sig.params.iter().enumerate() {
                    for (tf_id, extra, _) in self.param_static_proofs(def_file, cb_param) {
                        self.proof_scratch.pending_closure_param_proofs.push(
                            crate::check::PendingClosureParamProof {
                                cb_param_idx: cb_idx,
                                tf_id,
                                extra,
                                def_file,
                                formal_to_caller: formal_to_caller.clone(),
                            },
                        );
                    }
                }
            }
        }
    }

    fn member_field_mode(&mut self, env: &Env, base_ty: &Ty, field: &str) -> Option<Mode> {
        let norm = self.normalize(base_ty);
        match norm.base_ty() {
            Ty::Record(fields, _) => fields.get(field).map(|m| m.mode.mode),
            Ty::Tuple(items) => field
                .parse::<usize>()
                .ok()
                .and_then(|idx| items.get(idx))
                .map(|m| m.mode.mode),
            Ty::Adt(adt) if adt.kind == crate::AdtKind::Nominal => {
                let rep = self.representation(env, adt)?;
                self.member_field_mode(env, &rep, field)
            }
            _ => None,
        }
    }

    fn is_draft_rooted_expr(&self, env: &Env, expr_id: ExprId) -> bool {
        if self.active_draft_ty(env, expr_id).is_some() {
            return true;
        }
        match &self.ast(env.ctx.file).expr(expr_id).value {
            Expr::Member {
                base, safe: false, ..
            }
            | Expr::Raw { base, safe: false } => self.is_draft_rooted_expr(env, *base),
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                !matches!(
                    self.ast(env.ctx.file).expr(*index).value,
                    Expr::Range { .. }
                ) && self.is_draft_rooted_expr(env, *base)
            }
            _ => false,
        }
    }

    pub(super) fn arg_requires_call_site_ref(
        &mut self,
        env: &Env,
        expr_id: ExprId,
        arg_ty: &Ty,
    ) -> bool {
        let is_borrowable_linear =
            self.is_must_consume_ty(env, arg_ty) && !self.is_no_borrow_ty(env, arg_ty);
        if self.is_non_writable_ty(env, arg_ty) && !is_borrowable_linear {
            return false;
        }
        if self.is_draft_rooted_expr(env, expr_id) {
            return true;
        }
        let expr_val = self.ast(env.ctx.file).expr(expr_id).value.clone();
        match &expr_val {
            Expr::Path(path) => {
                let Some(id) = self.resolve(path.span) else {
                    return false;
                };
                match self.hir.definition(id).kind {
                    DefinitionKind::Local => {
                        self.locals.live_mode_defs.contains(&id)
                            || is_borrowable_linear
                            || self.carries_live_callable_ty(env, arg_ty)
                    }
                    DefinitionKind::Constant => {
                        is_borrowable_linear || self.carries_live_callable_ty(env, arg_ty)
                    }
                    DefinitionKind::Function => {
                        matches!(
                            self.normalize(arg_ty).base_ty(),
                            Ty::Callable(cb) if cb.has_live_state()
                        )
                    }
                    _ => false,
                }
            }
            Expr::Raw { base, safe: false } => {
                let base_span = self.ast(env.ctx.file).expr(*base).span;
                let base_ty = self.types.get(&base_span).cloned().unwrap_or(Ty::Unknown);
                self.arg_requires_call_site_ref(env, *base, &base_ty)
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_span = self.ast(env.ctx.file).expr(*base).span;
                let base_ty = self.types.get(&base_span).cloned().unwrap_or(Ty::Unknown);
                let field_mode = match member {
                    lang_syntax::syntax::Member::Name(n)
                    | lang_syntax::syntax::Member::Index(n) => {
                        self.member_field_mode(env, &base_ty, &n.value)
                    }
                    lang_syntax::syntax::Member::Computed(_) => None,
                };
                if matches!(field_mode, Some(Mode::Ref | Mode::Shared)) {
                    return true;
                }
                if field_mode == Some(Mode::Plain)
                    && !is_borrowable_linear
                    && self.carries_inherent_live_authority_ty(env, arg_ty) != Some(true)
                {
                    return false;
                }
                self.arg_requires_call_site_ref(env, *base, &base_ty)
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                if matches!(
                    self.ast(env.ctx.file).expr(*index).value,
                    Expr::Range { .. }
                ) {
                    return false;
                }
                let base_span = self.ast(env.ctx.file).expr(*base).span;
                let base_ty = self.types.get(&base_span).cloned().unwrap_or(Ty::Unknown);
                let elem_mode = match self.normalize(&base_ty).base_ty() {
                    Ty::Array(m) | Ty::Map(_, m) => Some(m.mode.mode),
                    _ => None,
                };
                if matches!(elem_mode, Some(Mode::Ref | Mode::Shared)) {
                    return true;
                }
                if elem_mode == Some(Mode::Plain)
                    && !is_borrowable_linear
                    && self.carries_inherent_live_authority_ty(env, arg_ty) != Some(true)
                {
                    return false;
                }
                self.arg_requires_call_site_ref(env, *base, &base_ty)
            }
            Expr::Call { callee, .. } => {
                let callee_span = self.ast(env.ctx.file).expr(*callee).span;
                self.types.get(&callee_span).cloned().is_some_and(|cty| {
                    match self.normalize(&cty).base_ty() {
                        Ty::Callable(cb) => {
                            matches!(cb.result_mode, Mode::Ref | Mode::Mut | Mode::Shared)
                        }
                        _ => false,
                    }
                })
            }
            Expr::Pipeline { target, .. } => {
                let target_expr = match &self.ast(env.ctx.file).expr(*target).value {
                    Expr::Call { callee, .. } => *callee,
                    _ => *target,
                };
                let target_span = self.ast(env.ctx.file).expr(target_expr).span;
                self.types.get(&target_span).cloned().is_some_and(|cty| {
                    match self.normalize(&cty).base_ty() {
                        Ty::Callable(cb) => {
                            matches!(cb.result_mode, Mode::Ref | Mode::Mut | Mode::Shared)
                        }
                        _ => false,
                    }
                })
            }
            Expr::Block { statements, .. } => statements
                .last()
                .and_then(|stmt| match self.ast(env.ctx.file).stmt(*stmt).value.kind {
                    lang_syntax::syntax::StmtKind::Expr(tail) => Some(tail),
                    _ => None,
                })
                .is_some_and(|tail| self.arg_requires_call_site_ref(env, tail, arg_ty)),
            Expr::If { yes, no, .. } => {
                self.arg_requires_call_site_ref(env, *yes, arg_ty)
                    || no.is_some_and(|eb| self.arg_requires_call_site_ref(env, eb, arg_ty))
            }
            _ => false,
        }
    }

    fn leftmost_plain_pipeline(
        ast: &lang_syntax::syntax::Ast,
        mut expr_id: ExprId,
    ) -> Option<Span> {
        let mut leftmost = None;
        while let Expr::Pipeline {
            value,
            pipe_span,
            mode,
            ..
        } = &ast.expr(expr_id).value
        {
            if *mode == Mode::Plain {
                leftmost = Some(*pipe_span);
            }
            expr_id = *value;
        }
        leftmost
    }

    pub(in crate::expr) fn check_call_arg_mode(
        &mut self,
        env: &Env,
        arg: &Argument,
        parameter: &crate::Parameter,
        arg_span: Span,
    ) {
        let arg_ty_opt = self.types.get(&arg_span).cloned();
        let mut emitted_non_writable_e0401 = false;
        if let Some(arg_ty) = &arg_ty_opt {
            let is_no_borrow = self.is_no_borrow_ty(env, arg_ty);
            let is_linear_root = self.is_linear_root_ty(env, arg_ty);
            let is_user_linear = is_linear_root && !is_no_borrow;
            let is_borrowable_must_consume =
                arg.mode == Mode::Ref && self.is_must_consume_ty(env, arg_ty) && !is_no_borrow;
            let is_live_callable_ref = arg.mode == Mode::Ref
                && matches!(self.normalize(arg_ty).base_ty(), Ty::Callable(cb) if cb.has_live_up());
            if !parameter.is_meta
                && parameter.mode == Mode::Ref
                && arg.mode == Mode::Plain
                && is_no_borrow
            {
                self.error(
                    Code::E0553,
                    arg_span,
                    "consume-only linear type cannot carry live authority",
                );
                emitted_non_writable_e0401 = true;
            } else if matches!(arg.mode, Mode::Mut | Mode::Shared | Mode::Ref) {
                if is_no_borrow {
                    self.error(
                        Code::E0553,
                        arg_span,
                        "consume-only linear type cannot carry live authority",
                    );
                    emitted_non_writable_e0401 = true;
                } else if is_user_linear && arg.mode == Mode::Shared {
                    self.error(
                        Code::E0553,
                        arg_span,
                        "linear type cannot carry shared ^mut authority",
                    );
                    emitted_non_writable_e0401 = true;
                } else if !is_user_linear
                    && !is_borrowable_must_consume
                    && !is_live_callable_ref
                    && self.is_non_writable_ty(env, arg_ty)
                {
                    let mut diag = lang_source::diag::Diagnostic::error(
                        Code::E0401,
                        arg_span,
                        "non-writable argument cannot carry live authority",
                    );
                    if arg.mode == Mode::Ref
                        && let Some(pipe_span) =
                            Self::leftmost_plain_pipeline(self.ast(env.ctx.file), arg.value)
                    {
                        diag = diag
                            .with_label(
                                pipe_span,
                                "`ref` before this pipeline applies to the entire pipeline result, not its left-hand operand",
                            )
                            .with_help(
                                "remove leading `ref` here, and write `x |> ref f(...)` if the piped function expects `ref`",
                            );
                        if let Some(mode_span) = arg.mode_span {
                            let file_text = self.hir.file(mode_span.file).source_text();
                            let remove_end =
                                file_text
                                    .get(mode_span.end..)
                                    .map_or(mode_span.end, |rest| {
                                        let ws: usize = rest
                                            .bytes()
                                            .take_while(|b| *b == b' ' || *b == b'\t')
                                            .count();
                                        mode_span.end + ws
                                    });
                            let remove_span =
                                Span::new(mode_span.file, mode_span.start, remove_end);
                            diag = diag.with_fix(lang_source::fix::Fix {
                                id: format!(
                                    "E0401:call_mode:{}:{}",
                                    remove_span.file.0, remove_span.start
                                ),
                                title: "Remove leading `ref` before pipeline".to_owned(),
                                safety: lang_source::fix::FixSafety::Safe,
                                kind: lang_source::fix::FixKind::CallSiteMode,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![lang_source::fix::TextEdit::new(remove_span, "")],
                                delta: None,
                            });
                        }
                    } else if arg.mode == Mode::Ref {
                        diag =
                            diag.with_help("remove `ref`; non-writable values are passed directly");
                        if let Some(mode_span) = arg.mode_span {
                            let file_text = self.hir.file(mode_span.file).source_text();
                            let remove_end =
                                file_text
                                    .get(mode_span.end..)
                                    .map_or(mode_span.end, |rest| {
                                        let ws: usize = rest
                                            .bytes()
                                            .take_while(|b| *b == b' ' || *b == b'\t')
                                            .count();
                                        mode_span.end + ws
                                    });
                            let remove_span =
                                Span::new(mode_span.file, mode_span.start, remove_end);
                            diag = diag.with_fix(lang_source::fix::Fix {
                                id: format!(
                                    "E0401:call_mode:{}:{}",
                                    remove_span.file.0, remove_span.start
                                ),
                                title: "Remove `ref` on non-writable argument".to_owned(),
                                safety: lang_source::fix::FixSafety::Safe,
                                kind: lang_source::fix::FixKind::CallSiteMode,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![lang_source::fix::TextEdit::new(remove_span, "")],
                                delta: None,
                            });
                        }
                    }
                    self.error_diag(diag);
                    emitted_non_writable_e0401 = true;
                }
            }
        }
        let expected_arg_mode = if parameter.mode == Mode::New {
            Mode::Plain
        } else if parameter.mode == Mode::Ref {
            let needs_ref = arg_ty_opt
                .as_ref()
                .is_some_and(|ty| self.arg_requires_call_site_ref(env, arg.value, ty));
            if needs_ref { Mode::Ref } else { Mode::Plain }
        } else {
            parameter.mode
        };
        if !parameter.is_meta
            && !parameter.is_via_like()
            && expected_arg_mode != arg.mode
            && !(emitted_non_writable_e0401
                && arg.mode == Mode::Ref
                && expected_arg_mode == Mode::Plain)
        {
            let code = if arg.mode == Mode::Plain {
                Code::E0405
            } else {
                Code::E0406
            };
            let msg = if parameter.mode == Mode::Ref
                && arg.mode == Mode::Ref
                && expected_arg_mode == Mode::Plain
            {
                "redundant 'ref' on immutable or temporary argument".to_owned()
            } else {
                let expected_label = expected_arg_mode.as_str().unwrap_or("plain");
                let found_label = arg.mode.as_str().unwrap_or("plain");
                format!("expected '{expected_label}' argument mode, found '{found_label}'")
            };
            let mut diag = lang_source::diag::Diagnostic::error(code, arg_span, msg);
            if code == Code::E0405
                && let Some(pipe_span) = arg.pipe_span
                && let Some(mode_str) = expected_arg_mode.as_str()
            {
                diag = diag
                    .with_label(pipe_span, format!("pipeline stage expects `{mode_str}`"))
                    .with_help(format!(
                        "place `{mode_str}` after `|>`, e.g. `... |> {mode_str} ...`"
                    ));
            } else if code == Code::E0406
                && arg.mode == Mode::Ref
                && let Some(pipe_span) =
                    Self::leftmost_plain_pipeline(self.ast(env.ctx.file), arg.value)
            {
                diag = diag
                    .with_label(
                        pipe_span,
                        "`ref` before this pipeline applies to the entire pipeline result, not its left-hand operand",
                    )
                    .with_help(
                        "to pass the left-hand operand by `ref`, place `ref` after `|>`: `x |> ref f(...)`",
                    );
            }
            let mode_fix = if arg.mode == Mode::Plain {
                expected_arg_mode.as_str().map(|mode_str| {
                    let (edit_span, replacement) = if let Some(pipe_span) = arg.pipe_span {
                        (
                            Span::new(pipe_span.file, pipe_span.end, pipe_span.end),
                            format!(" {mode_str}"),
                        )
                    } else {
                        (
                            Span::new(arg_span.file, arg_span.start, arg_span.start),
                            format!("{mode_str} "),
                        )
                    };
                    lang_source::fix::Fix {
                        id: format!(
                            "{}:call_mode:{}:{}",
                            code.as_str(),
                            edit_span.file.0,
                            edit_span.start
                        ),
                        title: format!("Insert `{mode_str}` mode marker"),
                        safety: lang_source::fix::FixSafety::Safe,
                        kind: lang_source::fix::FixKind::CallSiteMode,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![lang_source::fix::TextEdit::new(edit_span, replacement)],
                        delta: None,
                    }
                })
            } else if let Some(mode_span) = arg.mode_span {
                if let Some(expected_str) = expected_arg_mode.as_str() {
                    Some(lang_source::fix::Fix {
                        id: format!(
                            "{}:call_mode:{}:{}",
                            code.as_str(),
                            mode_span.file.0,
                            mode_span.start
                        ),
                        title: format!("Replace mode marker with `{expected_str}`"),
                        safety: lang_source::fix::FixSafety::Safe,
                        kind: lang_source::fix::FixKind::CallSiteMode,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![lang_source::fix::TextEdit::new(mode_span, expected_str)],
                        delta: None,
                    })
                } else {
                    let file_text = self.hir.file(mode_span.file).source_text();
                    let remove_end = file_text
                        .get(mode_span.end..)
                        .map_or(mode_span.end, |rest| {
                            let ws: usize = rest
                                .bytes()
                                .take_while(|b| *b == b' ' || *b == b'\t')
                                .count();
                            mode_span.end + ws
                        });
                    let remove_span = Span::new(mode_span.file, mode_span.start, remove_end);
                    Some(lang_source::fix::Fix {
                        id: format!(
                            "{}:call_mode:{}:{}",
                            code.as_str(),
                            remove_span.file.0,
                            remove_span.start
                        ),
                        title: "Remove unnecessary mode marker".to_owned(),
                        safety: lang_source::fix::FixSafety::Safe,
                        kind: lang_source::fix::FixKind::CallSiteMode,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![lang_source::fix::TextEdit::new(remove_span, "")],
                        delta: None,
                    })
                }
            } else {
                None
            };
            if let Some(fix) = mode_fix {
                diag = diag.with_fix(fix);
            }
            self.error_diag(diag);
        }
    }

    pub(super) fn classify_call_mutation(&self, def_id: Option<DefinitionId>) -> CallMutationKind {
        let Some(id) = def_id else {
            return CallMutationKind::General;
        };
        match self.hir.intrinsic(id) {
            Some(lang_hir::Intrinsic::ArrayPush) => CallMutationKind::ArrayPush,
            Some(lang_hir::Intrinsic::ArraySwap) => CallMutationKind::ArraySwap,
            _ => CallMutationKind::General,
        }
    }

    pub(super) fn check_call_preconditions(
        &mut self,
        env: &mut Env,
        call: &Callable,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        def_id: Option<DefinitionId>,
        arg_by_formal: &[Option<ExprId>],
        span: Span,
    ) {
        if env.flags.shadow {
            return;
        }
        if let Some(id) = def_id {
            if matches!(self.hir.definition(id).kind, DefinitionKind::Variant(_)) {
                for (param, arg) in call.parameters.iter().zip(arg_by_formal) {
                    if let Some(expr) = arg {
                        let ty = self.substitute_ty(&param.ty, generics);
                        self.verify_variant_payload(env, *expr, &ty);
                    }
                }
                return;
            }
            if let Some(ctl_proof) = env.fn_ctx.ctl_resume_proofs.get(&id).cloned() {
                if let Some(Some(resume_arg)) = arg_by_formal.first() {
                    let arg_span = self.ast(env.ctx.file).expr(*resume_arg).span;
                    self.verify_op_return_proof_expr(
                        env,
                        &ctl_proof,
                        *resume_arg,
                        arg_span,
                        "ctl continuation resume value does not satisfy effect operation static proof",
                    );
                }
            } else if let Some((cb_file, cb_sig)) = env.fn_ctx.callback_param_sigs.get(&id).cloned()
            {
                for (cb_idx, cb_param) in cb_sig.params.iter().enumerate() {
                    let Some(Some(subject_expr)) = arg_by_formal.get(cb_idx) else {
                        continue;
                    };
                    for (tf_id, extra, guard_span) in self.param_static_proofs(cb_file, cb_param) {
                        let arg_span = self.ast(env.ctx.file).expr(*subject_expr).span;
                        let mut scratch = env.flow.refinements.dbm.clone();
                        let mut arg_vals = Vec::with_capacity(1 + extra.len());
                        arg_vals.push(crate::proofs::ProofArgVal::Expr(*subject_expr));
                        for opt in extra {
                            arg_vals.push(crate::proofs::ast_arg_to_proof_val(opt));
                        }
                        self.verify_proof_obligation_with_scratch_code(
                            env,
                            &mut scratch,
                            tf_id,
                            &arg_vals,
                            crate::proofs::ProofReport {
                                report_span: arg_span,
                                guard_span,
                                msg_prefix: "callback argument does not satisfy static proof",
                                failure_code: Code::E0364,
                            },
                        );
                    }
                }
            } else {
                self.check_call_param_proofs(env, id, generics, arg_by_formal, span);
            }
            if !matches!(
                self.hir.definition(id).kind,
                DefinitionKind::Function | DefinitionKind::Primitive(_)
            ) && !env.fn_ctx.ctl_resume_proofs.contains_key(&id)
                && !env.fn_ctx.callback_param_sigs.contains_key(&id)
                && !call.preconditions.is_empty()
            {
                self.verify_callable_preconditions(env, call, arg_by_formal, span);
            }
        } else if !call.preconditions.is_empty() {
            self.verify_callable_preconditions(env, call, arg_by_formal, span);
        }
    }

    pub(super) fn record_disjoint_index_pairs(&mut self, env: &Env, args: &[Argument]) {
        let ast = self.ast(env.ctx.file);
        let mut indexed: Vec<(Span, crate::solver::Place, ExprId)> = Vec::new();
        for arg in args {
            if arg.mode != Mode::Mut {
                continue;
            }
            let arg_node = ast.expr(arg.value);
            if let Expr::Index {
                base,
                index,
                safe: false,
            } = &arg_node.value
                && let Some(place) = self.resolve_place(env, *base)
            {
                let base_span = ast.expr(*base).span;
                let base_ty = self
                    .types
                    .get(&base_span)
                    .map(|t| self.normalize(t).erased_base());
                // Strictly require exclusive `Mode::Mut` elements (not `^mut` or unresolved `via`).
                if matches!(base_ty, Some(Ty::Array(ref elem)) if elem.mode.mode == Mode::Mut) {
                    indexed.push((arg_node.span, place, *index));
                }
            }
        }
        if indexed.len() < 2 {
            return;
        }
        let dctx = env.dbm_ctx();
        for (i, (span_a, place_a, idx_a)) in indexed.iter().enumerate() {
            for (span_b, place_b, idx_b) in indexed.iter().skip(i + 1) {
                if place_a != place_b {
                    continue;
                }
                let mut scratch = env.flow.refinements.dbm.clone();
                let a_atom = self.expr_to_atom(dctx, &mut scratch, *idx_a);
                let b_atom = self.expr_to_atom(dctx, &mut scratch, *idx_b);
                let neq_pred = crate::solver::ProofPred::diff_ne(Some(a_atom), Some(b_atom), 0);
                if scratch.entails(&neq_pred) {
                    self.proofs.disjoint_index_pairs.insert((*span_a, *span_b));
                    self.proofs.disjoint_index_pairs.insert((*span_b, *span_a));
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_call_invalidation(
        &mut self,
        env: &mut Env,
        callee_def_id: Option<DefinitionId>,
        call: &Callable,
        mutation_kind: CallMutationKind,
        is_ctl_transfer: bool,
        is_effect_op: bool,
        args: &[Argument],
        arg_by_formal: &[Option<ExprId>],
        span: Span,
    ) -> bool {
        let mut pop_proved_nonempty = false;
        let ast = self.ast(env.ctx.file);
        if is_ctl_transfer
            || is_effect_op
            || call.open_effects
            || call.has_open_effect_or_state_param()
            || !call.effect_vars.is_empty()
            || !call.effect_infers.is_empty()
            || call.open_state
            || call.effects.iter().any(|eff| eff != "io")
            || call.has_live_up()
        {
            let mut excluded_roots = std::collections::HashSet::new();
            let mut preserved_len_places = std::collections::HashSet::new();
            if !env.flags.shadow
                && callee_def_id
                    .is_some_and(|id| self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ParJoin))
            {
                self.preserve_join_lengths(env, span, &mut preserved_len_places);
            }
            let mut any_shared_arg = false;
            for argument in args {
                let arg_span = ast.expr(argument.value).span;
                let arg_ty = self
                    .types
                    .get(&arg_span)
                    .cloned()
                    .map(|t| self.normalize(&t));
                let has_shared_schema = arg_ty
                    .as_ref()
                    .is_some_and(Ty::contains_shared_member_schema);
                let has_live_schema = arg_ty.as_ref().is_some_and(|t| {
                    self.contains_live_member_schema_deep(
                        env,
                        t,
                        &mut std::collections::HashSet::new(),
                    ) || matches!(t.erased_base(), Ty::Callable(_))
                });
                if argument.mode == Mode::Shared || has_shared_schema {
                    any_shared_arg = true;
                }
                let param_preserves_len = argument.mode == Mode::Mut
                    && arg_by_formal
                        .iter()
                        .enumerate()
                        .find_map(|(idx, &expr)| (expr == Some(argument.value)).then_some(idx))
                        .is_some_and(|idx| {
                            Self::analyze_postcondition_len_effect(call, idx)
                                == Some(crate::proofs::PostLenEffect::PreservesLen)
                                || call.parameters.get(idx).is_some_and(|p| {
                                    Self::is_exact_array_len_refinement(&self.normalize(&p.ty))
                                })
                        });
                let is_indexed_elem_mut =
                    argument.mode == Mode::Mut && self.is_indexed_subplace(env, argument.value);
                if param_preserves_len
                    && !is_ctl_transfer
                    && let Some(p) = self.resolve_place(env, argument.value)
                {
                    preserved_len_places.insert(p);
                } else if is_indexed_elem_mut
                    && !is_ctl_transfer
                    && let Some(root) = self.indexed_root_place(env, argument.value)
                {
                    preserved_len_places.insert(root);
                }
                if (!matches!(argument.mode, Mode::Plain | Mode::Ref)
                    && !param_preserves_len
                    && !is_indexed_elem_mut)
                    || (argument.mode == Mode::Plain && has_live_schema)
                {
                    if let Some(p) = self.resolve_place(env, argument.value) {
                        excluded_roots.insert(p.root);
                    }
                    for (_, ref_id) in self.hir.references_within(arg_span) {
                        excluded_roots.insert(ref_id);
                    }
                }
            }
            let mut has_unbounded_writable_up = false;
            for clause in &call.state {
                match clause {
                    crate::StateClause::Up => {
                        has_unbounded_writable_up = true;
                    }
                    crate::StateClause::UpBindings(bindings) => {
                        for b in bindings {
                            if b.mode.mode == Mode::Shared {
                                has_unbounded_writable_up = true;
                            } else if !b.mode.is_readonly_up() {
                                for &root in
                                    env.fn_ctx.param_defs.iter().chain(self.locals.live.iter())
                                {
                                    if self.hir.definition(root).name.value == b.name {
                                        excluded_roots.insert(root);
                                    }
                                }
                            } else if !is_ctl_transfer {
                                for &root in &env.fn_ctx.param_defs {
                                    if self.hir.definition(root).name.value == b.name
                                        && self.locals.exclusive_mut_locals.contains(&root)
                                        && !self.locals.shared_live.contains(&root)
                                        && !self.locals.shared_escaped_locals.contains(&root)
                                    {
                                        preserved_len_places
                                            .insert(crate::solver::Place::local(root));
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let callee_is_formal_cb = callee_def_id.is_some_and(|id| {
                env.fn_ctx.param_defs.contains(&id)
                    && self.locals.formal_callback_params.contains(&id)
            });
            let allow_mut_params = !is_ctl_transfer
                && (!call.open_state || callee_is_formal_cb)
                && (!has_unbounded_writable_up || callee_is_formal_cb)
                && !call.has_shared_param()
                && !any_shared_arg;
            self.invalidate_live_effect_call(
                env,
                Code::E0310,
                span,
                crate::NarrowDropCause::OpenStateCall,
                allow_mut_params,
                &excluded_roots,
                &preserved_len_places,
            );
            for argument in args {
                let arg_span = ast.expr(argument.value).span;
                let arg_ty = self
                    .types
                    .get(&arg_span)
                    .cloned()
                    .map(|t| self.normalize(&t));
                let plain_writable = argument.mode == Mode::Plain
                    && arg_ty.as_ref().is_some_and(|t| {
                        t.contains_writable_member_schema() || t.contains_shared_member_schema()
                    });
                let param_preserves_len = argument.mode == Mode::Mut
                    && arg_by_formal
                        .iter()
                        .enumerate()
                        .find_map(|(idx, &expr)| (expr == Some(argument.value)).then_some(idx))
                        .is_some_and(|idx| {
                            Self::analyze_postcondition_len_effect(call, idx)
                                == Some(crate::proofs::PostLenEffect::PreservesLen)
                                || call.parameters.get(idx).is_some_and(|p| {
                                    Self::is_exact_array_len_refinement(&self.normalize(&p.ty))
                                })
                        });
                if argument.mode == Mode::Mut && param_preserves_len {
                    self.writes_place_preserving_len(env, argument.value, span);
                } else if matches!(argument.mode, Mode::Mut | Mode::Shared) || plain_writable {
                    self.writes_place(env, argument.value, span);
                }
            }
        } else if call.has_shared_param()
            || call
                .parameters
                .iter()
                .any(|p| matches!(p.mode, Mode::Mut | Mode::Shared))
        {
            let first_arg = arg_by_formal.first().copied().flatten();
            let second_arg = arg_by_formal.get(1).copied().flatten();
            let third_arg = arg_by_formal.get(2).copied().flatten();
            for argument in args {
                let arg_ty = self
                    .types
                    .get(&ast.expr(argument.value).span)
                    .cloned()
                    .map(|t| self.normalize(&t));
                let has_shared_schema = arg_ty
                    .as_ref()
                    .is_some_and(Ty::contains_shared_member_schema);
                let has_writable_schema = arg_ty
                    .as_ref()
                    .is_some_and(Ty::contains_writable_member_schema);
                if argument.mode == Mode::Shared
                    || (argument.mode == Mode::Plain && has_shared_schema)
                {
                    self.invalidate_live(
                        env,
                        Code::E0310,
                        span,
                        crate::NarrowDropCause::AliasingMut,
                    );
                } else if argument.mode == Mode::Mut {
                    let is_first = first_arg == Some(argument.value);
                    let formal_idx = arg_by_formal
                        .iter()
                        .position(|&expr| expr == Some(argument.value));
                    let param_preserves_len = formal_idx
                        .and_then(|idx| call.parameters.get(idx))
                        .is_some_and(|p| {
                            Self::is_exact_array_len_refinement(&self.normalize(&p.ty))
                        });
                    if mutation_kind == CallMutationKind::ArrayPush && is_first {
                        self.note_array_push(env, argument.value, second_arg, span);
                    } else if mutation_kind == CallMutationKind::ArraySwap && is_first {
                        self.note_array_swap(env, argument.value, second_arg, third_arg, span);
                    } else if let Some(idx) = formal_idx
                        && let Some(key_eff) = Self::analyze_postcondition_key_effect(call, idx)
                    {
                        match key_eff {
                            crate::proofs::PostKeyEffect::InsertsKey(k_idx) => {
                                let key_expr = arg_by_formal.get(k_idx).copied().flatten();
                                self.note_map_insert(env, argument.value, key_expr, span);
                            }
                            crate::proofs::PostKeyEffect::RemovesKey(k_idx) => {
                                let key_expr = arg_by_formal.get(k_idx).copied().flatten();
                                self.note_map_remove(env, argument.value, key_expr, span);
                            }
                        }
                    } else if let Some(idx) = formal_idx
                        && let Some(len_eff) = Self::analyze_postcondition_len_effect(call, idx)
                    {
                        match len_eff {
                            crate::proofs::PostLenEffect::PreservesLen => {
                                self.writes_place_preserving_len(env, argument.value, span);
                            }
                            crate::proofs::PostLenEffect::ExactDelta(delta) => {
                                self.note_post_exact_delta(env, argument.value, delta, span);
                            }
                            crate::proofs::PostLenEffect::ConstLen(c) => {
                                self.note_post_const_len(env, argument.value, c, span);
                            }
                            crate::proofs::PostLenEffect::PopWhenNonEmpty {
                                returns_some_when_nonempty,
                            } => {
                                if self.note_pop_like(env, argument.value, span)
                                    && returns_some_when_nonempty
                                {
                                    pop_proved_nonempty = true;
                                }
                            }
                            crate::proofs::PostLenEffect::BoundedDelta {
                                min_delta,
                                max_delta,
                            } => {
                                self.note_post_bounded_delta(
                                    env,
                                    argument.value,
                                    min_delta,
                                    max_delta,
                                    span,
                                );
                            }
                        }
                    } else if param_preserves_len {
                        self.writes_place_preserving_len(env, argument.value, span);
                    } else {
                        self.writes_place(env, argument.value, span);
                    }
                } else if argument.mode == Mode::Plain && has_writable_schema {
                    self.writes_place(env, argument.value, span);
                }
            }
        }
        pop_proved_nonempty
    }

    pub(super) fn record_call_effects_and_constraints(
        &mut self,
        env: &mut Env,
        site: CallEffectSite<'_>,
        args: &[Argument],
        arg_by_formal: &[Option<ExprId>],
        span: Span,
    ) {
        let CallEffectSite {
            call,
            generics,
            def_id,
        } = site;
        let ast = self.ast(env.ctx.file);
        let (effects, effect_vars) = if (!call.effects.is_empty() || !call.effect_vars.is_empty())
            && let Some(id) = def_id
            && let Some(row) = self.call_effect_row(id, generics)
        {
            if !row.concrete.is_empty() {
                self.effects
                    .effect_applications
                    .insert(span, row.concrete.clone());
            }
            if !row.vars.is_empty() {
                self.effects
                    .effect_var_applications
                    .insert(span, row.vars.clone());
            }
            (row.concrete, row.vars)
        } else {
            let row = self.normalize_effect_row(&crate::EffectRow {
                concrete: call.effects.clone(),
                vars: call.effect_vars.clone(),
                infers: call.effect_infers.clone(),
                open: call.open_effects,
            });
            if !call.effect_infers.is_empty() {
                if !row.concrete.is_empty() {
                    self.effects
                        .effect_applications
                        .insert(span, row.concrete.clone());
                }
                if !row.vars.is_empty() {
                    self.effects
                        .effect_var_applications
                        .insert(span, row.vars.clone());
                }
            }
            (row.concrete, row.vars)
        };
        if !env.flags.shadow {
            if !generics.is_empty() && !call.effects.is_empty() {
                let labels = call
                    .effects
                    .iter()
                    .map(|label| self.substitute_effect_label(label, generics))
                    .collect();
                self.effects.instantiated_labels.insert(span, labels);
            }
            env.flow.effects.effects_seen.extend(effects);
            env.flow.effects.effect_vars_seen.extend(effect_vars);
            if call.is_unrestricted_open() {
                env.flow.effects.open_effects_seen = true;
                env.flow.effects.record_open_forbids(&call.forbid_effects);
            } else if call.is_direct_open() {
                env.flow.effects.direct_open_effects_seen = true;
                env.flow.effects.record_open_forbids(&call.forbid_effects);
            }
            for (index, param) in call.parameters.iter().enumerate() {
                if let Some(arg_expr) = arg_by_formal.get(index).copied().flatten() {
                    let arg_ty = self
                        .types
                        .get(&ast.expr(arg_expr).span)
                        .cloned()
                        .unwrap_or(Ty::Unknown);
                    // Explicit effects can be handled inside the callee and
                    // need not occur in its outward row. Specialize them
                    // independently of the effects contributed by row arguments.
                    if let Some(callee) = def_id
                        && param.ty.any_nested_callable(&|c| !c.effects.is_empty())
                    {
                        let applied = self.instantiate_callable_effects_in_ty(&param.ty, generics);
                        self.collect_open_callback_effects_seen(env, &applied, &arg_ty);
                        self.effects
                            .callback_types
                            .insert((span, callee, index), applied);
                    } else {
                        self.collect_open_callback_effects_seen(env, &param.ty, &arg_ty);
                    }
                }
            }
        }
        if !env.flags.shadow
            && let Some(known) = def_id
            && let Some(callee_sig) = self.callables.get(&known).cloned()
            && let Some(stmt) = self.hir.definition(known).stmt
            && let lang_syntax::syntax::StmtKind::Function(fun) = &self
                .ast(self.hir.definition(known).name.span.file)
                .stmt(stmt)
                .value
                .kind
        {
            // A closure can forward the enclosing declaration's constrained
            // row. Only that row inherits the declaration's exclusion.
            let enclosing = env
                .fn_ctx
                .current_fn
                .or(env.fn_ctx.enclosing_fn)
                .and_then(|cid| self.callables.get(&cid))
                .cloned();
            let direct_row = |var: &DefinitionId| {
                enclosing.as_ref().is_some_and(|c| {
                    c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
                        && c.effect_vars.contains(var)
                })
            };
            let eff_checks: Vec<_> = fun
                .generics
                .iter()
                .filter(|g| g.is_effect)
                .filter_map(|g| self.resolve(g.name.span))
                .filter(|pid| {
                    (callee_sig.effect_vars.contains(pid)
                        && callee_sig
                            .forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl))
                        || callee_sig.parameters.iter().any(|p| {
                            matches!(self.normalize(&p.ty).base_ty(), Ty::Callable(cb)
                                if cb.effect_vars.contains(pid)
                                    && cb.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl))
                        })
                })
                .collect();
            for pid in eff_checks {
                if let Some(crate::GenericValue::Effects(row)) = generics.get(&pid) {
                    let norm = self.normalize_effect_row(row);
                    let has_ctl = norm.open
                        || norm.concrete.iter().any(|e| self.effect_label_has_ctl(e))
                        || norm.vars.iter().any(|id| !direct_row(id));
                    if has_ctl {
                        self.error(
                            Code::E0616,
                            span,
                            "callable using ctl effect violates '@no(ctl)' effect row constraint",
                        );
                    }
                }
            }
        }
        if let Some(known) = def_id {
            self.validate_generic_uses(env, known, generics, span);
            if self.hir.intrinsic(known) == Some(lang_hir::Intrinsic::StringRepr) {
                if let Some(arg) = args.first() {
                    let arg_span = ast.expr(arg.value).span;
                    let first = self.types.get(&arg_span).cloned().unwrap_or(Ty::Unknown);
                    if arg.mode == Mode::Plain {
                        if self.is_must_consume_ty(env, &first) {
                            self.error(
                                Code::E0405,
                                arg_span,
                                "String::repr cannot consume a must-consume value; pass ref for non-consume-only linear types",
                            );
                        }
                    } else if self.is_no_borrow_ty(env, &first) {
                        self.error(
                            Code::E0553,
                            arg_span,
                            "consume-only value cannot carry live authority",
                        );
                    } else if self.is_non_writable_ty(env, &first)
                        && !self.is_must_consume_ty(env, &first)
                    {
                        self.error(
                            Code::E0401,
                            arg_span,
                            "non-writable argument cannot carry live authority",
                        );
                    } else if arg.mode != Mode::Ref {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "String::repr accepts plain or ref access",
                        );
                    }
                }
                self.inspection_scopes.insert(span, env.ctx.scope);
            }
        }
    }
}
