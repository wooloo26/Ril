mod args;
mod closure;
mod constructors;
mod join;

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, PrimitivePhase};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Argument, Expr, ExprId, Mode};

use crate::{
    Callable, Ty,
    check::{Checker, Env, Phase},
};

pub(super) enum ResolvedCallee {
    EarlyReturn(Ty),
    Callable {
        call: Arc<Callable>,
        generics: HashMap<DefinitionId, crate::GenericValue>,
        def_id: Option<DefinitionId>,
    },
    ResumeCtl {
        call: Arc<Callable>,
        k_def_id: Option<DefinitionId>,
    },
}

pub(super) struct BoundCallArgs {
    used: Vec<bool>,
    arg_by_formal: Vec<Option<ExprId>>,
    metadata: BTreeMap<usize, crate::staging::StaticInput>,
}

pub(super) struct CallEffectSite<'a> {
    call: &'a Callable,
    generics: &'a HashMap<DefinitionId, crate::GenericValue>,
    def_id: Option<DefinitionId>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum CallMutationKind {
    ArrayPush,
    ArraySwap,
    General,
}

impl Checker<'_> {
    fn ty_has_infer_or_effect_infer(ty: &Ty) -> bool {
        crate::subst::any_ty(ty, &mut |t| {
            matches!(t, Ty::Infer(_))
                || matches!(t, Ty::Callable(c) if !c.effect_infers.is_empty())
                || matches!(
                    t,
                    Ty::Adt(a) if a.arguments.iter().any(|g| {
                        matches!(g, crate::GenericValue::Effects(r) if !r.infers.is_empty())
                    })
                )
        })
    }

    fn call_result_hint(ty: &Ty) -> Ty {
        crate::subst::try_transform(ty, &mut |t| match t {
            Ty::Refined(base, _) => Some(Self::call_result_hint(base)),
            // Generic arguments participate in the identity of an invariant
            // application. Erasing one here can permanently bind an outer
            // inference variable to a type the actual result cannot inhabit.
            Ty::Adt(_) => Some(t.clone()),
            _ => None,
        })
        .unwrap_or_else(|| ty.clone())
    }

    pub(in crate::expr) fn propagate(&mut self, env: &mut Env, actual: Ty, span: Span) -> Ty {
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            let mut exit_env = env.clone();
            let defers = exit_env.frame.active_defers.clone();
            for defer_expr in defers {
                self.invalidate_loop_mutations(&mut exit_env, defer_expr);
            }
            self.repack_all_unpacked(
                &mut exit_env,
                span,
                "mutable invariant not restored before '^' early exit",
            );
        }
        if !env.flags.shadow
            && (!env.fn_ctx.remaining_with_effects.is_empty()
                || !env.fn_ctx.remaining_with_effect_vars.is_empty())
        {
            self.error(
                Code::E0624,
                span,
                "early exit in 'with fn' leaves declared '@with(...)' effect uninstalled",
            );
        }
        let actual = self.normalize(&actual);
        self.propagation_inputs.insert(span, actual.clone());
        if let Some((ok, error)) = actual.as_result(self.hir) {
            let (ok, error) = (ok.clone(), error.clone());
            if let Some(index) = env.fn_ctx.inferred_return {
                if !env.flags.shadow {
                    self.closure_exits(index).errors.push(error);
                }
            } else if !env
                .fn_ctx
                .expected_return
                .as_ref()
                .and_then(|ty| ty.as_result(self.hir))
                .is_some_and(|(_, target)| {
                    self.fits(env, &error, target) || self.can_widen_sum(env, &error, target)
                })
            {
                self.error(
                    Code::E0712,
                    span,
                    "enclosing function cannot propagate this error type",
                );
            }
            return ok;
        }
        if let Some(ok) = actual.as_option(self.hir) {
            let ok = ok.clone();
            if let Some(index) = env.fn_ctx.inferred_return {
                if !env.flags.shadow {
                    self.closure_exits(index).none = true;
                }
            } else if !env
                .fn_ctx
                .expected_return
                .as_ref()
                .is_some_and(|ty| ty.is_option(self.hir))
            {
                self.error(
                    Code::E0712,
                    span,
                    "enclosing function cannot propagate None",
                );
            }
            return ok;
        }
        match actual {
            Ty::Unknown | Ty::Never => actual,
            _ => {
                self.error(Code::E0712, span, "propagation requires Result or Option");
                Ty::Unknown
            }
        }
    }

    pub(in crate::expr) fn check_return(
        &mut self,
        env: &mut Env,
        value: Option<ExprId>,
        span: Span,
    ) {
        if !env.flags.shadow
            && (!env.fn_ctx.remaining_with_effects.is_empty()
                || !env.fn_ctx.remaining_with_effect_vars.is_empty())
        {
            self.error(
                Code::E0624,
                span,
                "early exit in 'with fn' leaves declared '@with(...)' effect uninstalled",
            );
        }
        let target = env
            .fn_ctx
            .expected_return
            .as_ref()
            .map(|t| crate::subst::substitute(t, &env.generics.values));
        let actual = value.map_or(Ty::Unit, |value| {
            self.value_expr(env, value, target.as_ref())
        });
        if env.fn_ctx.return_scope.is_some_and(|scope| {
            self.exposes_type(&actual, |id| {
                let name = self.hir.definition(id).name.span;
                name.file == scope.file && scope.start <= name.start && name.end <= scope.end
            })
        }) {
            self.error(
                Code::E0315,
                span,
                "return exposes a type declared inside the callable",
            );
        } else if let Some(target) = target {
            self.require(env, span, &actual, &target);
        } else if let Some(index) = env.fn_ctx.inferred_return
            && !env.flags.shadow
        {
            self.closure_exits(index).returns.push((span, actual));
        }
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            let mut exit_env = env.clone();
            let defers = exit_env.frame.active_defers.clone();
            for defer_expr in defers {
                self.invalidate_loop_mutations(&mut exit_env, defer_expr);
            }
            self.repack_all_unpacked(
                &mut exit_env,
                span,
                "mutable invariant not restored before return",
            );
            env.flow.refinements.unpacked.clear();
        }
        self.verify_fn_return_proofs(env, value, span);
    }

    pub(in crate::expr) fn check_tail_jump(
        &mut self,
        env: &mut Env,
        jump_expr: ExprId,
        target: &lang_syntax::syntax::Path,
        args: &[Argument],
        span: Span,
    ) {
        if !env.flags.shadow
            && (!env.fn_ctx.remaining_with_effects.is_empty()
                || !env.fn_ctx.remaining_with_effect_vars.is_empty())
        {
            self.error(
                Code::E0624,
                span,
                "early exit in 'with fn' leaves declared '@with(...)' effect uninstalled",
            );
        }
        let Some(target_id) = self.resolve(target.span) else {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            return;
        };
        let def = self.hir.definition(target_id);
        if def.kind != DefinitionKind::Function {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            return;
        }
        let Some(call) = self.callables.get(&target_id).cloned() else {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            return;
        };
        if self.interrupt_fns.contains_key(&target_id)
            || env
                .fn_ctx
                .current_fn
                .is_some_and(|cur| self.interrupt_fns.contains_key(&cur))
        {
            self.error(
                Code::E0711,
                target.span,
                "'return recur' is not allowed on interrupt handlers",
            );
            for arg in args {
                self.expr(env, arg.value, None);
            }
            return;
        }
        if call.parameters.iter().any(|p| p.is_meta) {
            self.error(
                Code::E0711,
                target.span,
                "'return recur' cannot target a function with 'meta' parameters",
            );
            for arg in args {
                self.expr(env, arg.value, None);
            }
            return;
        }
        let fun_generics: Vec<lang_syntax::syntax::GenericParam> = def
            .stmt
            .and_then(
                |stmt| match &self.ast(def.name.span.file).stmt(stmt).value.kind {
                    lang_syntax::syntax::StmtKind::Function(fun) => Some(fun.generics.clone()),
                    _ => None,
                },
            )
            .unwrap_or_default();
        let explicit_args = target
            .segments
            .last()
            .map_or(&[][..], |seg| seg.arguments.as_slice());
        let mut generics: HashMap<DefinitionId, crate::GenericValue> = HashMap::new();
        let is_self = env.fn_ctx.current_fn == Some(target_id);
        let mut cross_generic = false;
        if !fun_generics.is_empty() || !explicit_args.is_empty() {
            if is_self {
                if explicit_args.is_empty() {
                    for gp in &fun_generics {
                        if let Some(pid) = self.resolve(gp.name.span) {
                            if gp.is_effect {
                                generics.insert(
                                    pid,
                                    crate::GenericValue::Effects(crate::EffectRow {
                                        concrete: Vec::new(),
                                        vars: vec![pid],
                                        infers: Vec::new(),
                                        open: false,
                                    }),
                                );
                            } else if !super::super::forms::is_value_generic_param(gp) {
                                generics.insert(pid, crate::GenericValue::Type(Ty::Param(pid)));
                            }
                        }
                    }
                } else {
                    let (vals, _) = self.type_arguments(
                        env,
                        target_id,
                        &fun_generics,
                        explicit_args,
                        target.span,
                    );
                    let mut poly_rec = false;
                    for (gp, val) in fun_generics.iter().zip(vals) {
                        if let Some(pid) = self.resolve(gp.name.span) {
                            let is_identity = match &val {
                                crate::GenericValue::Type(ty) => {
                                    matches!(self.normalize(ty), Ty::Param(p) if p == pid)
                                }
                                crate::GenericValue::Effects(row) => {
                                    row.concrete.is_empty() && !row.open && row.vars == [pid]
                                }
                                crate::GenericValue::Data(_) => false,
                            };
                            if !is_identity {
                                poly_rec = true;
                            }
                            generics.insert(pid, val);
                        }
                    }
                    if poly_rec {
                        self.error(
                            Code::E0711,
                            target.span,
                            "polymorphic recursion is not allowed in 'return recur'",
                        );
                    }
                }
            } else {
                cross_generic = true;
                generics = self.call_argument_types(env, target_id, explicit_args, target.span);
            }
        }
        self.types
            .insert(target.span, Ty::Callable(Arc::clone(&call)));
        let mut result = self.substitute_ty(&call.result, &generics);
        let expected_ret = env.fn_ctx.expected_return.clone();
        if let Some(expect) = &expected_ret {
            self.fits(env, &result, expect);
        }
        let bound = self.check_call_arguments(env, &call, &generics, Some(target_id), args, span);
        if cross_generic {
            fn ty_has_param(ty: &Ty) -> bool {
                match ty {
                    Ty::Param(_) => true,
                    Ty::Refined(b, _) | Ty::Set(b) | Ty::Projection(b, _) => ty_has_param(b),
                    Ty::Array(m) => ty_has_param(&m.ty),
                    Ty::Map(k, v) => ty_has_param(k) || ty_has_param(&v.ty),
                    Ty::Tuple(ms) => ms.iter().any(|m| ty_has_param(&m.ty)),
                    Ty::Record(fs, _) => fs.values().any(|m| ty_has_param(&m.ty)),
                    Ty::Adt(a) => a.arguments.iter().any(|arg| match arg {
                        crate::GenericValue::Type(t) => ty_has_param(t),
                        _ => false,
                    }),
                    Ty::Callable(c) => {
                        c.parameters.iter().any(|p| ty_has_param(&p.ty)) || ty_has_param(&c.result)
                    }
                    Ty::Domain(ms) => ms.iter().any(ty_has_param),
                    Ty::TypeValue(Some(t)) => ty_has_param(t),
                    _ => false,
                }
            }
            let mut resolved_generics = HashMap::with_capacity(generics.len());
            let mut poly_rec = false;
            for (pid, val) in &generics {
                let norm_val = match val {
                    crate::GenericValue::Type(ty) => {
                        let fin = self.finalize(ty);
                        if !matches!(fin, Ty::Param(_)) && ty_has_param(&fin) {
                            poly_rec = true;
                        }
                        crate::GenericValue::Type(fin)
                    }
                    crate::GenericValue::Effects(row) => {
                        let norm = self.normalize_effect_row(row);
                        if !norm.vars.is_empty()
                            && !(norm.concrete.is_empty() && !norm.open && norm.vars.len() == 1)
                        {
                            poly_rec = true;
                        }
                        crate::GenericValue::Effects(norm)
                    }
                    crate::GenericValue::Data(v) => crate::GenericValue::Data(v.clone()),
                };
                resolved_generics.insert(*pid, norm_val);
            }
            generics = resolved_generics;
            if poly_rec && !env.flags.shadow {
                self.error(
                    Code::E0711,
                    target.span,
                    "polymorphic recursion is not allowed in 'return recur'",
                );
            }
            if !env.flags.shadow {
                self.validate_generic_uses(env, target_id, &generics, target.span);
            }
        }
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            let mut exit_env = env.clone();
            let defers = exit_env.frame.active_defers.clone();
            for defer_expr in defers {
                self.invalidate_loop_mutations(&mut exit_env, defer_expr);
            }
            self.repack_all_unpacked(
                &mut exit_env,
                span,
                "mutable invariant not restored before 'return recur'",
            );
            env.flow.refinements.unpacked.clear();
        }
        self.check_call_preconditions(
            env,
            &call,
            &generics,
            Some(target_id),
            &bound.arg_by_formal,
            span,
        );
        if !env.flags.shadow {
            self.record_disjoint_index_pairs(env, args);
            if let Some(subst_ret) = self.seed_call_return_proofs(
                env,
                target_id,
                &generics,
                &bound.arg_by_formal,
                jump_expr,
            ) {
                result = subst_ret;
            }
        }
        if result.has_via_members()
            && let Some(actual_mode) =
                self.infer_call_via_member_mode(env, &call, &bound.arg_by_formal)
        {
            result = Self::instantiate_via_member_modes(&result, actual_mode);
        }
        self.record_call_effects_and_constraints(
            env,
            CallEffectSite {
                call: &call,
                generics: &generics,
                def_id: Some(target_id),
            },
            args,
            &bound.arg_by_formal,
            span,
        );
        if !env.flags.shadow && !generics.is_empty() {
            self.generic_arguments.insert(span, generics);
        }
        let actual = self.finalize(&result);
        if env.fn_ctx.return_scope.is_some_and(|scope| {
            self.exposes_type(&actual, |id| {
                let name = self.hir.definition(id).name.span;
                name.file == scope.file && scope.start <= name.start && name.end <= scope.end
            })
        }) {
            self.error(
                Code::E0315,
                span,
                "return exposes a type declared inside the callable",
            );
        } else if let Some(target_ret) = expected_ret {
            self.require(env, span, &actual, &target_ret);
        }
        self.types.insert(span, actual);
        self.verify_fn_return_proofs(env, Some(jump_expr), span);
    }

    pub(crate) fn verify_draft_param_invariants(
        &mut self,
        env: &mut Env,
        draft_params: &[(DefinitionId, Ty)],
        span: Span,
    ) {
        for (draft_id, inner_ty) in draft_params {
            let inner_norm = self.normalize(inner_ty);
            if let Ty::Refined(base, refs) = &inner_norm {
                let draft_place = crate::solver::Place::local(*draft_id);
                for r in refs {
                    if let crate::TypeRefinement::Pred(pred) = r {
                        env.with_dbm_scope(|env, scratch| {
                            if let Some(goal) = self.instantiate_refinement_pred_on_place(
                                env.dbm_ctx(),
                                scratch,
                                &draft_place,
                                pred,
                            ) && !scratch.entails_mut(&goal)
                            {
                                let mut diag = lang_source::diag::Diagnostic::error(
                                    Code::E0364,
                                    span,
                                    "derive exit violates type refinement",
                                );
                                self.attach_proof_failure_notes(
                                    Some(&env.frame),
                                    &mut diag,
                                    scratch,
                                    &goal,
                                );
                                self.diagnostics.push(diag);
                            }
                        });
                    }
                }
                if let Ty::Adt(adt) = base.as_ref()
                    && self.has_type_invariants(adt.definition)
                {
                    self.verify_type_invariants(
                        env,
                        adt,
                        crate::proofs::ProofArgVal::Place(draft_place),
                        span,
                    );
                }
            } else if let Ty::Adt(adt) = &inner_norm
                && self.has_type_invariants(adt.definition)
            {
                self.verify_type_invariants(
                    env,
                    adt,
                    crate::proofs::ProofArgVal::Place(crate::solver::Place::local(*draft_id)),
                    span,
                );
            } else if let Ty::Record(fields, _) = &inner_norm
                && inner_norm.is_sigma_record()
            {
                let base_place = crate::solver::Place::local(*draft_id);
                let dbm = env.flow.refinements.dbm.clone();
                for (fname, member) in fields {
                    let inst_ty = member.ty.instantiate_self_fields(&base_place);
                    if Self::ty_contains_refinement(&self.normalize(&inst_ty)) {
                        let mut fplace = base_place.clone();
                        fplace.path.push(crate::solver::PathStep::field(fname));
                        self.verify_ty_refinements_on_atom(
                            env,
                            &dbm,
                            crate::solver::Atom::Val(fplace),
                            None,
                            &inst_ty,
                            crate::proofs::ProofReport {
                                report_span: span,
                                guard_span: span,
                                msg_prefix: "derive exit violates dependent record field refinement",
                                failure_code: Code::E0364,
                            },
                        );
                    }
                }
            }
        }
    }

    pub(in crate::expr) fn call(
        &mut self,
        env: &mut Env,
        call_expr: ExprId,
        callee_id: ExprId,
        args: &[Argument],
        expected: Option<&Ty>,
        selected: Option<DefinitionId>,
    ) -> Ty {
        let span = self.ast(env.ctx.file).expr(call_expr).span;
        let (call, mut generics, def_id, call_args, is_ctl_resume) =
            match self.resolve_call_callee(env, callee_id, args, expected, span, selected) {
                ResolvedCallee::EarlyReturn(ty) => return ty,
                ResolvedCallee::Callable {
                    call,
                    generics,
                    def_id,
                } => (call, generics, def_id, args, false),
                ResolvedCallee::ResumeCtl { call, k_def_id } => (
                    call,
                    HashMap::new(),
                    k_def_id,
                    args.get(1..).unwrap_or(&[]),
                    true,
                ),
            };

        if let Some(id) = def_id
            && self.hir.is_with_fn(id)
            && !env.flags.shadow
            && self.allowed_with_call_expr != Some((env.ctx.file, call_expr))
        {
            self.error(
                Code::E0624,
                span,
                format!(
                    "'with fn {}' must be invoked in a 'with' statement",
                    self.hir.definition(id).name.value
                ),
            );
        }

        if !env.flags.shadow
            && let Some(id) = def_id
            && self.is_static_init_def(id)
        {
            if self.allowed_static_init_expr != Some((env.ctx.file, call_expr)) {
                self.error(
                    Code::E0906,
                    span,
                    "static-slot constructors may only initialize a module-level 'let' binding",
                );
            } else if let Some(const_id) = self.allowed_static_init_const {
                self.static_init_constants.insert(const_id);
            }
        }

        let mut result = self.substitute_ty(&call.result, &generics);
        let has_meta = call.parameters.iter().any(|parameter| parameter.is_meta)
            || def_id.is_some_and(|id| self.is_meta_fn(id));
        let mut deferred_view = None;
        if let Some(expect) = expected
            && Self::ty_has_infer_or_effect_infer(&result)
        {
            let hint = if Self::ty_contains_refinement(&result) {
                Self::call_result_hint(&result)
            } else {
                result.clone()
            };
            // A slice view is established at the outer argument boundary.
            // Inferring T = []U8 now would reject e.g. unwrap(Ok(bytes))
            // before its real result could be borrowed as a view.
            if env.flags.slice_view_arg == Some(span)
                && let Ty::Infer(var) = self.normalize(&hint)
                && matches!(expect.base_ty(), Ty::Array(_))
            {
                self.infer.slice_hints.insert(var, expect.clone());
                deferred_view = Some(expect);
            } else {
                if let Ty::Infer(var) = expect
                    && matches!(hint.base_ty(), Ty::Array(_))
                    && let Some(view) = self.infer.slice_hints.get(var).cloned()
                {
                    self.bind_variable(*var, &view);
                }
                self.fits(env, &hint, expect);
            }
        }
        let is_variant = !is_ctl_resume
            && def_id.is_some_and(|id| {
                matches!(self.hir.definition(id).kind, DefinitionKind::Variant(_))
            });
        let variant_shorthand_handled = is_variant
            && (call_args.is_empty()
                && matches!(call.parameters.as_slice(), [parameter] if {
                    let norm = self.normalize(&parameter.ty);
                    norm == Ty::Unit || (matches!(norm, Ty::Infer(_)) && self.fits(env, &Ty::Unit, &norm))
                })
                || self.check_tuple_payload(
                    env,
                    call_args,
                    &call
                        .parameters
                        .iter()
                        .map(|p| p.ty.clone())
                        .collect::<Vec<_>>(),
                    span,
                )
                || self.check_packed_tuple_payload(env, call_args, &call.parameters, span));

        if variant_shorthand_handled {
            if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
                for arg in call_args {
                    if let Some(place) = self.resolve_place(env, arg.value) {
                        let mut to_repack: Vec<_> = env
                            .flow
                            .refinements
                            .unpacked
                            .iter()
                            .filter(|u| u.root == place.root && u.path.starts_with(&place.path))
                            .cloned()
                            .collect();
                        to_repack
                            .sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.cmp(b)));
                        let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                        for u in to_repack {
                            self.repack_place(
                                env,
                                &u,
                                arg_span,
                                "mutable invariant must be restored before passing object to call",
                            );
                        }
                    }
                }
            }
            return self.normalize(&result);
        }

        let bound = if let Some(id) = def_id
            && self
                .hir
                .intrinsic(id)
                .is_some_and(lang_hir::Intrinsic::is_structured_join)
        {
            let before = self.diagnostics.len();
            let (bound, output) = self.check_structured_join(
                env,
                id,
                &call,
                &mut generics,
                call_args,
                expected,
                span,
            );
            if output == Ty::Unknown && self.diagnostics.len() > before {
                // A malformed structure already has a slot-specific error.
                // In particular there is no remaining Jobs parameter to infer.
                return output;
            }
            result = output;
            bound
        } else {
            self.check_call_arguments(env, &call, &generics, def_id, call_args, span)
        };
        if let Some(view) = deferred_view
            && matches!(self.normalize(&result), Ty::Infer(_))
        {
            self.fits(env, &result, view);
        }
        if !env.flags.shadow
            && let Some(id) = def_id
            && self.hir.is_with_fn(id)
            && self.allowed_with_call_expr == Some((env.ctx.file, call_expr))
            && let Some(row) = self.call_with_effect_row(id, &generics)
        {
            if !row.concrete.is_empty() {
                // Keep each installed operation attached to its declaration,
                // even if substitution changes the lexical order of labels.
                let mut labels: Vec<_> = call
                    .with_effects
                    .iter()
                    .map(|label| self.substitute_effect_label(label, &generics))
                    .collect();
                for label in row.concrete {
                    if !labels.contains(&label) {
                        labels.push(label);
                    }
                }
                self.effects.with_call_effects.insert(span, labels);
            }
            if !row.vars.is_empty() {
                self.effects.with_call_effect_vars.insert(span, row.vars);
            }
        }
        if !env.flags.shadow
            && !is_ctl_resume
            && env.ctx.phase != crate::env::Phase::TypeEval
            && let Some(cid) = def_id
            && !generics.is_empty()
            && let Expr::Path(callee_path) = &self.ast(env.ctx.file).expr(callee_id).value
            && callee_path
                .segments
                .last()
                .is_some_and(|s| !s.arguments.is_empty())
        {
            self.check_redundant_call_generic_args(
                env,
                cid,
                &call,
                &generics,
                &bound.arg_by_formal,
                callee_path,
            );
        }
        let mutation_kind = if is_ctl_resume {
            CallMutationKind::General
        } else {
            self.classify_call_mutation(def_id)
        };

        // Pack/Unpack: repack any unpacked mutable-invariant object passed as an argument
        // (or nested inside a passed argument), or any externally observable / param / ^mut /
        // captured / defer-referenced unpacked object before a call that may re-enter or unwind.
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            for arg in call_args {
                if let Some(place) = self.resolve_place(env, arg.value) {
                    let mut to_repack: Vec<_> = env
                        .flow
                        .refinements
                        .unpacked
                        .iter()
                        .filter(|u| u.root == place.root && u.path.starts_with(&place.path))
                        .cloned()
                        .collect();
                    to_repack
                        .sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.cmp(b)));
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    for u in to_repack {
                        self.repack_place(
                            env,
                            &u,
                            arg_span,
                            "mutable invariant must be restored before passing object to call",
                        );
                    }
                }
            }
            let is_non_reentrant_leaf = !is_ctl_resume
                && def_id.is_some_and(|id| {
                    self.is_non_reentrant_leaf_fn(id, &call, &mut HashSet::new())
                });
            if !is_non_reentrant_leaf && !env.flow.refinements.unpacked.is_empty() {
                let defer_refs: HashSet<DefinitionId> = env
                    .frame
                    .active_defers
                    .iter()
                    .flat_map(|&de| {
                        let dspan = self.ast(env.ctx.file).expr(de).span;
                        self.hir.references_within(dspan).map(|(_, id)| id)
                    })
                    .collect();
                let mut to_repack: Vec<_> = env
                    .flow
                    .refinements
                    .unpacked
                    .iter()
                    .filter(|u| {
                        env.fn_ctx.param_defs.contains(&u.root)
                            || self.locals.shared_live.contains(&u.root)
                            || self.locals.captured_locals.contains(&u.root)
                            || defer_refs.contains(&u.root)
                    })
                    .cloned()
                    .collect();
                to_repack.sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.cmp(b)));
                for place in to_repack {
                    self.repack_place(
                        env,
                        &place,
                        span,
                        "mutable invariant must be restored before call that may re-enter or unwind",
                    );
                }
            }
        }

        // All supplied arguments have been checked in source order. Complete
        // static bindings in formal order before evaluating dependent guards.
        let callee_node = self.ast(env.ctx.file).expr(callee_id);
        let specialization = if (has_meta
            || self.proof_scratch.generic_inputs.contains_key(&span)
            || (!generics.is_empty() && env.ctx.phase == Phase::Runtime))
            && !env.flags.shadow
        {
            let application = crate::staging::Application {
                span,
                supplied: &bound.used,
                inputs: &bound.metadata,
            };
            if let Some(id) = def_id {
                self.prepare_meta_call(env, id, &generics, &application)
            } else if let Expr::Closure { params, .. } = &callee_node.value {
                Some(self.prepare_meta_parameters(
                    env,
                    env.clone(),
                    callee_node.span,
                    params,
                    false,
                    &application,
                ))
            } else {
                None
            }
        } else {
            None
        };
        let proof_bindings = specialization
            .as_ref()
            .map_or(&generics, |context| &context.env.generics.values);
        if has_meta && let Some(context) = &specialization {
            for (p, actual) in call.parameters.iter().zip(&bound.arg_by_formal) {
                if !p.ty.has_computed_type() {
                    continue;
                }
                let Some(actual) = actual else { continue };
                let arg_span = self.ast(env.ctx.file).expr(*actual).span;
                let Some(found) = self.types.get(&arg_span).cloned() else {
                    continue;
                };
                let expected = self.substitute_ty(&p.ty, proof_bindings);
                let expected =
                    self.reduce_computed_types(&expected, proof_bindings, &context.aliases, span);
                if self.require(env, arg_span, &found, &expected)
                    && Self::ty_contains_refinement(&expected)
                {
                    self.verify_ty_refinements(
                        env,
                        *actual,
                        &expected,
                        arg_span,
                        "argument does not satisfy specialized type",
                    );
                }
            }
        }
        // 1. Check static parameter proofs on pre-call DBM (mapped by formal index!).
        self.check_call_preconditions(
            env,
            &call,
            proof_bindings,
            def_id,
            &bound.arg_by_formal,
            span,
        );

        // 1a. For any assertion-like callee (`where -> param0`), record when `arg0` is
        // already statically proved true in the pre-call DBM so `@no(panic)` analysis
        // discharges unreachable panic paths generically without hardcoding `assert(true)`.
        if !env.flags.shadow
            && call.asserts_param_true(0)
            && let Some(Some(cond_expr)) = bound.arg_by_formal.first()
        {
            let mut negated_env = env.clone();
            self.relate(&mut negated_env, *cond_expr, false);
            if negated_env.flow.refinements.dbm.unsat {
                let cond_span = self.ast(env.ctx.file).expr(*cond_expr).span;
                self.proofs.proved_conditions.insert(cond_span, true);
            }
        }

        // 1b. Record call-site disjoint mut array index pairs (`mut xs[i]`, `mut xs[j]` with `i != j`).
        if !env.flags.shadow {
            self.record_disjoint_index_pairs(env, call_args);
        }

        let needs_entry_snaps = !env.flags.shadow
            && call.postconditions.iter().any(|p| {
                p.pred.as_ref().is_some_and(|pred| {
                    pred.any_atom(&mut |a| match a {
                        crate::solver::ProofAtom::Val(pp) | crate::solver::ProofAtom::Len(pp) => {
                            pp.is_entry
                        }
                        crate::solver::ProofAtom::Const(_)
                        | crate::solver::ProofAtom::QuantElem
                        | crate::solver::ProofAtom::QuantIdx => false,
                    })
                })
            });
        let entry_snaps = if needs_entry_snaps {
            self.snapshot_call_entry_atoms(env, &call, &bound.arg_by_formal)
        } else {
            HashMap::new()
        };

        let private_mut_len_effects = if !env.flags.shadow
            && let Some(id) = def_id
            && let Some(sum) = self.proof_scratch.private_fn_summaries.get(&id)
            && !sum.mut_param_len_effects.is_empty()
        {
            sum.mut_param_len_effects.clone()
        } else {
            Vec::new()
        };
        let mut private_len_snaps: Vec<(
            crate::solver::Place,
            crate::solver::Atom,
            crate::proofs::PostLenEffect,
        )> = Vec::new();
        for &(p_idx, effect) in &private_mut_len_effects {
            if let Some(Some(arg_expr)) = bound.arg_by_formal.get(p_idx)
                && let Some(place) = self.resolve_place_in(env.ctx.file, *arg_expr)
            {
                let snap = env.flow.refinements.dbm.fresh_call_snap();
                env.flow.refinements.dbm.add_eq(
                    snap.clone(),
                    crate::solver::Atom::Len(place.clone()),
                    0,
                );
                private_len_snaps.push((place, snap, effect));
            }
        }

        // 2. Sound call invalidation (including plain args containing writable/shared member schemas!).
        let is_effect_op = def_id.is_some_and(|id| self.hir.operation_effect(id).is_some());
        let is_ctl_transfer = is_ctl_resume
            || def_id
                .is_some_and(|id| self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::UnwindCtl));
        let pop_proved_nonempty = self.apply_call_invalidation(
            env,
            def_id,
            &call,
            mutation_kind,
            is_ctl_transfer,
            is_effect_op,
            call_args,
            &bound.arg_by_formal,
            span,
        );
        if pop_proved_nonempty && !env.flags.shadow {
            env.flow
                .refinements
                .call_proofs
                .entry(call_expr)
                .or_default()
                .push(crate::proofs::CallReturnProof {
                    pred: crate::solver::ProofPred::IsTag {
                        target: crate::proofs::ReturnAtom::SubjectVal(Vec::new()),
                        tag: "Some".into(),
                        negated: false,
                    },
                    is_payload: false,
                });
        }

        // Pack/Unpack: mutating a sub-field or `._` inner of a mutable-invariant ADT unpacks all
        // enclosing mutable-invariant prefixes.
        for arg in call_args {
            if matches!(arg.mode, Mode::Mut | Mode::Shared) {
                self.mark_unpacked_prefixes_in_expr(env, arg.value, false);
            }
        }

        // 3. Seed return static proofs AFTER call invalidation!
        if env.flags.shadow {
            if Self::ty_contains_refinement(&result) {
                result = Self::call_result_hint(&result);
            }
        } else {
            if let Some(id) = def_id
                && matches!(
                    self.hir.definition(id).kind,
                    DefinitionKind::Function | DefinitionKind::Primitive(_)
                )
            {
                if let Some(subst_ret) = self.seed_call_return_proofs(
                    env,
                    id,
                    proof_bindings,
                    &bound.arg_by_formal,
                    call_expr,
                ) {
                    result = subst_ret;
                }
                if needs_entry_snaps {
                    self.apply_callable_postconditions(
                        env,
                        &call,
                        &bound.arg_by_formal,
                        &entry_snaps,
                        call_expr,
                    );
                }
            } else if !call.postconditions.is_empty() {
                self.apply_callable_postconditions(
                    env,
                    &call,
                    &bound.arg_by_formal,
                    &entry_snaps,
                    call_expr,
                );
            }
            if !private_len_snaps.is_empty() {
                for (place, snap, effect) in &private_len_snaps {
                    let cur_len = crate::solver::Atom::Len(place.clone());
                    match effect {
                        crate::proofs::PostLenEffect::PreservesLen => {
                            env.flow.refinements.dbm.add_eq(cur_len, snap.clone(), 0);
                        }
                        crate::proofs::PostLenEffect::ExactDelta(delta) => {
                            env.flow
                                .refinements
                                .dbm
                                .add_eq(cur_len, snap.clone(), *delta);
                        }
                        crate::proofs::PostLenEffect::BoundedDelta {
                            min_delta,
                            max_delta,
                        } => {
                            if let Some(lo) = min_delta
                                && let Some(neg_lo) = lo.checked_neg()
                            {
                                env.flow.refinements.dbm.add_le(
                                    snap.clone(),
                                    cur_len.clone(),
                                    neg_lo,
                                );
                            }
                            if let Some(hi) = max_delta {
                                env.flow.refinements.dbm.add_le(cur_len, snap.clone(), *hi);
                            }
                        }
                        crate::proofs::PostLenEffect::ConstLen(c) => {
                            env.flow
                                .refinements
                                .dbm
                                .add_eq(cur_len, crate::solver::Atom::Zero, *c);
                        }
                        crate::proofs::PostLenEffect::PopWhenNonEmpty { .. } => {}
                    }
                }
                env.flow
                    .refinements
                    .dbm
                    .project_out(|a| private_len_snaps.iter().any(|(_, s, _)| s == a));
            }
            if !entry_snaps.is_empty() {
                env.flow.refinements.dbm.forget_temps();
            }
        }
        if result.has_via_members()
            && let Some(actual_mode) =
                self.infer_call_via_member_mode(env, &call, &bound.arg_by_formal)
        {
            result = Self::instantiate_via_member_modes(&result, actual_mode);
        }

        // A proved postcondition may discharge a whole linear container.
        // Keep this separate from facts at branch entry, which can share
        // the call's span (e.g. a match arm consisting of a single call).
        if !env.flags.shadow && !env.flow.refinements.dbm.unsat {
            for arg in call_args.iter().filter(|arg| arg.mode == Mode::Mut) {
                let Some(place) = self.resolve_place(env, arg.value) else {
                    continue;
                };
                if place.path.is_empty()
                    && let Some(ty) = self.bindings.get(&place.root).cloned()
                    && matches!(ty.base_ty(), Ty::Array(_))
                    && self.is_must_consume_ty(env, &ty)
                    && env
                        .flow
                        .refinements
                        .dbm
                        .exact(&crate::solver::Atom::Len(place.clone()))
                        == Some(0)
                {
                    let decl = self.hir.definition(place.root).name.span;
                    self.proofs
                        .drained_after_call
                        .entry(span)
                        .or_default()
                        .push(decl);
                }
            }
        }

        // 4. Effects, direct-only effect bounds, and built-in callee constraints.
        self.record_call_effects_and_constraints(
            env,
            CallEffectSite {
                call: &call,
                generics: &generics,
                def_id,
            },
            args,
            &bound.arg_by_formal,
            span,
        );
        self.validate_reflect_call(env, def_id, &bound.arg_by_formal, span);

        // 5. Generic staging & meta specialization.
        if !env.flags.shadow && !generics.is_empty() {
            self.generic_arguments.insert(span, generics.clone());
        }
        let result = if let Some(context) = specialization {
            self.specialize_meta_result(context, &result, span)
        } else {
            result
        };
        if env.ctx.phase == Phase::TypeEval
            && def_id.is_some_and(|id| self.is_meta_fn(id))
            && !self.staging.static_values.contains_key(&span)
        {
            let mut eval_env = env.clone();
            eval_env.flags.shadow = false;
            eval_env.flags.require_concrete_types = true;
            if let Ok(val) = self.evaluate_static(&eval_env, call_expr)
                && matches!(
                    val,
                    crate::Value::Bool(_)
                        | crate::Value::Int(_)
                        | crate::Value::F64(_)
                        | crate::Value::Str(_)
                        | crate::Value::Bytes(_)
                )
            {
                self.staging.static_values.insert(span, val);
            }
        }
        self.finalize(&result)
    }

    fn extract_via_member_mode(param_ty: &Ty, arg_ty: &Ty) -> Option<crate::MemberMode> {
        match (param_ty, arg_ty) {
            (Ty::Refined(p, _), a) => Self::extract_via_member_mode(p, a),
            (p, Ty::Refined(a, _)) => Self::extract_via_member_mode(p, a),
            (Ty::Array(pm), Ty::Array(am)) | (Ty::Map(_, pm), Ty::Map(_, am)) => {
                if pm.mode.mode == Mode::Via {
                    Some(crate::MemberMode {
                        variable: false,
                        mode: am.mode.mode,
                    })
                } else {
                    Self::extract_via_member_mode(&pm.ty, &am.ty)
                }
            }
            (Ty::Tuple(ps), Ty::Tuple(as_)) if ps.len() == as_.len() => {
                for (pm, am) in ps.iter().zip(as_) {
                    if pm.mode.mode == Mode::Via {
                        return Some(crate::MemberMode {
                            variable: false,
                            mode: am.mode.mode,
                        });
                    }
                    if let Some(m) = Self::extract_via_member_mode(&pm.ty, &am.ty) {
                        return Some(m);
                    }
                }
                None
            }
            (Ty::Record(pf, _), Ty::Record(af, _)) => {
                for (k, pm) in pf {
                    let Some(am) = af.get(k) else { continue };
                    if pm.mode.mode == Mode::Via {
                        return Some(crate::MemberMode {
                            variable: false,
                            mode: am.mode.mode,
                        });
                    }
                    if let Some(m) = Self::extract_via_member_mode(&pm.ty, &am.ty) {
                        return Some(m);
                    }
                }
                None
            }
            (Ty::Adt(pa), Ty::Adt(aa))
                if pa.definition == aa.definition && pa.arguments.len() == aa.arguments.len() =>
            {
                for (p, a) in pa.arguments.iter().zip(&aa.arguments) {
                    if let (crate::GenericValue::Type(pt), crate::GenericValue::Type(at)) = (p, a)
                        && let Some(m) = Self::extract_via_member_mode(pt, at)
                    {
                        return Some(m);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn instantiate_via_member_modes(ty: &Ty, actual: crate::MemberMode) -> Ty {
        let map_member = |m: &crate::Member| crate::Member {
            mode: if m.mode.mode == Mode::Via {
                actual
            } else {
                m.mode
            },
            ty: Self::instantiate_via_member_modes(&m.ty, actual),
        };
        match ty {
            Ty::Refined(base, refs) => Ty::Refined(
                Box::new(Self::instantiate_via_member_modes(base, actual)),
                refs.clone(),
            ),
            Ty::Array(m) => Ty::Array(Box::new(map_member(m))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(Self::instantiate_via_member_modes(k, actual)),
                Box::new(map_member(v)),
            ),
            Ty::Tuple(items) => Ty::Tuple(items.iter().map(map_member).collect()),
            Ty::Record(fields, open) => Ty::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), map_member(v)))
                    .collect(),
                *open,
            ),
            Ty::Adt(adt) => {
                let mut next = (**adt).clone();
                next.arguments = next
                    .arguments
                    .into_iter()
                    .map(|arg| match arg {
                        crate::GenericValue::Type(t) => crate::GenericValue::Type(
                            Self::instantiate_via_member_modes(&t, actual),
                        ),
                        other => other,
                    })
                    .collect();
                Ty::Adt(Arc::new(next))
            }
            _ => ty.clone(),
        }
    }

    fn infer_call_via_member_mode(
        &self,
        env: &Env,
        call: &Callable,
        arg_by_formal: &[Option<ExprId>],
    ) -> Option<crate::MemberMode> {
        let mut found: Option<crate::MemberMode> = None;
        for (param, arg_opt) in call.parameters.iter().zip(arg_by_formal) {
            let Some(arg_expr) = arg_opt else {
                continue;
            };
            if !param.ty.has_via_members() {
                continue;
            }
            let arg_span = self.ast(env.ctx.file).expr(*arg_expr).span;
            let Some(arg_ty) = self.types.get(&arg_span) else {
                continue;
            };
            let param_norm = self.normalize(&param.ty);
            let arg_norm = self.normalize(arg_ty);
            if let Some(m) = Self::extract_via_member_mode(&param_norm, &arg_norm) {
                found = Some(match found {
                    None => m,
                    Some(prev) if prev == m => prev,
                    Some(_) => crate::MemberMode {
                        variable: false,
                        mode: Mode::Via,
                    },
                });
            }
        }
        found
    }

    pub(super) fn resolve_call_callee(
        &mut self,
        env: &mut Env,
        callee_id: ExprId,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
        selected: Option<DefinitionId>,
    ) -> ResolvedCallee {
        let ast = self.ast(env.ctx.file);
        let callee = ast.expr(callee_id);
        let path = match &callee.value {
            Expr::Path(path) => Some(path),
            _ => None,
        };
        let def_id = selected.or_else(|| path.and_then(|p| self.resolve(p.span)));
        let effect_arguments = if let (Some(id), Some(path)) = (def_id, path) {
            let args = self.operation_instance(env, id, path);
            if !env.flags.shadow
                && let Some(label) = self.effects.operation_effects.get(&path.span)
            {
                env.flow.effects.effects_seen.insert(label.clone());
            }
            args
        } else {
            Default::default()
        };
        let (ty, generics) = if let Some(id) = def_id {
            let def = self.hir.definition(id);
            match def.kind {
                DefinitionKind::Primitive(phase) => {
                    if !env.flags.shadow {
                        if (phase == PrimitivePhase::Runtime && env.ctx.phase != Phase::Runtime)
                            || (phase == PrimitivePhase::Both && env.ctx.phase == Phase::TypeEval)
                        {
                            self.error(
                                Code::E0810,
                                callee.span,
                                if env.ctx.phase == Phase::TypeEval {
                                    "runtime fn cannot be called inside a type function; use a 'meta fn' or erased 'type' function (e.g. 'Len<...>', 'in(...)')"
                                } else {
                                    "runtime primitive called in static computation"
                                },
                            );
                        } else if phase == PrimitivePhase::Static && env.ctx.phase == Phase::Runtime
                        {
                            self.emit_missing_meta_prefix_error(callee.span, span);
                        }
                    }
                    if self
                        .hir
                        .intrinsic(id)
                        .is_some_and(lang_hir::Intrinsic::uses_declared_signature)
                    {
                        let type_args = path
                            .and_then(|p| p.segments.last())
                            .map_or(&[][..], |p| p.arguments.as_slice());
                        let generic = self.call_argument_types(env, id, type_args, span);
                        (Ty::Callable(self.declare_function(id)), generic)
                    } else {
                        if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ResumeCtl) {
                            let Some(first_arg) = args.first() else {
                                self.error(
                                    Code::E0314,
                                    span,
                                    "Ctl::resume requires a continuation argument",
                                );
                                return ResolvedCallee::EarlyReturn(Ty::Unknown);
                            };
                            let first_span = self.ast(env.ctx.file).expr(first_arg.value).span;
                            if first_arg.mode != Mode::Plain {
                                self.error(
                                    Code::E0406,
                                    first_span,
                                    "Ctl::resume takes a plain Ctl<...> continuation without an access mode",
                                );
                            }
                            let k_ty = self.expr(env, first_arg.value, None);
                            let k_def_id = match &self.ast(env.ctx.file).expr(first_arg.value).value
                            {
                                Expr::Path(p) => self.resolve(p.span),
                                _ => None,
                            };
                            if let Some(call) = self.extract_ctl_callable(&k_ty) {
                                return ResolvedCallee::ResumeCtl { call, k_def_id };
                            }
                            for arg in args.iter().skip(1) {
                                self.expr(env, arg.value, None);
                            }
                            let norm = self.normalize(&k_ty);
                            if !matches!(norm, Ty::Unknown | Ty::Infer(_)) {
                                self.error(
                                    Code::E0301,
                                    first_span,
                                    "Ctl::resume requires a Ctl<fn(...) -> ...> continuation",
                                );
                            }
                            return ResolvedCallee::EarlyReturn(Ty::Unknown);
                        }
                        return ResolvedCallee::EarlyReturn(self.primitive_call(
                            env,
                            self.hir.intrinsic(id),
                            &def.name.value,
                            args,
                            expected,
                            span,
                        ));
                    }
                }
                DefinitionKind::Type => {
                    for arg in args {
                        self.expr(env, arg.value, None);
                    }
                    let insert_span = Span::new(callee.span.file, callee.span.end, callee.span.end);
                    let fix = lang_source::fix::Fix {
                        id: format!(
                            "E0338:nominal_wrap:{}:{}",
                            callee.span.file.0, callee.span.end
                        ),
                        title: "Insert `::` for nominal wrapper construction".to_owned(),
                        safety: lang_source::fix::FixSafety::Safe,
                        kind: lang_source::fix::FixKind::SyntaxForm,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![lang_source::fix::TextEdit::new(insert_span, "::")],
                        delta: None,
                    };
                    self.error_diag(
                        lang_source::diag::Diagnostic::error(
                            Code::E0338,
                            callee.span,
                            "nominal construction requires 'Name::(...)' syntax",
                        )
                        .with_fix(fix),
                    );
                    return ResolvedCallee::EarlyReturn(Ty::Unknown);
                }
                DefinitionKind::Function => {
                    self.check_target_availability(env, id, callee.span, path);
                    let args = path
                        .and_then(|p| p.segments.last())
                        .map_or(&[][..], |p| p.arguments.as_slice());
                    let mut generic = self.call_argument_types(env, id, args, span);
                    generic.extend(effect_arguments);
                    let callable = self.declare_function(id);
                    if !env.flags.shadow && self.is_meta_fn(id) && env.ctx.phase == Phase::Runtime {
                        self.emit_missing_meta_prefix_error(callee.span, span);
                    }
                    if !env.flags.shadow && !self.is_meta_fn(id) {
                        if env.ctx.phase == Phase::TypeEval {
                            self.error(
                                Code::E0810,
                                callee.span,
                                "runtime fn cannot be called inside a type function; use a 'meta fn' or erased 'type' function",
                            );
                        } else if env.ctx.phase != Phase::Runtime
                            && !self.is_dual_phase_pure_fn(id, &callable)
                        {
                            self.error(
                                Code::E0810,
                                callee.span,
                                "impure or foreign runtime fn cannot be called in static computation",
                            );
                        }
                    }
                    (Ty::Callable(callable), generic)
                }
                _ => (
                    self.path_expr(
                        env,
                        path.unwrap_or_else(|| lang_source::ice!("resolved call without path")),
                        expected,
                        true,
                    ),
                    Default::default(),
                ),
            }
        } else if let Expr::Closure {
            params,
            obligations,
            body,
        } = &callee.value
        {
            (
                self.closure(env, (callee.span, params), obligations, *body, None),
                Default::default(),
            )
        } else {
            (self.expr(env, callee_id, None), Default::default())
        };
        self.types.insert(callee.span, ty.clone());
        let Ty::Callable(call) = self.normalize(&ty) else {
            for arg in args {
                self.expr(env, arg.value, None);
            }
            if ty != Ty::Unknown && ty != Ty::Never {
                let msg = if self.is_ctl_ty(env, &ty) {
                    "continuations are not directly callable; use 'Ctl::resume(k, ...)'"
                } else {
                    "expression is not callable"
                };
                self.error(Code::E0338, callee.span, msg);
            }
            return ResolvedCallee::EarlyReturn(Ty::Unknown);
        };
        ResolvedCallee::Callable {
            call,
            generics,
            def_id,
        }
    }

    fn is_non_reentrant_leaf_fn(
        &mut self,
        def_id: DefinitionId,
        call: &Callable,
        visiting: &mut HashSet<DefinitionId>,
    ) -> bool {
        if let Some(&cached) = self.proof_scratch.non_reentrant_leaf_cache.get(&def_id) {
            return cached;
        }
        let def = self.hir.definition(def_id);
        let is_named = matches!(
            def.kind,
            DefinitionKind::Function | DefinitionKind::Primitive(_)
        );
        let has_callback_or_effects = !call.effects.is_empty()
            || call.open_effects
            || !call.effect_vars.is_empty()
            || !call.effect_infers.is_empty()
            || call
                .parameters
                .iter()
                .any(|p| matches!(self.normalize(&p.ty).base_ty(), Ty::Callable(_)));
        let has_aliasing_or_capture = call.open_state
            || !call.state.is_empty()
            || call.parameters.iter().any(|p| p.mode == Mode::Shared);
        if !is_named
            || has_callback_or_effects
            || has_aliasing_or_capture
            || self.hir.decl_info(def_id).is_some()
            || self.hir.operation_effect(def_id).is_some()
        {
            self.proof_scratch
                .non_reentrant_leaf_cache
                .insert(def_id, false);
            return false;
        }
        if call.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic) {
            self.proof_scratch
                .non_reentrant_leaf_cache
                .insert(def_id, true);
            return true;
        }
        if matches!(def.kind, DefinitionKind::Primitive(_)) {
            let ok = self.hir.intrinsic(def_id) != Some(lang_hir::Intrinsic::Panic)
                && self.normalize(&call.result) != Ty::Never;
            self.proof_scratch
                .non_reentrant_leaf_cache
                .insert(def_id, ok);
            return ok;
        }
        if !visiting.insert(def_id) {
            return false;
        }
        let def_file = def.name.span.file;
        let body = def.stmt.and_then(|stmt| {
            if let lang_syntax::syntax::StmtKind::Function(fun) =
                &self.ast(def_file).stmt(stmt).value.kind
            {
                fun.body
            } else {
                None
            }
        });
        let ok = if let Some(body_id) = body {
            self.expr_is_non_reentrant_leaf(def_file, body_id, visiting)
        } else {
            // Bodyless non-foreign, non-effectful stdlib primitive/imported function:
            // conservative unless non-panicking (`@no(panic)` already returned true above).
            false
        };
        visiting.remove(&def_id);
        self.proof_scratch
            .non_reentrant_leaf_cache
            .insert(def_id, ok);
        ok
    }

    fn expr_is_non_reentrant_leaf(
        &mut self,
        file: lang_source::span::FileId,
        expr_id: ExprId,
        visiting: &mut HashSet<DefinitionId>,
    ) -> bool {
        use lang_syntax::visit::{AstVisitor, walk_expr};

        struct CallCollector<'a> {
            checker: &'a Checker<'a>,
            callees: Vec<Option<DefinitionId>>,
        }

        impl<'ast> AstVisitor<'ast> for CallCollector<'_> {
            fn visit_ty(
                &mut self,
                _ast: &'ast lang_syntax::syntax::Ast,
                _id: lang_syntax::syntax::TypeId,
            ) {
            }

            fn visit_expr(&mut self, ast: &'ast lang_syntax::syntax::Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Call { callee, .. } => {
                        let resolved = match &ast.expr(*callee).value {
                            Expr::Path(p) => self.checker.resolve(p.span),
                            _ => None,
                        };
                        self.callees.push(resolved);
                        walk_expr(self, ast, id);
                    }
                    Expr::Pipeline { value, target, .. } => {
                        self.visit_expr(ast, *value);
                        match &ast.expr(*target).value {
                            Expr::Call { callee, args } => {
                                let resolved = match &ast.expr(*callee).value {
                                    Expr::Path(p) => self.checker.resolve(p.span),
                                    _ => None,
                                };
                                self.callees.push(resolved);
                                for arg in args {
                                    self.visit_expr(ast, arg.value);
                                }
                            }
                            Expr::Path(p) => {
                                self.callees.push(self.checker.resolve(p.span));
                            }
                            _ => {
                                self.callees.push(None);
                                self.visit_expr(ast, *target);
                            }
                        }
                    }
                    Expr::Closure { .. } | Expr::Meta(_) => {}
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut collector = CallCollector {
            checker: self,
            callees: Vec::new(),
        };
        collector.visit_expr(self.ast(file), expr_id);
        for callee in collector.callees {
            let Some(cid) = callee else {
                return false;
            };
            if matches!(
                self.hir.definition(cid).kind,
                DefinitionKind::Variant(_) | DefinitionKind::Type
            ) {
                continue;
            }
            let Some(csig) = self.callables.get(&cid).cloned() else {
                return false;
            };
            if !self.is_non_reentrant_leaf_fn(cid, &csig, visiting) {
                return false;
            }
        }
        true
    }

    pub(super) fn check_redundant_call_generic_args(
        &mut self,
        env: &Env,
        def_id: DefinitionId,
        call: &Callable,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        arg_by_formal: &[Option<ExprId>],
        callee_path: &lang_syntax::syntax::Path,
    ) {
        let Some(last_seg) = callee_path.segments.last() else {
            return;
        };
        let callee_path_span = callee_path.span;
        fn ty_has_refinement_or_special(ty: &Ty) -> bool {
            match ty {
                Ty::Refined(..) | Ty::Literal(_) | Ty::F32 | Ty::Infer(_) | Ty::Unknown => true,
                Ty::Array(inner) => ty_has_refinement_or_special(&inner.ty),
                Ty::Set(inner) => ty_has_refinement_or_special(inner),
                Ty::Tuple(items) => items.iter().any(|m| ty_has_refinement_or_special(&m.ty)),
                Ty::Record(fields, _) => {
                    fields.values().any(|f| ty_has_refinement_or_special(&f.ty))
                }
                Ty::Map(k, v) => {
                    ty_has_refinement_or_special(k) || ty_has_refinement_or_special(&v.ty)
                }
                Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                    crate::GenericValue::Type(t) => ty_has_refinement_or_special(t),
                    crate::GenericValue::Data(_) | crate::GenericValue::Effects(_) => false,
                }),
                Ty::Callable(c) => {
                    c.parameters
                        .iter()
                        .any(|p| ty_has_refinement_or_special(&p.ty))
                        || ty_has_refinement_or_special(&c.result)
                }
                Ty::Projection(base, _) => ty_has_refinement_or_special(base),
                Ty::Domain(members) => members.iter().any(ty_has_refinement_or_special),
                _ => false,
            }
        }

        fn collect_inferable_params(ty: &Ty, out: &mut HashSet<DefinitionId>) {
            match ty {
                Ty::Param(id) => {
                    out.insert(*id);
                }
                Ty::Refined(inner, _) | Ty::Set(inner) => {
                    collect_inferable_params(inner, out);
                }
                Ty::Array(inner) => {
                    collect_inferable_params(&inner.ty, out);
                }
                Ty::Tuple(items) => {
                    for item in items {
                        collect_inferable_params(&item.ty, out);
                    }
                }
                Ty::Record(fields, _) => {
                    for f in fields.values() {
                        collect_inferable_params(&f.ty, out);
                    }
                }
                Ty::Map(k, v) => {
                    collect_inferable_params(k, out);
                    collect_inferable_params(&v.ty, out);
                }
                Ty::Adt(adt) => {
                    for arg in &adt.arguments {
                        if let crate::GenericValue::Type(t) = arg {
                            collect_inferable_params(t, out);
                        }
                    }
                }
                Ty::Callable(c) => {
                    for p in &c.parameters {
                        collect_inferable_params(&p.ty, out);
                    }
                    collect_inferable_params(&c.result, out);
                }
                _ => {}
            }
        }

        fn expr_may_need_expected_type(
            checker: &Checker<'_>,
            file: lang_source::span::FileId,
            expr_id: ExprId,
        ) -> bool {
            let ast = checker.ast(file);
            match &ast.expr(expr_id).value {
                Expr::Closure { .. } | Expr::Accessor(_) => true,
                Expr::Literal(lit) => lit.kind == lang_syntax::syntax::LiteralKind::F64,
                Expr::Array(items) => {
                    items.is_empty()
                        || items
                            .iter()
                            .any(|&e| expr_may_need_expected_type(checker, file, e))
                }
                Expr::Map(entries) => {
                    entries.is_empty()
                        || entries.iter().any(|&(k, v)| {
                            expr_may_need_expected_type(checker, file, k)
                                || expr_may_need_expected_type(checker, file, v)
                        })
                }
                Expr::Tuple(items) => items
                    .iter()
                    .any(|&e| expr_may_need_expected_type(checker, file, e)),
                Expr::Record { fields, .. } => fields.iter().any(|f| {
                    f.explicit_value()
                        .is_some_and(|v| expr_may_need_expected_type(checker, file, v))
                }),
                Expr::Path(p) => checker.resolve(p.span).is_some_and(|id| {
                    let def = checker.hir.definition(id);
                    matches!(def.kind, DefinitionKind::Variant(_))
                        || (def.kind == DefinitionKind::Function && def.stmt.is_some_and(|s| {
                            matches!(
                                &checker.ast(def.name.span.file).stmt(s).value.kind,
                                lang_syntax::syntax::StmtKind::Function(f) if !f.generics.is_empty()
                            )
                        }))
                }),
                Expr::Call { callee, args } => {
                    let callee_needs = match &ast.expr(*callee).value {
                        Expr::Path(p) => checker.resolve(p.span).is_some_and(|id| {
                            let def = checker.hir.definition(id);
                            matches!(def.kind, DefinitionKind::Variant(_))
                                || (def.kind == DefinitionKind::Function
                                    && def.stmt.is_some_and(|s| {
                                        matches!(
                                            &checker.ast(def.name.span.file).stmt(s).value.kind,
                                            lang_syntax::syntax::StmtKind::Function(f)
                                                if !f.generics.is_empty()
                                                    && p.segments.last().is_none_or(|seg| seg.arguments.is_empty())
                                        )
                                    }))
                        }),
                        _ => false,
                    };
                    callee_needs
                        || args
                            .iter()
                            .any(|a| expr_may_need_expected_type(checker, file, a.value))
                }
                Expr::Wrap { path, args } => {
                    path.segments
                        .last()
                        .is_none_or(|seg| seg.arguments.is_empty())
                        || args
                            .iter()
                            .any(|a| expr_may_need_expected_type(checker, file, a.value))
                }
                _ => false,
            }
        }

        let def = self.hir.definition(def_id);
        if def.kind != DefinitionKind::Function {
            return;
        }
        let Some(stmt) = def.stmt else { return };
        let lang_syntax::syntax::StmtKind::Function(fun) =
            &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return;
        };
        if fun.generics.is_empty()
            || last_seg.arguments.len() != fun.generics.len()
            || call.parameters.iter().any(|p| p.is_meta)
        {
            return;
        }
        if !last_seg
            .arguments
            .iter()
            .all(|a| matches!(a, lang_syntax::syntax::GenericArg::Type(_)))
        {
            return;
        }
        let mut gp_ids = Vec::with_capacity(fun.generics.len());
        for gp in &fun.generics {
            if gp.is_effect || super::super::forms::is_value_generic_param(gp) {
                return;
            }
            let Some(pid) = self.resolve(gp.name.span) else {
                return;
            };
            let Some(crate::GenericValue::Type(resolved)) = generics.get(&pid) else {
                return;
            };
            let norm = self.normalize(resolved);
            if ty_has_refinement_or_special(&norm) {
                return;
            }
            gp_ids.push(pid);
        }

        let mut determined = HashSet::new();
        for (formal_idx, opt_arg) in arg_by_formal.iter().enumerate() {
            let Some(arg_expr) = opt_arg else { continue };
            let Some(param) = call.parameters.get(formal_idx) else {
                continue;
            };
            if param.is_meta || expr_may_need_expected_type(self, env.ctx.file, *arg_expr) {
                continue;
            }
            let arg_span = self.ast(env.ctx.file).expr(*arg_expr).span;
            let Some(raw_arg_ty) = self.types.get(&arg_span) else {
                continue;
            };
            let norm_arg = self.normalize(raw_arg_ty);
            let sub_param = self.substitute_ty(&param.ty, generics);
            let norm_param = self.normalize(&sub_param);
            if norm_arg != norm_param {
                continue;
            }
            collect_inferable_params(&param.ty, &mut determined);
        }

        if gp_ids.iter().all(|pid| determined.contains(pid))
            && last_seg.name.span.end < callee_path_span.end
        {
            let gen_span = Span::new(
                callee_path_span.file,
                last_seg.name.span.end,
                callee_path_span.end,
            );
            self.proofs.redundant_generic_args.insert(gen_span);
        }
    }

    pub(super) fn emit_missing_meta_prefix_error(&mut self, callee_span: Span, call_span: Span) {
        let insert_span = Span::new(call_span.file, call_span.start, call_span.start);
        let fix = lang_source::fix::Fix {
            id: format!("E0810:meta_prefix:{}:{}", call_span.file.0, call_span.start),
            title: "Wrap the call in `meta(...)`".to_owned(),
            safety: lang_source::fix::FixSafety::Safe,
            kind: lang_source::fix::FixKind::SyntaxForm,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![
                lang_source::fix::TextEdit::new(insert_span, "meta("),
                lang_source::fix::TextEdit::new(
                    Span::new(call_span.file, call_span.end, call_span.end),
                    ")",
                ),
            ],
            delta: None,
        };
        self.error_diag(
            lang_source::diag::Diagnostic::error(
                Code::E0810,
                callee_span,
                "calling a meta fn in runtime code requires 'meta(...)'",
            )
            .with_fix(fix),
        );
    }
}
