use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, PrimitivePhase};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, ExprId, Mode};

use crate::{
    AdtKind, Callable, Member, Parameter, Ty,
    check::{Checker, Env, ImplicitExits, Phase, substitute, unknown_callable},
};

enum ResolvedCallee {
    EarlyReturn(Ty),
    Callable {
        call: Arc<Callable>,
        generics: HashMap<DefinitionId, crate::GenericValue>,
        def_id: Option<DefinitionId>,
    },
}

struct BoundCallArgs {
    used: Vec<bool>,
    arg_by_formal: Vec<Option<ExprId>>,
    metadata: BTreeMap<usize, crate::staging::StaticInput>,
}

struct CallEffectSite<'a> {
    call: &'a Callable,
    generics: &'a HashMap<DefinitionId, crate::GenericValue>,
    def_id: Option<DefinitionId>,
    result: &'a Ty,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum CallMutationKind {
    ArrayPush,
    ArrayInsert,
    ArraySwap,
    ArrayPopOrRemove,
    ArrayClear,
    MapInsert,
    MapRemove,
    MapPopEntry,
    MapClear,
    LengthPreserving,
    General,
}

impl Checker<'_> {
    pub(super) fn propagate(&mut self, env: &mut Env, actual: Ty, span: Span) -> Ty {
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            let mut exit_env = env.clone();
            let defers = exit_env.frame.active_defers.clone();
            for defer_expr in defers {
                self.invalidate_loop_mutations(&mut exit_env, defer_expr);
            }
            self.repack_all_unpacked(
                &mut exit_env,
                span,
                "mutable invariant not restored before '?' early exit",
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
                    self.fits(env, &error, target) || self.sum_subset(env, &error, target)
                })
            {
                self.error(
                    Code::E0713,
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
                    Code::E0713,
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

    pub(super) fn check_return(&mut self, env: &mut Env, value: Option<ExprId>, span: Span) {
        let target = env.fn_ctx.expected_return.clone();
        let actual = value.map_or(Ty::Unit, |value| self.expr(env, value, target.as_ref()));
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
        if !env.flags.shadow
            && !env.flow.refinements.dbm.unsat
            && !env.fn_ctx.draft_params.is_empty()
        {
            let mut exit_env = env.clone();
            let defers = exit_env.frame.active_defers.clone();
            for defer_expr in defers {
                self.invalidate_loop_mutations(&mut exit_env, defer_expr);
            }
            let draft_params = exit_env.fn_ctx.draft_params.clone();
            self.verify_draft_param_invariants(&mut exit_env, &draft_params, span);
        }
        self.verify_fn_return_proofs(env, value, span);
    }

    fn verify_draft_param_invariants(
        &mut self,
        env: &mut Env,
        draft_params: &[(DefinitionId, Ty)],
        span: Span,
    ) {
        for (draft_id, inner_ty) in draft_params {
            let inner_norm = self.normalize(inner_ty);
            if let Ty::Adt(adt) = &inner_norm
                && self.has_type_invariants(adt.definition)
            {
                self.verify_type_invariants(
                    env,
                    adt,
                    crate::proofs::ProofArgVal::Place(crate::dbm::Place::local(*draft_id)),
                    span,
                );
            } else if let Ty::Record(fields, _) = &inner_norm
                && inner_norm.is_sigma_record()
            {
                let base_place = crate::dbm::Place::local(*draft_id);
                let dbm = env.flow.refinements.dbm.clone();
                for (fname, member) in fields {
                    let inst_ty = member.ty.instantiate_self_fields(&base_place);
                    if Self::ty_contains_refinement(&self.normalize(&inst_ty)) {
                        let mut fplace = base_place.clone();
                        fplace.path.push(crate::dbm::PathStep::Field(fname.clone()));
                        self.verify_ty_refinements_on_atom(
                            env,
                            &dbm,
                            crate::dbm::Atom::Val(fplace),
                            None,
                            &inst_ty,
                            crate::proofs::ProofReport {
                                report_span: span,
                                guard_span: span,
                                msg_prefix: "derive exit violates dependent record field refinement",
                                failure_code: Code::E0323,
                            },
                        );
                    }
                }
            }
        }
    }

    fn infer_closure_result(
        &mut self,
        env: &Env,
        body: Ty,
        exits: ImplicitExits,
        span: Span,
    ) -> Ty {
        let result = exits
            .returns
            .into_iter()
            .fold(body, |result, (at, returned)| {
                self.join(env, at, result, returned)
            });
        let result = self.normalize(&result);
        if exits.errors.is_empty() && !exits.none {
            return result;
        }
        if exits.none {
            if exits.errors.is_empty() {
                let fresh = self.fresh();
                let target = self.make_option(fresh);
                if self.fits(env, &result, &target) {
                    return self.normalize(&target);
                }
            }
        } else {
            let mut errors = exits
                .errors
                .iter()
                .map(|ty| self.normalize(ty))
                .collect::<Vec<_>>();
            let mut greatest = None;
            // A candidate must dominate every error originating at a propagation site.
            // Distinct nominal types with equal tag sets are still separate candidates.
            while let Some(candidate) = errors.pop() {
                if exits.errors.iter().all(|ty| {
                    let ty = self.normalize(ty);
                    ty == candidate || self.sum_subset(env, &ty, &candidate)
                }) {
                    if greatest
                        .as_ref()
                        .is_some_and(|previous| previous != &candidate)
                    {
                        greatest = None;
                        break;
                    }
                    greatest = Some(candidate);
                }
            }
            if let Some(error) = greatest {
                let fresh = self.fresh();
                let target = self.make_result(fresh, error);
                if self.fits(env, &result, &target) {
                    return self.normalize(&target);
                }
            }
        }
        self.error(
            Code::E0344,
            span,
            "cannot infer a fallible closure result from these propagation sites",
        );
        Ty::Unknown
    }

    pub(super) fn closure(
        &mut self,
        env: &Env,
        (span, params): (Span, &[syntax::Parameter]),
        obligations: &syntax::Obligations,
        body: ExprId,
        expected: Option<&Ty>,
    ) -> Ty {
        let expected_call = if let Some(Ty::Callable(call)) = expected {
            Some(call)
        } else {
            None
        };
        let expected_tf = if let Some(Ty::TypeFn { params, result }) = expected {
            Some((params.as_slice(), result.as_ref()))
        } else {
            None
        };
        let mut local = env.clone();
        // Closures may be invoked after outer live/var bindings are mutated; wipe all outer live facts.
        local
            .flow
            .refinements
            .options
            .retain(|p, _| !self.locals.live.contains(&p.root));
        local.flow.refinements.dbm.forget_matching(|a| match a {
            crate::dbm::Atom::Val(p) | crate::dbm::Atom::Len(p) => {
                self.locals.live.contains(&p.root)
            }
            _ => false,
        });
        local.flow.refinements.call_proofs.clear();
        local.frame.recur_frame = None;
        if params.iter().any(|param| param.mode == Mode::Via) {
            local.flags.mode_scope = Some(true);
        }
        if env.ctx.phase == Phase::Runtime && params.iter().any(|param| param.is_meta) {
            local.frame.staging_owner = Some(span);
        }
        local.fn_ctx_mut().expected_return = expected_call
            .map(|sig| sig.result.clone())
            .or_else(|| expected_tf.map(|(_, res)| res.clone()));
        local.fn_ctx_mut().current_fn = None;
        local.fn_ctx_mut().inferred_return = None;
        local.fn_ctx_mut().return_scope = Some(self.ast(env.ctx.file).expr(body).span);
        local.fn_ctx_mut().return_proofs.clear();
        local.fn_ctx_mut().exit_where_proofs.clear();
        local.fn_ctx_mut().active_handler_return_proofs = None;
        let pending_cb_proofs =
            std::mem::take(&mut self.proof_scratch.pending_closure_param_proofs);
        let pending_handler = self.proof_scratch.pending_handler_proofs.take();
        local.flags.checking_fn_tail = false;
        local.frame.active_defers.clear();
        let mut parameters = Vec::new();
        let mut closure_param_ids: Vec<Option<lang_hir::DefinitionId>> = Vec::new();
        let mut closure_explicit_guards: Vec<(usize, syntax::Path)> = Vec::new();
        for (index, item) in params.iter().enumerate() {
            if item.is_meta {
                self.declare_meta_key(&mut local, item);
            }
            let expected_param = expected_call.and_then(|sig| sig.parameters.get(index));
            let ty = if let Some(ty) = item.ty {
                self.type_expr(&mut local, ty)
            } else if let Some(first_guard) = item.guards.first() {
                self.guard_return(&local, first_guard)
            } else if let Some(param) = expected_param {
                param.ty.clone()
            } else if let Some(tf_param_ty) = expected_tf.and_then(|(ps, _)| ps.get(index)) {
                tf_param_ty.clone()
            } else {
                self.fresh()
            };
            for guard in &item.guards {
                closure_explicit_guards.push((index, guard.clone()));
            }
            if let Some(pattern) = item.pattern {
                self.pattern(&mut local, pattern, &ty);
                let mut ids = Vec::new();
                self.collect_pattern_defs(&local, pattern, &mut ids);
                closure_param_ids.push(if let [only] = ids.as_slice() {
                    Some(*only)
                } else {
                    None
                });
                for id in &ids {
                    if let Some(bound_ty) = self.bindings.get(id).cloned() {
                        self.seed_type_invariants(
                            &mut local,
                            &crate::dbm::Place::local(*id),
                            &bound_ty,
                        );
                    }
                }
                if let [param_id] = ids.as_slice() {
                    for p in pending_cb_proofs.iter().filter(|p| p.cb_param_idx == index) {
                        let mut scratch = local.flow.refinements.dbm.clone();
                        let mut arg_vals = Vec::with_capacity(1 + p.extra.len());
                        arg_vals.push(crate::proofs::ProofArgVal::Place(crate::dbm::Place::local(
                            *param_id,
                        )));
                        let mut ok = true;
                        for opt in &p.extra {
                            if let Some(a) = opt {
                                if let Some(v) = self.eval_callee_guard_arg(
                                    env,
                                    p.def_file,
                                    *a,
                                    &p.formal_to_caller,
                                ) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            } else {
                                arg_vals.push(crate::proofs::ProofArgVal::Const(0));
                            }
                        }
                        if ok
                            && let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                &local,
                                &mut scratch,
                                p.tf_id,
                                &arg_vals,
                            )
                        {
                            scratch.assume(&pred);
                            scratch.forget_temps();
                            local.flow.refinements.dbm = scratch;
                        }
                    }
                }
            } else if let Some(name) = &item.name {
                self.define_name(name, ty.clone());
                let resolved = self.resolve(name.span);
                closure_param_ids.push(resolved);
                if let Some(id) = resolved {
                    self.seed_type_invariants(&mut local, &crate::dbm::Place::local(id), &ty);
                }
            } else {
                closure_param_ids.push(None);
            }
            if let Some(default) = item.default {
                if item.is_meta {
                    let mut meta_env = local.clone();
                    meta_env.ctx.phase = Phase::MetaValue;
                    self.expect(&mut meta_env, default, &ty);
                } else {
                    self.expect(&mut local, default, &ty);
                }
            }
            let is_wildcard = item.name.as_ref().is_some_and(|name| name.value == "_")
                || item.pattern.is_some_and(|pat| {
                    matches!(
                        self.ast(env.ctx.file).pattern(pat).value,
                        syntax::Pattern::Wildcard
                    )
                });
            let mode = if item.mode == Mode::Plain
                && is_wildcard
                && expected_param.is_some_and(|param| {
                    param.mode == Mode::New
                        && matches!(self.normalize(&param.ty), Ty::Callable(c) if c.is_ctl)
                }) {
                Mode::New
            } else {
                item.mode
            };
            parameters.push(Parameter {
                label: item.name.as_ref().map(|name| name.value.clone()),
                mode,
                ty,
                optional: item.default.is_some(),
                is_meta: item.is_meta,
            });
        }
        if parameters.iter().any(|param| param.ty.has_via_members()) {
            local.flags.mode_scope = Some(true);
        }
        // Check & seed explicit closure parameter proofs and collect them into `closure_preconditions`.
        let mut closure_preconditions = Vec::new();
        if !closure_explicit_guards.is_empty() {
            let mut param_locals = std::collections::HashMap::new();
            for (idx, opt_id) in closure_param_ids.iter().enumerate() {
                if let Some(pid) = opt_id {
                    param_locals.insert(
                        *pid,
                        crate::proofs::TfLocal::Place(crate::dbm::ProofPlace {
                            param_idx: idx,
                            path: Vec::new(),
                            is_entry: false,
                        }),
                    );
                }
            }
            for (idx, guard) in &closure_explicit_guards {
                if let Some(param) = parameters.get(*idx) {
                    let norm_ty = self.normalize(&param.ty);
                    self.check_guard(&mut local, guard, &norm_ty);
                }
                if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                    && let Some(Some(pid)) = closure_param_ids.get(*idx)
                {
                    let mut scratch = local.flow.refinements.dbm.clone();
                    let mut arg_vals = Vec::with_capacity(1 + extra.len());
                    arg_vals.push(crate::proofs::ProofArgVal::Place(crate::dbm::Place::local(
                        *pid,
                    )));
                    for opt in extra {
                        arg_vals.push(crate::proofs::ast_arg_to_proof_val(opt));
                    }
                    if let Ok(Some(pred)) =
                        self.lower_and_instantiate_proof(&local, &mut scratch, tf_id, &arg_vals)
                    {
                        scratch.assume(&pred);
                        scratch.forget_temps();
                        local.flow.refinements.dbm = scratch;
                    }
                }
                let subject = crate::proofs::TfLocal::Place(crate::dbm::ProofPlace {
                    param_idx: *idx,
                    path: Vec::new(),
                    is_entry: false,
                });
                closure_preconditions.push(self.export_single_guard(
                    env.ctx.file,
                    guard,
                    subject,
                    &param_locals,
                    false,
                ));
            }
        } else if let Some(exp_call) = expected_call {
            self.seed_closure_expected_preconditions(&mut local, exp_call, &closure_param_ids);
            closure_preconditions = exp_call.preconditions.clone();
        }
        if let Some(pending) = &pending_handler {
            self.seed_handler_closure_proofs(&mut local, pending, &closure_param_ids);
        }
        let infer_result = local.fn_ctx.expected_return.is_none();
        if infer_result {
            local.fn_ctx_mut().inferred_return = Some(self.implicit_exits.len());
            self.implicit_exits.push(ImplicitExits::default());
        }
        let draft_params: Vec<(DefinitionId, Ty)> = parameters
            .iter()
            .zip(&closure_param_ids)
            .filter_map(|(param, opt_id)| {
                let draft_id = (*opt_id)?;
                if let Ty::Draft(inner) = self.normalize(&param.ty) {
                    Some((draft_id, *inner))
                } else {
                    None
                }
            })
            .collect();
        local.fn_ctx_mut().draft_params = draft_params.clone();
        let target = local.fn_ctx.expected_return.clone();
        let result = self.expr(&mut local, body, target.as_ref());
        // Re-verify static type invariants on `Derived<T>` parameters at `derive` closure exit.
        if !local.flags.shadow && !local.flow.refinements.dbm.unsat && !draft_params.is_empty() {
            let body_span = self.ast(env.ctx.file).expr(body).span;
            self.verify_draft_param_invariants(&mut local, &draft_params, body_span);
        }
        let closure_postconditions = if let Some(exp_call) = expected_call
            && !exp_call.postconditions.is_empty()
        {
            self.verify_closure_expected_postconditions(&local, exp_call, &closure_param_ids, body);
            exp_call.postconditions.clone()
        } else {
            self.summarize_closure_postconditions(&local, &closure_param_ids, body)
        };
        let result = if infer_result {
            let exits = self.implicit_exits.pop().unwrap_or_else(|| {
                lang_source::ice!("missing inference state for the current closure")
            });
            self.infer_closure_result(
                &local,
                result,
                exits,
                self.ast(env.ctx.file).expr(body).span,
            )
        } else {
            result
        };
        let (effects, effect_vars) = if obligations.effects.is_empty() {
            let mut used: Vec<_> = local
                .flow
                .effects
                .effects_seen
                .difference(&env.flow.effects.effects_seen)
                .cloned()
                .collect();
            used.sort();
            let mut vars: Vec<_> = local
                .flow
                .effects
                .effect_vars_seen
                .difference(&env.flow.effects.effect_vars_seen)
                .copied()
                .collect();
            vars.sort();
            (used, vars)
        } else {
            let row = self.effect_row_from_paths(&mut local, &obligations.effects);
            (row.concrete, row.vars)
        };
        let open_effects = obligations.open_effects
            || (!env.flow.effects.open_effects_seen && local.flow.effects.open_effects_seen);
        let direct_open_effects = obligations.direct_open_effects
            || (!open_effects
                && !env.flow.effects.direct_open_effects_seen
                && local.flow.effects.direct_open_effects_seen);
        let mut mv = HashSet::new();
        let mut rc = HashSet::new();
        let mut ho = false;
        self.collect_loop_mutations(&local, body, &mut mv, &mut rc, &mut ho);
        let is_outer_live = |id: &lang_hir::DefinitionId| {
            self.locals.live.contains(id) && {
                let s = self.hir.definition(*id).name.span;
                !(s.file == span.file && s.start >= span.start && s.end <= span.end)
            }
        };
        let body_span = self.ast(env.ctx.file).expr(body).span;
        let mutates_outer = mv.iter().any(is_outer_live)
            || rc.iter().any(is_outer_live)
            || (ho
                && self
                    .hir
                    .references_within(body_span)
                    .into_iter()
                    .any(|(_, id)| is_outer_live(&id)));
        let state = if mutates_outer {
            vec!["up".to_string()]
        } else {
            Vec::new()
        };
        if env.ctx.phase == Phase::TypeEval
            && expected_call.is_none()
            && effects.is_empty()
            && effect_vars.is_empty()
            && !open_effects
            && !direct_open_effects
            && state.is_empty()
        {
            return Ty::TypeFn {
                params: parameters.into_iter().map(|p| p.ty).collect(),
                result: Box::new(result),
            };
        }
        Ty::Callable(Arc::new(Callable {
            parameters,
            result,
            effects,
            effect_vars,
            effect_infers: Vec::new(),
            open_effects,
            direct_open_effects,
            state,
            preconditions: closure_preconditions,
            postconditions: closure_postconditions,
            ..unknown_callable()
        }))
    }

    pub(crate) fn collect_open_callback_effects_seen(
        &mut self,
        env: &mut Env,
        formal_ty: &Ty,
        actual_ty: &Ty,
    ) {
        let formal = self.normalize(formal_ty);
        let actual = self.normalize(actual_ty);
        match (&formal, &actual) {
            (Ty::Callable(f), Ty::Callable(a)) if f.open_effects || f.direct_open_effects => {
                for eff in a
                    .effects
                    .iter()
                    .flat_map(|eff| self.expand_pure_spread_effect(eff))
                {
                    if !f.effects.iter().any(|cov| self.effect_covers(cov, &eff)) {
                        env.flow.effects.effects_seen.insert(eff);
                    }
                }
                for &var in &a.effect_vars {
                    if !f.effect_vars.contains(&var) {
                        env.flow.effects.effect_vars_seen.insert(var);
                    }
                }
                if a.open_effects {
                    env.flow.effects.open_effects_seen = true;
                } else if a.direct_open_effects {
                    env.flow.effects.direct_open_effects_seen = true;
                }
            }
            (Ty::Array(fm), Ty::Array(am)) => {
                self.collect_open_callback_effects_seen(env, &fm.ty, &am.ty);
            }
            (Ty::Map(fk, fv), Ty::Map(ak, av)) => {
                self.collect_open_callback_effects_seen(env, fk, ak);
                self.collect_open_callback_effects_seen(env, &fv.ty, &av.ty);
            }
            (Ty::Tuple(fs), Ty::Tuple(as_)) => {
                for (fm, am) in fs.iter().zip(as_) {
                    self.collect_open_callback_effects_seen(env, &fm.ty, &am.ty);
                }
            }
            (Ty::Record(ff, _), Ty::Record(af, _)) => {
                for (k, fm) in ff {
                    if let Some(am) = af.get(k) {
                        self.collect_open_callback_effects_seen(env, &fm.ty, &am.ty);
                    }
                }
            }
            (Ty::Adt(fa), Ty::Adt(aa)) if fa.definition == aa.definition => {
                for (fg, ag) in fa.arguments.iter().zip(&aa.arguments) {
                    if let (crate::GenericValue::Type(ft), crate::GenericValue::Type(at)) = (fg, ag)
                    {
                        self.collect_open_callback_effects_seen(env, ft, at);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn call(
        &mut self,
        env: &mut Env,
        call_expr: ExprId,
        callee_id: ExprId,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let (call, generics, def_id) =
            match self.resolve_call_callee(env, callee_id, args, expected, span) {
                ResolvedCallee::EarlyReturn(ty) => return ty,
                ResolvedCallee::Callable {
                    call,
                    generics,
                    def_id,
                } => (call, generics, def_id),
            };

        let mut result = substitute(&call.result, &generics);
        let has_meta = call.parameters.iter().any(|parameter| parameter.is_meta);
        if let Some(expect) = expected {
            self.fits(env, &result, expect);
        }
        let is_variant = def_id
            .is_some_and(|id| matches!(self.hir.definition(id).kind, DefinitionKind::Variant(_)));
        let variant_shorthand_handled = is_variant
            && (args.is_empty()
                && matches!(call.parameters.as_slice(), [parameter] if {
                    let norm = self.normalize(&parameter.ty);
                    norm == Ty::Unit || (matches!(norm, Ty::Infer(_)) && self.fits(env, &Ty::Unit, &norm))
                })
                || self.check_tuple_payload(
                    env,
                    args,
                    &call
                        .parameters
                        .iter()
                        .map(|p| p.ty.clone())
                        .collect::<Vec<_>>(),
                    span,
                )
                || self.check_packed_tuple_payload(env, args, &call.parameters, span));

        if variant_shorthand_handled {
            if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
                for arg in args {
                    if let Some(place) = self.resolve_place(env, arg.value)
                        && place.path.is_empty()
                        && env.flow.refinements.unpacked.contains(&place.root)
                    {
                        let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                        self.repack_local(
                            env,
                            place.root,
                            arg_span,
                            "mutable invariant must be restored before passing object to call",
                        );
                    }
                }
            }
            return self.normalize(&result);
        }

        let bound = self.check_call_arguments(env, &call, &generics, def_id, args, span);
        let mutation_kind = self.classify_call_mutation(def_id);

        // Pack/Unpack: repack any unpacked mutable-invariant object passed as a whole argument,
        // or any externally observable / param / ^mut / captured / defer-referenced unpacked
        // object before a potentially re-entrant or unwinding call.
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            for arg in args {
                if let Some(place) = self.resolve_place(env, arg.value)
                    && place.path.is_empty()
                    && env.flow.refinements.unpacked.contains(&place.root)
                {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    self.repack_local(
                        env,
                        place.root,
                        arg_span,
                        "mutable invariant must be restored before passing object to call",
                    );
                }
            }
            let is_non_reentrant_leaf = mutation_kind != CallMutationKind::General
                || def_id
                    .and_then(|id| self.hir.intrinsic(id))
                    .is_some_and(|intr| {
                        matches!(
                            intr,
                            lang_hir::Intrinsic::Len
                                | lang_hir::Intrinsic::ArrayPush
                                | lang_hir::Intrinsic::ArrayPop
                                | lang_hir::Intrinsic::MapRemove
                                | lang_hir::Intrinsic::MapPopEntry
                        )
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
                let mut to_repack: Vec<DefinitionId> = env
                    .flow
                    .refinements
                    .unpacked
                    .iter()
                    .copied()
                    .filter(|id| {
                        env.fn_ctx.param_defs.contains(id)
                            || self.locals.shared_live.contains(id)
                            || self.locals.captured_locals.contains(id)
                            || defer_refs.contains(id)
                    })
                    .collect();
                to_repack.sort();
                for id in to_repack {
                    self.repack_local(
                        env,
                        id,
                        span,
                        "mutable invariant must be restored before call that may re-enter or unwind",
                    );
                }
            }
        }

        // 1. Check static parameter proofs on pre-call DBM (mapped by formal index!).
        self.check_call_preconditions(env, &call, &generics, def_id, &bound.arg_by_formal, span);

        // 1b. Record call-site disjoint mut array index pairs (`mut xs[i]`, `mut xs[j]` with `i != j`).
        if !env.flags.shadow {
            self.record_disjoint_index_pairs(env, args);
        }

        let needs_entry_snaps = !env.flags.shadow
            && call.postconditions.iter().any(|p| {
                p.pred.as_ref().is_some_and(|pred| {
                    pred.any_atom(&mut |a| match a {
                        crate::dbm::ProofAtom::Val(pp) | crate::dbm::ProofAtom::Len(pp) => {
                            pp.is_entry
                        }
                        crate::dbm::ProofAtom::Const(_)
                        | crate::dbm::ProofAtom::QuantElem
                        | crate::dbm::ProofAtom::QuantIdx => false,
                    })
                })
            });
        let entry_snaps = if needs_entry_snaps {
            self.snapshot_call_entry_atoms(env, &call, &bound.arg_by_formal)
        } else {
            HashMap::new()
        };

        // 2. Sound call invalidation (including plain args containing writable/shared member schemas!).
        let pop_proved_nonempty = self.apply_call_invalidation(
            env,
            &call,
            mutation_kind,
            args,
            &bound.arg_by_formal,
            span,
        );
        if pop_proved_nonempty
            && !env.flags.shadow
            && def_id.is_some_and(|id| {
                self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ArrayPop)
                    || self.is_array_stdlib_callee(id, "pop_front")
            })
        {
            env.flow
                .refinements
                .call_proofs
                .entry(call_expr)
                .or_default()
                .push(crate::proofs::CallReturnProof {
                    pred: crate::dbm::ProofPred::IsTag {
                        target: crate::proofs::ReturnAtom::SubjectVal(Vec::new()),
                        tag: "Some".into(),
                        negated: false,
                    },
                    is_payload: false,
                });
        }

        // Pack/Unpack: mutating a sub-field or `::_` inner of a mutable-invariant ADT unpacks its root.
        for arg in args {
            if matches!(arg.mode, Mode::Mut | Mode::Shared)
                && let Some(place) = self.resolve_place(env, arg.value)
                && !place.path.is_empty()
            {
                self.mark_unpacked_if_mutable_inv(env, place.root);
            }
        }

        // 3. Seed return static proofs AFTER call invalidation!
        if !env.flags.shadow {
            if let Some(id) = def_id
                && matches!(
                    self.hir.definition(id).kind,
                    DefinitionKind::Function | DefinitionKind::Primitive(_)
                )
            {
                if let Some(subst_ret) = self.seed_call_return_proofs(
                    env,
                    id,
                    &generics,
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
            if !entry_snaps.is_empty() {
                env.flow.refinements.dbm.forget_temps();
            }
        }

        // 4. Effects, direct-only effect bounds, and built-in callee constraints.
        self.record_call_effects_and_constraints(
            env,
            CallEffectSite {
                call: &call,
                generics: &generics,
                def_id,
                result: &result,
            },
            args,
            &bound.arg_by_formal,
            span,
        );

        // 5. Generic staging & meta specialization.
        if !env.flags.shadow && !generics.is_empty() {
            self.generic_arguments.insert(span, generics.clone());
        }
        let callee_node = self.ast(env.ctx.file).expr(callee_id);
        let result = if (has_meta || (!generics.is_empty() && env.ctx.phase == Phase::Runtime))
            && !env.flags.shadow
        {
            let application = crate::staging::Application {
                span,
                supplied: &bound.used,
                inputs: &bound.metadata,
            };
            if let Some(id) = def_id {
                self.specialize_meta_call(env, id, &generics, &application, &result)
            } else if let Expr::Closure { params, .. } = &callee_node.value {
                self.specialize_meta_parameters(
                    env,
                    env.clone(),
                    callee_node.span,
                    params,
                    &application,
                    &result,
                )
            } else {
                result
            }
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

    fn resolve_call_callee(
        &mut self,
        env: &mut Env,
        callee_id: ExprId,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> ResolvedCallee {
        let ast = self.ast(env.ctx.file);
        let callee = ast.expr(callee_id);
        let path = match &callee.value {
            Expr::Path(path) => Some(path),
            _ => None,
        };
        let def_id = path.and_then(|p| self.resolve(p.span));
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
                                    "runtime fn cannot be called inside a type function; use a 'meta fn' or erased 'type' function (e.g. 'Len<...>', 'In<...>')"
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
                        if let Some(
                            intrinsic @ (lang_hir::Intrinsic::ReflectFnAttrs
                            | lang_hir::Intrinsic::ReflectEffOps
                            | lang_hir::Intrinsic::ReflectEffOpAttrs
                            | lang_hir::Intrinsic::ReflectSubFnNames
                            | lang_hir::Intrinsic::ReflectSubFnAttrs),
                        ) = self.hir.intrinsic(id)
                        {
                            return ResolvedCallee::EarlyReturn(
                                self.check_tier2_reflect_call(env, intrinsic, args, span),
                            );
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
                    let is_stdlib = self.hir.is_stdlib_file(def.name.span.file);
                    if !env.flags.shadow && self.is_meta_fn(id) && env.ctx.phase == Phase::Runtime {
                        self.emit_missing_meta_prefix_error(callee.span, span);
                    }
                    if !env.flags.shadow
                        && !self.is_meta_fn(id)
                        && ((env.ctx.phase == Phase::TypeEval)
                            || (!is_stdlib && env.ctx.phase != Phase::Runtime))
                    {
                        self.error(
                            Code::E0810,
                            callee.span,
                            if env.ctx.phase == Phase::TypeEval {
                                "runtime fn cannot be called inside a type function; use a 'meta fn' or erased 'type' function"
                            } else {
                                "ordinary runtime fn called in static computation"
                            },
                        );
                    }
                    let args = path
                        .and_then(|p| p.segments.last())
                        .map_or(&[][..], |p| p.arguments.as_slice());
                    let mut generic = self.call_argument_types(env, id, args, span);
                    generic.extend(effect_arguments);
                    (Ty::Callable(self.declare_function(id)), generic)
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
                self.error(Code::E0338, callee.span, "expression is not callable");
            }
            return ResolvedCallee::EarlyReturn(Ty::Unknown);
        };
        ResolvedCallee::Callable {
            call,
            generics,
            def_id,
        }
    }

    fn emit_missing_meta_prefix_error(&mut self, callee_span: Span, call_span: Span) {
        let insert_span = Span::new(call_span.file, call_span.start, call_span.start);
        let fix = lang_source::fix::Fix {
            id: format!("E0810:meta_prefix:{}:{}", call_span.file.0, call_span.start),
            title: "Insert `meta ` prefix".to_owned(),
            safety: lang_source::fix::FixSafety::Safe,
            kind: lang_source::fix::FixKind::SyntaxForm,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![lang_source::fix::TextEdit::new(insert_span, "meta ")],
            delta: None,
        };
        self.error_diag(
            lang_source::diag::Diagnostic::error(
                Code::E0810,
                callee_span,
                "calling a meta fn in runtime code requires 'meta'",
            )
            .with_fix(fix),
        );
    }

    fn check_call_arguments(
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
        for arg in args {
            let location = if let Some(name) = &arg.name {
                call.parameters
                    .iter()
                    .position(|p| p.label.as_deref() == Some(&name.value))
            } else {
                used.iter().position(|used| !used)
            };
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
                self.expr(env, arg.value, None);
                continue;
            };
            if used.get(index) == Some(&true) {
                self.error(Code::E0325, arg_span, "parameter was already supplied");
            }
            if let Some(used) = used.get_mut(index) {
                *used = true;
            }
            if let Some(slot) = arg_by_formal.get_mut(index) {
                *slot = Some(arg.value);
            }
            let parameter = call
                .parameters
                .get(index)
                .unwrap_or_else(|| lang_source::ice!("bound argument without parameter"));
            let param_ty = substitute(&parameter.ty, generics);
            if matches!(arg.mode, Mode::Mut | Mode::Shared)
                && let Expr::Raw(base) = &self.ast(env.ctx.file).expr(arg.value).value
            {
                let base_ty = self.expr(env, *base, None);
                let norm_base = self.normalize(&base_ty);
                let inner_base = match &norm_base {
                    Ty::Draft(w) => self.normalize(w),
                    other => other.clone(),
                };
                if let Ty::Adt(adt) = &inner_base
                    && self.has_type_invariants(adt.definition)
                    && (arg.mode == Mode::Shared
                        || !self.adts.mutable_invariant_adts.contains(&adt.definition))
                {
                    self.error(
                        Code::E0406,
                        arg_span,
                        "cannot take mutable access to payload of a type with a static invariant",
                    );
                }
            }
            let effective_mode = if parameter.mode == Mode::Via {
                arg.mode
            } else {
                parameter.mode
            };
            let allows_draft_receiver = matches!(effective_mode, Mode::Mut | Mode::Ref)
                && !matches!(arg.mode, Mode::Shared | Mode::New)
                && !matches!(self.normalize(&param_ty), Ty::Draft(_));
            if allows_draft_receiver {
                let actual = self.expr(env, arg.value, None);
                let normalized = self.normalize(&actual);
                if let Ty::Draft(inner) = normalized {
                    if matches!(effective_mode, Mode::Mut | Mode::Ref) {
                        let inner_norm = self.normalize(&inner);
                        if matches!(&inner_norm, Ty::Adt(adt) if self.has_type_invariants(adt.definition))
                            || inner_norm.is_sigma_record()
                        {
                            self.error(
                                Code::E0536,
                                arg_span,
                                "cannot pass a draft of a type with a static invariant as ref or mut",
                            );
                        }
                    }
                    self.require(env, arg_span, &inner, &param_ty);
                } else {
                    self.require(env, arg_span, &normalized, &param_ty);
                    if matches!(effective_mode, Mode::Mut | Mode::Shared)
                        && !env.flags.shadow
                        && self.violates_mutable_refinement_invariance(
                            env,
                            &normalized,
                            &param_ty,
                            effective_mode,
                        )
                    {
                        self.error(
                            Code::E0306,
                            arg_span,
                            format!(
                                "mutable argument type '{}' must match parameter type '{}' invariantly",
                                normalized.display(self.hir),
                                self.normalize(&param_ty).display(self.hir)
                            ),
                        );
                    }
                }
            } else if parameter.is_meta {
                let mut arg_env = env.clone();
                arg_env.ctx.phase = Phase::MetaValue;
                if env.ctx.phase == Phase::Runtime {
                    arg_env.flags.static_boundary = Some(arg_span);
                }
                self.expect(&mut arg_env, arg.value, &param_ty);
            } else {
                self.seed_pending_closure_param_proofs(
                    env,
                    def_id,
                    index,
                    arg.value,
                    &arg_by_formal,
                );
                let prev_allow_cb = env.flags.allow_concrete_via_callback;
                if matches!(self.normalize(&param_ty), Ty::Callable(cb) if cb.has_via_inputs()) {
                    env.flags.allow_concrete_via_callback = true;
                }
                self.expect(env, arg.value, &param_ty);
                env.flags.allow_concrete_via_callback = prev_allow_cb;
                self.proof_scratch.pending_closure_param_proofs.clear();
                if matches!(effective_mode, Mode::Mut | Mode::Shared)
                    && !env.flags.shadow
                    && let Some(actual_ty) = self.types.get(&arg_span).cloned()
                    && self.violates_mutable_refinement_invariance(
                        env,
                        &actual_ty,
                        &param_ty,
                        effective_mode,
                    )
                {
                    let norm_actual = self.normalize(&actual_ty);
                    self.error(
                        Code::E0306,
                        arg_span,
                        format!(
                            "mutable argument type '{}' must match parameter type '{}' invariantly",
                            norm_actual.display(self.hir),
                            self.normalize(&param_ty).display(self.hir)
                        ),
                    );
                }
            }
            self.check_call_arg_mode(env, arg, parameter, arg_span);
            if matches!(arg.mode, Mode::Mut | Mode::Shared) && !env.flags.shadow {
                self.check_sigma_frozen_field_mutation(env, arg.value, arg_span);
            }
            if parameter.is_meta
                && !env.flags.shadow
                && let Some(value) = self.stage_static_argument(env, arg.value, true)
            {
                metadata.insert(index, value);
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
        BoundCallArgs {
            used,
            arg_by_formal,
            metadata,
        }
    }

    fn seed_pending_closure_param_proofs(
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

    fn check_call_arg_mode(
        &mut self,
        env: &Env,
        arg: &Argument,
        parameter: &crate::Parameter,
        arg_span: Span,
    ) {
        if matches!(arg.mode, Mode::Mut | Mode::Shared | Mode::Ref)
            && let Some(arg_ty) = self.types.get(&arg_span).cloned()
        {
            let is_ctl = self.is_ctl_ty(env, &arg_ty);
            let is_linear_root = self.is_linear_root_ty(env, &arg_ty);
            let is_user_linear = is_linear_root && !is_ctl;
            if is_ctl {
                self.error(
                    Code::E0401,
                    arg_span,
                    "ctl continuation cannot carry live authority",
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
            } else if matches!(arg.mode, Mode::Mut | Mode::Shared)
                && self.is_let_type_ty(env, &arg_ty)
            {
                self.error(
                    Code::E0401,
                    arg_span,
                    "let type argument cannot carry mutable or shared ^mut authority",
                );
            }
        }
        let expected_arg_mode = if parameter.mode == Mode::New {
            Mode::Plain
        } else {
            parameter.mode
        };
        if !parameter.is_meta && parameter.mode != Mode::Via && expected_arg_mode != arg.mode {
            let code = if arg.mode == Mode::Plain {
                Code::E0405
            } else {
                Code::E0406
            };
            let mut diag = lang_source::diag::Diagnostic::error(
                code,
                arg_span,
                "required explicit argument mode does not match",
            );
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

    fn classify_call_mutation(&self, def_id: Option<DefinitionId>) -> CallMutationKind {
        let Some(id) = def_id else {
            return CallMutationKind::General;
        };
        if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ArrayPush) {
            CallMutationKind::ArrayPush
        } else if self.is_array_stdlib_callee(id, "insert") {
            CallMutationKind::ArrayInsert
        } else if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ArraySwap) {
            CallMutationKind::ArraySwap
        } else if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ArrayPop)
            || self.is_array_stdlib_callee(id, "pop_front")
            || self.is_array_stdlib_callee(id, "remove")
        {
            CallMutationKind::ArrayPopOrRemove
        } else if self.is_array_clear_callee(id) {
            CallMutationKind::ArrayClear
        } else if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::MapReplace)
            || self.is_map_stdlib_callee(id, "insert")
            || self.is_set_stdlib_callee(id, "insert")
        {
            CallMutationKind::MapInsert
        } else if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::MapRemove)
            || self.is_set_stdlib_callee(id, "remove")
        {
            CallMutationKind::MapRemove
        } else if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::MapPopEntry) {
            CallMutationKind::MapPopEntry
        } else if self.is_map_clear_callee(id) || self.is_set_stdlib_callee(id, "clear") {
            CallMutationKind::MapClear
        } else if self.is_length_preserving_callee(id) {
            CallMutationKind::LengthPreserving
        } else {
            CallMutationKind::General
        }
    }

    fn check_call_preconditions(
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
                                failure_code: Code::E0323,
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

    fn record_disjoint_index_pairs(&mut self, env: &Env, args: &[Argument]) {
        let ast = self.ast(env.ctx.file);
        let mut indexed: Vec<(Span, crate::dbm::Place, ExprId)> = Vec::new();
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
                let neq_pred = crate::dbm::ProofPred::diff_ne(Some(a_atom), Some(b_atom), 0);
                if scratch.entails(&neq_pred) {
                    self.proofs.disjoint_index_pairs.insert((*span_a, *span_b));
                    self.proofs.disjoint_index_pairs.insert((*span_b, *span_a));
                }
            }
        }
    }

    fn apply_call_invalidation(
        &mut self,
        env: &mut Env,
        call: &Callable,
        mutation_kind: CallMutationKind,
        args: &[Argument],
        arg_by_formal: &[Option<ExprId>],
        span: Span,
    ) -> bool {
        let mut pop_proved_nonempty = false;
        let ast = self.ast(env.ctx.file);
        if call.is_ctl
            || call.open_effects
            || call.direct_open_effects
            || call.has_open_effect_or_state_param()
            || !call.effect_vars.is_empty()
            || !call.effect_infers.is_empty()
            || call.open_state
            || call.effects.iter().any(|eff| eff != "io")
            || call
                .state
                .iter()
                .any(|clause| clause == "up" || clause.starts_with("up("))
        {
            self.invalidate_live(
                env,
                Code::E0533,
                span,
                crate::NarrowDropCause::OpenStateCall,
            );
            for argument in args {
                let param_preserves_len = argument.mode == Mode::Mut
                    && arg_by_formal
                        .iter()
                        .enumerate()
                        .find_map(|(idx, &expr)| {
                            (expr == Some(argument.value))
                                .then(|| call.parameters.get(idx))
                                .flatten()
                        })
                        .is_some_and(|p| {
                            Self::is_exact_array_len_refinement(&self.normalize(&p.ty))
                        });
                if argument.mode == Mode::Mut
                    && (mutation_kind == CallMutationKind::LengthPreserving || param_preserves_len)
                {
                    self.writes_place_preserving_len(env, argument.value, span);
                } else if matches!(argument.mode, Mode::Mut | Mode::Shared) {
                    self.writes_place(env, argument.value, span);
                }
            }
        } else if call.state.iter().any(|clause| clause == "^mut")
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
                    let param_preserves_len = arg_by_formal
                        .iter()
                        .enumerate()
                        .find_map(|(idx, &expr)| {
                            (expr == Some(argument.value))
                                .then(|| call.parameters.get(idx))
                                .flatten()
                        })
                        .is_some_and(|p| {
                            Self::is_exact_array_len_refinement(&self.normalize(&p.ty))
                        });
                    match mutation_kind {
                        CallMutationKind::ArrayPush => {
                            self.note_array_push(
                                env,
                                argument.value,
                                if is_first { second_arg } else { None },
                                span,
                            );
                        }
                        CallMutationKind::ArrayInsert => {
                            self.note_array_push(env, argument.value, None, span);
                        }
                        CallMutationKind::ArraySwap if is_first => {
                            self.note_array_swap(env, argument.value, second_arg, third_arg, span);
                        }
                        CallMutationKind::ArraySwap => {
                            self.writes_place_preserving_len(env, argument.value, span);
                        }
                        CallMutationKind::ArrayPopOrRemove => {
                            if self.note_array_pop(env, argument.value, span) && is_first {
                                pop_proved_nonempty = true;
                            }
                        }
                        CallMutationKind::ArrayClear => {
                            self.note_array_clear(env, argument.value, span);
                        }
                        CallMutationKind::MapInsert if is_first => {
                            self.note_map_insert(env, argument.value, second_arg, span);
                        }
                        CallMutationKind::MapRemove if is_first => {
                            self.note_map_remove(env, argument.value, second_arg, span);
                        }
                        CallMutationKind::MapPopEntry if is_first => {
                            self.note_map_pop_entry(env, argument.value, span);
                        }
                        CallMutationKind::MapClear if is_first => {
                            self.note_map_clear(env, argument.value, span);
                        }
                        CallMutationKind::LengthPreserving => {
                            self.writes_place_preserving_len(env, argument.value, span);
                        }
                        _ if param_preserves_len => {
                            self.writes_place_preserving_len(env, argument.value, span);
                        }
                        _ => self.writes_place(env, argument.value, span),
                    }
                } else if argument.mode == Mode::Plain && has_writable_schema {
                    self.writes_place(env, argument.value, span);
                }
            }
        }
        pop_proved_nonempty
    }

    fn record_call_effects_and_constraints(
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
            result,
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
                direct_open: call.direct_open_effects,
            });
            (row.concrete, row.vars)
        };
        if !env.flags.shadow {
            env.flow.effects.effects_seen.extend(effects);
            env.flow.effects.effect_vars_seen.extend(effect_vars);
            if call.open_effects {
                env.flow.effects.open_effects_seen = true;
            } else if call.direct_open_effects {
                env.flow.effects.direct_open_effects_seen = true;
            }
            for (index, param) in call.parameters.iter().enumerate() {
                if let Some(arg_expr) = arg_by_formal.get(index).copied().flatten() {
                    let arg_ty = self
                        .types
                        .get(&ast.expr(arg_expr).span)
                        .cloned()
                        .unwrap_or(Ty::Unknown);
                    self.collect_open_callback_effects_seen(env, &param.ty, &arg_ty);
                }
            }
        }
        if !env.flags.shadow
            && let Some(known) = def_id
            && let Some(stmt) = self.hir.definition(known).stmt
            && let lang_syntax::syntax::StmtKind::Function(fun) = &self
                .ast(self.hir.definition(known).name.span.file)
                .stmt(stmt)
                .value
                .kind
        {
            let eff_checks: Vec<_> = fun
                .generics
                .iter()
                .filter(|g| g.is_effect && g.direct_only)
                .filter_map(|g| self.resolve(g.name.span))
                .collect();
            for pid in eff_checks {
                if let Some(crate::GenericValue::Effects(row)) = generics.get(&pid) {
                    let norm = self.normalize_effect_row(row);
                    let has_ctl = norm.open
                        || norm.concrete.iter().any(|e| self.effect_label_has_ctl(e))
                        || norm
                            .vars
                            .iter()
                            .any(|v| !self.hir.is_direct_effect_param(*v));
                    if has_ctl {
                        self.error(
                            Code::E0616,
                            span,
                            "callable using ctl effect cannot instantiate ': fn' effect row parameter",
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
                                "String::repr cannot consume a must-consume value; pass ref for borrowable linear types",
                            );
                        }
                    } else if self.is_ctl_ty(env, &first) {
                        self.error(
                            Code::E0401,
                            arg_span,
                            "ctl continuation cannot carry live authority",
                        );
                    } else if self.is_value_ty(env, &first) && !self.is_must_consume_ty(env, &first)
                    {
                        self.error(
                            Code::E0401,
                            arg_span,
                            "value-type argument cannot carry live authority",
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
            if self.hir.primitive_module(known) == Some("Set")
                && matches!(
                    self.hir.definition(known).name.value.as_str(),
                    "empty" | "from_array"
                )
                && let Some(elem) = self.normalize(result).as_set(self.hir)
                && !self.eligible_key(env, elem, &mut HashSet::new())
            {
                self.error(
                    Code::E0328,
                    span,
                    "set element type does not support stable equality",
                );
            }
        }
    }

    pub(super) fn wrap(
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
    pub(super) fn dynamic_member(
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
                        let member_ty = self.def_type(env, member_id, span, args.is_some());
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

    fn nominal_constructor(&mut self, env: &mut Env, ty: Ty, args: &[Argument], span: Span) -> Ty {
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
        let has_invariants = self.has_type_invariants(adt.definition);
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
        let rep_base = rep.as_ref().map(|r| self.normalize(r).erased_base());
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
                    super::composites::RecordSchema {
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
                let is_ctl = self.is_ctl_ty(env, &arg_ty);
                let is_linear_root = self.is_linear_root_ty(env, &arg_ty);
                let is_user_linear = is_linear_root && !is_ctl;
                let is_let_arg = self.is_let_type_ty(env, &arg_ty);
                if arg.mode == Mode::New {
                    if is_let_arg {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "let type argument does not use new mode",
                        );
                    }
                } else if is_ctl {
                    self.error(
                        Code::E0401,
                        arg_span,
                        "ctl continuation cannot carry live authority",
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

    fn check_tuple_payload(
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

    fn check_packed_tuple_payload(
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
    fn check_tier2_reflect_call(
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
                if !target_res
                    .and_then(lang_hir::Resolution::definition)
                    .is_some_and(|id| {
                        matches!(self.hir.definition(id).kind, DefinitionKind::Effect(_))
                    })
                {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::eff_ops requires a declared effect target",
                    );
                }
                Ty::Array(Box::new(Member::plain(Ty::Str)))
            }
            Intrinsic::ReflectEffOpAttrs => {
                if !target_res
                    .and_then(lang_hir::Resolution::definition)
                    .is_some_and(|id| {
                        matches!(self.hir.definition(id).kind, DefinitionKind::Effect(_))
                    })
                {
                    self.error(
                        Code::E0301,
                        target_span,
                        "Meta::eff_op_attrs requires a declared effect target",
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
