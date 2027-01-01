use std::{collections::HashSet, sync::Arc};

use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, ExprId, Mode};

use crate::{
    Callable, Parameter, Ty,
    check::{Checker, Env, ImplicitExits, Phase, unknown_callable},
};

impl Checker<'_> {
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
            // A concrete tail Result also supplies an error target. All
            // propagated errors must fit it, even when none has that type.
            if let Some((_, error)) = result.as_result(self.hir)
                && matches!(error, Ty::Adt(_))
                && !self.contains_infer(error)
            {
                errors.push(error.clone());
            }
            let mut greatest = None;
            // Distinct nominal types with equal tag sets are separate candidates.
            for candidate in &errors {
                if errors
                    .iter()
                    .all(|ty| ty == candidate || self.can_widen_sum(env, ty, candidate))
                {
                    if greatest.is_some_and(|previous| previous != candidate) {
                        greatest = None;
                        break;
                    }
                    greatest = Some(candidate);
                }
            }
            if let Some(error) = greatest {
                let fresh = self.fresh();
                let target = self.make_result(fresh, error.clone());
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

    pub(in crate::expr) fn closure(
        &mut self,
        env: &mut Env,
        (span, params): (Span, &[syntax::Parameter]),
        obligations: &syntax::Obligations,
        body: ExprId,
        expected: Option<&Ty>,
    ) -> Ty {
        // Pack/Unpack: repack any outer unpacked mutable-invariant objects captured by this closure
        // before entering its body.
        if !env.flags.shadow && !env.flow.refinements.unpacked.is_empty() {
            let captured_refs: HashSet<_> =
                self.hir.references_within(span).map(|(_, id)| id).collect();
            let mut to_repack: Vec<_> = env
                .flow
                .refinements
                .unpacked
                .iter()
                .filter(|u| captured_refs.contains(&u.root))
                .cloned()
                .collect();
            to_repack.sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.cmp(b)));
            for place in to_repack {
                self.repack_place(
                    env,
                    &place,
                    span,
                    "mutable invariant must be restored before capturing object in closure",
                );
            }
        }
        let expected_call = match expected.map(Ty::base_ty) {
            Some(Ty::Callable(call)) => Some(call),
            _ => None,
        };
        let expected_tf = if let Some(Ty::TypeFn { params, result }) = expected {
            Some((params.as_slice(), result.as_ref()))
        } else {
            None
        };
        if env.ctx.phase == Phase::TypeEval
            && expected_tf.is_some()
            && let Some(param) = params.iter().find(|p| p.is_meta)
        {
            self.error(
                Code::E0810,
                param.name.as_ref().map_or(span, |n| n.span),
                "an erased predicate parameter must accept symbolic inputs",
            );
        }
        let mut local = env.clone();
        local.flow.effects.clear();
        local.fn_ctx_mut().current_mut_params.clear();
        local.fn_ctx_mut().current_ref_params.clear();
        local.fn_ctx_mut().via_param_defs.clear();
        local.flow.refinements.unpacked.clear();
        // Closures may be invoked after outer live/var bindings are mutated; wipe all outer live facts.
        let sct_safe = std::mem::replace(&mut self.proof_scratch.pending_closure_sct_safe, false);
        let preserve_len_roots =
            std::mem::take(&mut self.proof_scratch.pending_closure_preserve_len_roots);
        local
            .flow
            .refinements
            .options
            .retain(|p, _| !self.locals.live.contains(&p.root));
        local.flow.refinements.dbm.forget_matching(|a| match a {
            crate::solver::Atom::Val(p) => self.locals.live.contains(&p.root),
            crate::solver::Atom::Len(p) => {
                self.locals.live.contains(&p.root) && !preserve_len_roots.contains(&p.root)
            }
            _ => false,
        });
        local.flow.refinements.call_proofs.clear();
        local.frame.recur_frame = None;
        local.frame.clear_loop_invalidations();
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
        local.fn_ctx_mut().inline_sct_safe = env.fn_ctx.inline_sct_safe && sct_safe;
        local.fn_ctx_mut().inferred_return = None;
        local.fn_ctx_mut().return_scope = Some(self.ast(env.ctx.file).expr(body).span);
        local.fn_ctx_mut().exit_where_proofs.clear();
        local.fn_ctx_mut().active_handler_return_proofs = None;
        local.fn_ctx_mut().closure_result_bindings.clear();
        local.fn_ctx_mut().remaining_with_effects.clear();
        local.fn_ctx_mut().remaining_with_effect_vars.clear();
        let pending_cb_proofs =
            std::mem::take(&mut self.proof_scratch.pending_closure_param_proofs);
        let pending_handler = self.proof_scratch.pending_handler_proofs.take();
        local.flags.checking_fn_tail = false;
        local.frame.active_defers.clear();
        let mut parameters = Vec::new();
        if !env.flags.shadow && env.ctx.phase == Phase::Runtime {
            let formals = params
                .iter()
                .enumerate()
                .filter_map(|(index, p)| Some((self.resolve(p.name.as_ref()?.span)?, index)))
                .collect();
            self.proofs.execution.parameters.insert(span, formals);
            if local.fn_ctx.inline_sct_safe
                && let Some(owner) = local.fn_ctx.enclosing_fn
            {
                self.proofs.execution.inline_sct_owners.insert(span, owner);
            }
        }
        let mut closure_param_ids: Vec<Option<lang_hir::DefinitionId>> = Vec::new();
        let mut closure_has_explicit_refinement = false;
        for (index, item) in params.iter().enumerate() {
            if item.is_meta {
                self.declare_meta_key(&mut local, item);
            }
            let expected_param = expected_call.and_then(|sig| sig.parameters.get(index));
            let ty = if let Some(ty) = item.ty {
                let resolved = self.type_expr(&mut local, ty);
                if Self::ty_contains_refinement(&resolved) {
                    closure_has_explicit_refinement = true;
                }
                if !env.flags.shadow
                    && let Some(exp_p) = expected_param
                {
                    let norm_exp = self.normalize(&exp_p.ty);
                    let norm_res = self.normalize(&resolved);
                    if !self.contains_infer(&norm_exp)
                        && !matches!(norm_exp, Ty::Unknown | Ty::Never)
                        && norm_res == norm_exp
                    {
                        self.proofs
                            .redundant_closure_param_tys
                            .insert(self.ast(env.ctx.file).ty(ty).span);
                    }
                }
                resolved
            } else if let Some(param) = expected_param {
                param.ty.clone()
            } else if let Some(tf_param_ty) = expected_tf.and_then(|(ps, _)| ps.get(index)) {
                tf_param_ty.clone()
            } else {
                self.fresh()
            };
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
                    local.fn_ctx_mut().param_defs.insert(*id);
                    if let Some(bound_ty) = self.bindings.get(id).cloned() {
                        self.seed_type_invariants(
                            &mut local,
                            &crate::solver::Place::local(*id),
                            &bound_ty,
                        );
                    }
                }
                if let [param_id] = ids.as_slice() {
                    for p in pending_cb_proofs.iter().filter(|p| p.cb_param_idx == index) {
                        let mut scratch = local.flow.refinements.dbm.clone();
                        let mut arg_vals = Vec::with_capacity(1 + p.extra.len());
                        arg_vals.push(crate::proofs::ProofArgVal::Place(
                            crate::solver::Place::local(*param_id),
                        ));
                        let mut ok = true;
                        for opt in &p.extra {
                            if let Some(a) = opt {
                                if let Some(v) = self.eval_callee_guard_arg(
                                    env,
                                    p.def_file,
                                    *a,
                                    &p.formal_to_caller,
                                    &env.generics.values,
                                ) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            } else {
                                arg_vals.push(crate::proofs::ProofArgVal::Unbound);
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
                    local.fn_ctx_mut().param_defs.insert(id);
                    self.seed_type_invariants(&mut local, &crate::solver::Place::local(id), &ty);
                    for p in pending_cb_proofs.iter().filter(|p| p.cb_param_idx == index) {
                        let mut scratch = local.flow.refinements.dbm.clone();
                        let mut arg_vals = Vec::with_capacity(1 + p.extra.len());
                        arg_vals.push(crate::proofs::ProofArgVal::Place(
                            crate::solver::Place::local(id),
                        ));
                        let mut ok = true;
                        for opt in &p.extra {
                            if let Some(a) = opt {
                                if let Some(v) = self.eval_callee_guard_arg(
                                    env,
                                    p.def_file,
                                    *a,
                                    &p.formal_to_caller,
                                    &env.generics.values,
                                ) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            } else {
                                arg_vals.push(crate::proofs::ProofArgVal::Unbound);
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
                && expected_param
                    .is_some_and(|param| param.mode == Mode::New && self.is_ctl_ty(env, &param.ty))
            {
                Mode::New
            } else {
                item.mode
            };
            if let Some(Some(pid)) = closure_param_ids.last() {
                let pid = *pid;
                self.mark_live_mode_if_needed(&local, pid, mode, &ty);
            }
            parameters.push(Parameter {
                label: item.name.as_ref().map(|name| name.value.clone()),
                mode,
                ty,
                optional: item.default.is_some(),
                is_meta: item.is_meta,
            });
        }
        if parameters
            .iter()
            .any(|param| param.is_via_like() || param.ty.has_via_members())
        {
            local.flags.mode_scope = Some(true);
        }
        // A wildcard is an arbitrary input. Retain the corresponding formal
        // as a symbolic place for preconditions as well as return proofs.
        // Substituting zero can contradict e.g. n > 0 and prove any result.
        if let Some(expected) = expected_call {
            for (actual, formal) in closure_param_ids.iter_mut().zip(&expected.proof_formals) {
                if actual.is_none() {
                    *actual = *formal;
                }
            }
        }
        // Export explicit closure parameter refinements into `closure_preconditions`
        // (and seed expected callable preconditions when closure params are unrefined).
        let mut closure_preconditions = Vec::new();
        if closure_has_explicit_refinement {
            let mut param_locals = std::collections::HashMap::new();
            for (idx, opt_id) in closure_param_ids.iter().enumerate() {
                if let Some(pid) = opt_id {
                    param_locals.insert(
                        *pid,
                        crate::proofs::TfLocal::Place(crate::solver::ProofPlace {
                            param_idx: idx,
                            path: Vec::new(),
                            is_entry: false,
                        }),
                    );
                }
            }
            for (idx, (item, param)) in params.iter().zip(&parameters).enumerate() {
                if item.ty.is_some() && Self::ty_contains_refinement(&param.ty) {
                    let subject_place = crate::solver::ProofPlace {
                        param_idx: idx,
                        path: Vec::new(),
                        is_entry: false,
                    };
                    self.export_ty_refinements(
                        &param.ty,
                        &subject_place,
                        &param_locals,
                        false,
                        &mut closure_preconditions,
                    );
                }
            }
        } else if let Some(exp_call) = expected_call {
            self.seed_closure_expected_preconditions(&mut local, exp_call, &closure_param_ids);
            closure_preconditions = exp_call.preconditions.clone();
        }
        // Rebind dependent return refinements to the closure's own
        // parameters by position, independent of their source spelling.
        if let Some(expected) = expected_call
            && !expected.postconditions.is_empty()
            && !expected.proof_formals.is_empty()
        {
            let bindings: std::collections::HashMap<_, _> = expected
                .proof_formals
                .iter()
                .zip(&closure_param_ids)
                .filter_map(|(&formal, &actual)| formal.zip(actual))
                .collect();
            let subst = bindings
                .iter()
                .map(|(&formal, &actual)| {
                    (
                        formal,
                        crate::BoundExpr::Place(crate::solver::Place::local(actual), 0),
                    )
                })
                .collect();
            local.fn_ctx_mut().expected_return =
                Some(self.substitute_ty_bounds(&expected.result, &subst));
            local.fn_ctx_mut().closure_result_bindings = bindings;
        }
        if let Some(pending) = &pending_handler {
            self.seed_handler_closure_proofs(&mut local, pending, &closure_param_ids);
        }
        let expected_is_infer = local
            .fn_ctx
            .expected_return
            .as_ref()
            .is_some_and(|t| matches!(self.normalize(t), Ty::Infer(_)));
        let infer_result = local.fn_ctx.expected_return.is_none() || expected_is_infer;
        if infer_result {
            local.fn_ctx_mut().inferred_return = Some(self.implicit_exits.len());
            self.implicit_exits.push(ImplicitExits::default());
        }
        let target = if expected_is_infer {
            None
        } else {
            local.fn_ctx.expected_return.clone()
        };
        let result_has_refinement = !infer_result
            && local
                .fn_ctx
                .expected_return
                .as_ref()
                .is_some_and(|t| Self::ty_contains_refinement(&self.normalize(t)));
        local.flags.checking_fn_tail = result_has_refinement;
        let result = self.value_expr(&mut local, body, target.as_ref());
        local.flags.checking_fn_tail = false;
        // Pack/Unpack: verify all unpacked mutable-invariant objects (closure params and captured
        // outer mutable bindings) before exiting the closure body.
        if !local.flow.refinements.unpacked.is_empty() && !local.flags.shadow {
            let mut exit_env = local.clone();
            let defers = exit_env.frame.active_defers.clone();
            for defer_expr in defers {
                self.invalidate_loop_mutations(&mut exit_env, defer_expr);
            }
            self.repack_all_unpacked(
                &mut exit_env,
                self.ast(env.ctx.file).expr(body).span,
                "mutable invariant not restored before closure exit",
            );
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
            let mut used: Vec<_> = local.flow.effects.effects_seen.iter().cloned().collect();
            used.sort();
            let mut vars: Vec<_> = local
                .flow
                .effects
                .effect_vars_seen
                .iter()
                .copied()
                .collect();
            vars.sort();
            (used, vars)
        } else {
            let row = self.effect_row_from_paths(&mut local, &obligations.effects);
            (row.concrete, row.vars)
        };
        let open_effects = obligations.open_effects || local.flow.effects.open_effects_seen;
        let inferred_direct_open = !open_effects && local.flow.effects.direct_open_effects_seen;
        let open_effects = open_effects || inferred_direct_open;
        let mut mv = HashSet::new();
        let mut rc = HashSet::new();
        let mut ho = false;
        self.collect_loop_mutations(&local, body, &mut mv, &mut rc, &mut ho);
        for &mut_id in mv.iter().chain(&rc) {
            self.taint_deferred_container(mut_id);
        }
        let body_span = self.ast(env.ctx.file).expr(body).span;
        let is_outer_span =
            |s: Span| !(s.file == span.file && s.start >= span.start && s.end <= span.end);
        let (consumed_linear, borrowed_linear) = self.linear_captures(&local, span, body);
        let borrowed_linear_only: HashSet<lang_hir::DefinitionId> = borrowed_linear
            .difference(&consumed_linear)
            .copied()
            .collect();
        let is_linear_closure = !consumed_linear.is_empty();
        if is_linear_closure && !env.flags.shadow {
            let mut consumed_vec: Vec<lang_hir::DefinitionId> =
                consumed_linear.iter().copied().collect();
            consumed_vec.sort();
            self.closure_consumed_linear.insert(span, consumed_vec);
        }
        let is_outer_live = |id: &lang_hir::DefinitionId| {
            self.locals.live.contains(id)
                && is_outer_span(self.hir.definition(*id).name.span)
                && !consumed_linear.contains(id)
        };
        let mutates_outer = mv.iter().any(is_outer_live)
            || rc.iter().any(is_outer_live)
            || (ho
                && self
                    .hir
                    .references_within(body_span)
                    .into_iter()
                    .any(|(_, id)| is_outer_live(&id)));
        let mut has_any_outer_capture = false;
        let mut captures_shared_outer = false;
        let mut captures_live_outer = false;
        for (_, id) in self.hir.references_within(body_span) {
            let def = self.hir.definition(id);
            if !is_outer_span(def.name.span) {
                continue;
            }
            match def.kind {
                lang_hir::DefinitionKind::Local => {
                    has_any_outer_capture = true;
                    if consumed_linear.contains(&id) {
                        continue;
                    }
                    if borrowed_linear_only.contains(&id) {
                        captures_live_outer = true;
                        continue;
                    }
                    if self.locals.shared_live.contains(&id)
                        || self.bindings.get(&id).is_some_and(|t| {
                            let n = self.normalize(t);
                            n.contains_shared_member_schema()
                                || matches!(n.base_ty(), Ty::Callable(cb) if cb.capture_level() >= 4)
                        })
                    {
                        captures_shared_outer = true;
                        captures_live_outer = true;
                    } else if self.locals.live_mode_defs.contains(&id)
                        || self.bindings.get(&id).is_some_and(|t| {
                            let n = self.normalize(t);
                            matches!(n.base_ty(), Ty::Callable(cb) if cb.has_live_up())
                        })
                    {
                        captures_live_outer = true;
                    }
                }
                lang_hir::DefinitionKind::Function if !self.is_zero_capture_fn(id) => {
                    has_any_outer_capture = true;
                    if self
                        .callables
                        .get(&id)
                        .is_some_and(|cb| cb.capture_level() >= 4)
                    {
                        captures_shared_outer = true;
                        captures_live_outer = true;
                    } else if self.callables.get(&id).is_some_and(|cb| cb.has_live_up()) {
                        captures_live_outer = true;
                    }
                }
                _ => {}
            }
        }
        let has_borrowed_linear = !borrowed_linear_only.is_empty();
        let explicit_state = self.state_clauses_from_obligations(&mut local, obligations);
        if explicit_state.contains(&crate::StateClause::NoUp)
            && (has_any_outer_capture || mutates_outer)
            && !env.flags.shadow
        {
            self.error(
                Code::E0534,
                span,
                "'&no(up)' closure cannot capture outer local bindings",
            );
        }
        let state = if !explicit_state.is_empty() {
            explicit_state
        } else if !has_any_outer_capture && !mutates_outer {
            if expected_call.is_some_and(|sig| sig.is_no_up() || sig.is_detach()) {
                vec![crate::StateClause::NoUp]
            } else {
                Vec::new()
            }
        } else if expected_call.is_some_and(|sig| sig.is_up_mut() && sig.is_detach()) {
            vec![crate::StateClause::UpMut, crate::StateClause::Detach]
        } else if expected_call.is_some_and(|sig| sig.is_up_ref() && sig.is_detach()) {
            if mutates_outer {
                vec![crate::StateClause::UpMut, crate::StateClause::Detach]
            } else if captures_live_outer {
                vec![crate::StateClause::UpRef, crate::StateClause::Detach]
            } else {
                vec![crate::StateClause::Detach]
            }
        } else if expected_call.is_some_and(|sig| sig.is_detach()) && !has_borrowed_linear {
            vec![crate::StateClause::Detach]
        } else if expected_call.is_some_and(|sig| sig.is_up_mut()) {
            if mutates_outer {
                vec![crate::StateClause::UpMut]
            } else if captures_live_outer {
                vec![crate::StateClause::UpRef]
            } else {
                Vec::new()
            }
        } else if mutates_outer {
            if captures_shared_outer {
                vec![crate::StateClause::Up]
            } else {
                vec![crate::StateClause::UpMut]
            }
        } else if has_borrowed_linear
            || (captures_live_outer
                && expected_call.is_none_or(|sig| {
                    sig.open_state
                        || sig.state.iter().any(|c| {
                            matches!(
                                c,
                                crate::StateClause::Up
                                    | crate::StateClause::UpMut
                                    | crate::StateClause::UpRef
                            )
                        })
                }))
        {
            vec![crate::StateClause::UpRef]
        } else {
            Vec::new()
        };
        let result_mode = match expected_call {
            Some(exp)
                if matches!(
                    exp.result_mode,
                    Mode::New | Mode::Shared | Mode::Ref | Mode::Via
                ) =>
            {
                exp.result_mode
            }
            _ => Mode::Plain,
        };
        if env.ctx.phase == Phase::TypeEval
            && expected_call.is_none()
            && !is_linear_closure
            && effects.is_empty()
            && effect_vars.is_empty()
            && !open_effects
            && state
                .iter()
                .all(|s| matches!(s, crate::StateClause::NoUp | crate::StateClause::Detach))
        {
            return Ty::TypeFn {
                params: parameters.into_iter().map(|p| p.ty).collect(),
                result: Box::new(result),
            };
        }
        let mut forbid_env = env.clone();
        let (forbid_row, forbid_behavior_spans, forbid_all_span) =
            self.expand_effect_paths(&mut forbid_env, &obligations.forbids, true, true);
        let mut forbid_behaviors: Vec<_> =
            forbid_behavior_spans.into_iter().map(|(b, _)| b).collect();
        if inferred_direct_open
            && !forbid_behaviors.contains(&lang_syntax::syntax::ForbiddenBehavior::Ctl)
        {
            forbid_behaviors.push(lang_syntax::syntax::ForbiddenBehavior::Ctl);
        }
        let mut forbid_effects = forbid_row.concrete;
        if obligations.forbids.is_empty()
            && open_effects
            && effect_vars.is_empty()
            && let Some(ref inferred_forbids) = local.flow.effects.open_forbid_effects
        {
            for eff in inferred_forbids {
                let clashes_with_seen = effects
                    .iter()
                    .any(|e| self.effect_covers(eff, e) || self.effect_covers(e, eff));
                if !clashes_with_seen && !forbid_effects.contains(eff) {
                    forbid_effects.push(eff.clone());
                }
            }
            forbid_effects.sort();
        }
        let forbid_all_effects = forbid_all_span.is_some();
        Ty::Callable(Arc::new(Callable {
            is_linear: is_linear_closure,
            parameters,
            result,
            result_mode,
            effects,
            effect_vars,
            effect_infers: Vec::new(),
            open_effects,
            forbid_behaviors,
            forbid_effects,
            forbid_all_effects,
            explicit_behaviors: Vec::new(),
            state,
            preconditions: closure_preconditions,
            postconditions: closure_postconditions,
            ..unknown_callable()
        }))
    }

    /// Collect outer linear roots by use, excluding local temporaries and
    /// distinguishing by-value use from observing the same resource.
    pub(crate) fn linear_captures(
        &mut self,
        env: &Env,
        span: Span,
        body: ExprId,
    ) -> (
        HashSet<lang_hir::DefinitionId>,
        HashSet<lang_hir::DefinitionId>,
    ) {
        let body_span = self.ast(env.ctx.file).expr(body).span;
        let is_outer_span =
            |s: Span| !(s.file == span.file && s.start >= span.start && s.end <= span.end);
        let mut outer_must_consume: HashSet<lang_hir::DefinitionId> = HashSet::new();
        for (_, id) in self.hir.references_within(body_span) {
            let def = self.hir.definition(id);
            if def.kind == lang_hir::DefinitionKind::Local
                && is_outer_span(def.name.span)
                && let Some(ty) = self.bindings.get(&id).cloned()
                && self.is_must_consume_ty(env, &ty)
            {
                outer_must_consume.insert(id);
            }
        }
        let mut consumed_linear: HashSet<lang_hir::DefinitionId> = HashSet::new();
        let mut borrowed_linear: HashSet<lang_hir::DefinitionId> = HashSet::new();
        if !outer_must_consume.is_empty() {
            self.collect_closure_linear_uses(
                env,
                body,
                &outer_must_consume,
                false,
                &mut consumed_linear,
                &mut borrowed_linear,
            );
        }
        (consumed_linear, borrowed_linear)
    }

    fn collect_closure_linear_uses(
        &mut self,
        env: &Env,
        expr: ExprId,
        outer_linear: &HashSet<lang_hir::DefinitionId>,
        borrowed: bool,
        consumed: &mut HashSet<lang_hir::DefinitionId>,
        borrowed_out: &mut HashSet<lang_hir::DefinitionId>,
    ) {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        let node_span = node.span;
        let expr_val = node.value.clone();
        match expr_val {
            syntax::Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span)
                    && outer_linear.contains(&id)
                {
                    if borrowed {
                        borrowed_out.insert(id);
                    } else {
                        consumed.insert(id);
                    }
                }
            }
            syntax::Expr::Unary { value, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Cast { value, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    borrowed,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Binary { op, left, right } => {
                let left_is_place = matches!(
                    self.ast(env.ctx.file).expr(left).value,
                    syntax::Expr::Index { .. }
                        | syntax::Expr::Member { .. }
                        | syntax::Expr::Raw { .. }
                );
                self.collect_closure_linear_uses(
                    env,
                    left,
                    outer_linear,
                    op.value == "=" && left_is_place,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    right,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Pipeline {
                value,
                mode,
                target,
                ..
            } => {
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared),
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    target,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::In { value, target, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                match target {
                    syntax::InTarget::Expr(e) => {
                        self.collect_closure_linear_uses(
                            env,
                            e,
                            outer_linear,
                            true,
                            consumed,
                            borrowed_out,
                        );
                    }
                    syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.collect_closure_linear_uses(
                                env,
                                s,
                                outer_linear,
                                false,
                                consumed,
                                borrowed_out,
                            );
                        }
                        if let Some(e) = end {
                            self.collect_closure_linear_uses(
                                env,
                                e,
                                outer_linear,
                                false,
                                consumed,
                                borrowed_out,
                            );
                        }
                    }
                }
            }
            syntax::Expr::Derive { base, body, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    base,
                    outer_linear,
                    true,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    body,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Member { base, member, .. } => {
                let expr_is_linear = self
                    .types
                    .get(&node_span)
                    .cloned()
                    .is_some_and(|t| self.is_must_consume_ty(env, &t));
                self.collect_closure_linear_uses(
                    env,
                    base,
                    outer_linear,
                    borrowed || !expr_is_linear,
                    consumed,
                    borrowed_out,
                );
                if let syntax::Member::Computed(key) = member {
                    self.collect_closure_linear_uses(
                        env,
                        key,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Raw { base, .. } => {
                let expr_is_linear = self
                    .types
                    .get(&node_span)
                    .cloned()
                    .is_some_and(|t| self.is_must_consume_ty(env, &t));
                self.collect_closure_linear_uses(
                    env,
                    base,
                    outer_linear,
                    borrowed || !expr_is_linear,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Index { base, index, .. } => {
                let expr_is_linear = self
                    .types
                    .get(&node_span)
                    .cloned()
                    .is_some_and(|t| self.is_must_consume_ty(env, &t));
                self.collect_closure_linear_uses(
                    env,
                    base,
                    outer_linear,
                    borrowed || !expr_is_linear,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    index,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.collect_closure_linear_uses(
                        env,
                        s,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
                if let Some(e) = end {
                    self.collect_closure_linear_uses(
                        env,
                        e,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Call { callee, args } => {
                self.collect_closure_linear_uses(
                    env,
                    callee,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                for arg in args {
                    self.collect_closure_linear_uses(
                        env,
                        arg.value,
                        outer_linear,
                        matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared),
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Wrap { args, .. } => {
                for arg in args {
                    self.collect_closure_linear_uses(
                        env,
                        arg.value,
                        outer_linear,
                        matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared),
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::DynamicMember { member, args, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    member,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                if let Some(args) = args {
                    for arg in args {
                        self.collect_closure_linear_uses(
                            env,
                            arg.value,
                            outer_linear,
                            matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared),
                            consumed,
                            borrowed_out,
                        );
                    }
                }
            }
            syntax::Expr::Record { fields, spread, .. } => {
                for field in fields {
                    let f_bor = matches!(field.storage.mode, Mode::Ref | Mode::Mut | Mode::Shared);
                    if let Some(val) = field.explicit_value() {
                        self.collect_closure_linear_uses(
                            env,
                            val,
                            outer_linear,
                            f_bor,
                            consumed,
                            borrowed_out,
                        );
                    } else if let Some(id) = self.resolve(field.name.span)
                        && outer_linear.contains(&id)
                    {
                        if f_bor {
                            borrowed_out.insert(id);
                        } else {
                            consumed.insert(id);
                        }
                    }
                }
                if let Some(sp) = spread {
                    self.collect_closure_linear_uses(
                        env,
                        sp,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::MappedRecord {
                iterable,
                key,
                value,
                ..
            } => {
                self.collect_closure_linear_uses(
                    env,
                    iterable,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    key,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Array(items) | syntax::Expr::Tuple(items) => {
                for item in items {
                    self.collect_closure_linear_uses(
                        env,
                        item,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Map(entries) => {
                for (k, v) in entries {
                    self.collect_closure_linear_uses(
                        env,
                        k,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                    self.collect_closure_linear_uses(
                        env,
                        v,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::ArrayComp {
                mode,
                pattern,
                source,
                body,
                ..
            } => {
                let pat_span = self.ast(env.ctx.file).pattern(pattern).span;
                let pat_linear = self
                    .types
                    .get(&pat_span)
                    .cloned()
                    .is_some_and(|t| self.is_must_consume_ty(env, &t));
                self.collect_closure_linear_uses(
                    env,
                    source,
                    outer_linear,
                    matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared) || !pat_linear,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    body,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::MapComp {
                mode,
                pattern,
                source,
                key,
                value,
                ..
            } => {
                let pat_span = self.ast(env.ctx.file).pattern(pattern).span;
                let pat_linear = self
                    .types
                    .get(&pat_span)
                    .cloned()
                    .is_some_and(|t| self.is_must_consume_ty(env, &t));
                self.collect_closure_linear_uses(
                    env,
                    source,
                    outer_linear,
                    matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared) || !pat_linear,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    key,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::MappedTuple {
                iterable, value, ..
            } => {
                self.collect_closure_linear_uses(
                    env,
                    iterable,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Interpolated(parts) => {
                for part in parts {
                    if let syntax::StringPart::Interpolation(e) = part {
                        self.collect_closure_linear_uses(
                            env,
                            e,
                            outer_linear,
                            false,
                            consumed,
                            borrowed_out,
                        );
                    }
                }
            }
            syntax::Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => {
                if is_meta {
                    if let Some(&decision) = self.staging.meta_if_decisions.get(&node_span) {
                        if decision {
                            self.collect_closure_linear_uses(
                                env,
                                yes,
                                outer_linear,
                                false,
                                consumed,
                                borrowed_out,
                            );
                        } else if let Some(no_expr) = no {
                            self.collect_closure_linear_uses(
                                env,
                                no_expr,
                                outer_linear,
                                false,
                                consumed,
                                borrowed_out,
                            );
                        }
                    }
                    return;
                }
                self.collect_condition_linear_uses(
                    env,
                    &condition,
                    outer_linear,
                    consumed,
                    borrowed_out,
                );
                self.collect_closure_linear_uses(
                    env,
                    yes,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                if let Some(no_expr) = no {
                    self.collect_closure_linear_uses(
                        env,
                        no_expr,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Match {
                is_meta,
                mode,
                value,
                arms,
            } => {
                if is_meta {
                    if let Some(&idx) = self.staging.meta_match_decisions.get(&node_span)
                        && let Some(arm) = arms.get(idx)
                        && let Some((_, _, body)) = arm.as_case()
                    {
                        self.collect_closure_linear_uses(
                            env,
                            body,
                            outer_linear,
                            false,
                            consumed,
                            borrowed_out,
                        );
                    }
                    return;
                }
                self.collect_closure_linear_uses(
                    env,
                    value,
                    outer_linear,
                    matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared),
                    consumed,
                    borrowed_out,
                );
                for arm in &arms {
                    arm.for_each_case(&mut |_, guard, body| {
                        if let Some(guard) = guard {
                            self.collect_condition_linear_uses(
                                env,
                                guard,
                                outer_linear,
                                consumed,
                                borrowed_out,
                            );
                        }
                        self.collect_closure_linear_uses(
                            env,
                            body,
                            outer_linear,
                            false,
                            consumed,
                            borrowed_out,
                        );
                    });
                }
            }
            syntax::Expr::GuardMatch { is_meta, arms } => {
                if is_meta {
                    if let Some(&idx) = self.staging.meta_match_decisions.get(&node_span)
                        && let Some(arm) = arms.get(idx)
                    {
                        let body = match arm {
                            syntax::GuardArm::Wildcard(b)
                            | syntax::GuardArm::Cond { body: b, .. } => *b,
                        };
                        self.collect_closure_linear_uses(
                            env,
                            body,
                            outer_linear,
                            false,
                            consumed,
                            borrowed_out,
                        );
                    }
                    return;
                }
                for arm in arms {
                    match arm {
                        syntax::GuardArm::Wildcard(b) => {
                            self.collect_closure_linear_uses(
                                env,
                                b,
                                outer_linear,
                                false,
                                consumed,
                                borrowed_out,
                            );
                        }
                        syntax::GuardArm::Cond { condition, body } => {
                            self.collect_condition_linear_uses(
                                env,
                                &condition,
                                outer_linear,
                                consumed,
                                borrowed_out,
                            );
                            self.collect_closure_linear_uses(
                                env,
                                body,
                                outer_linear,
                                false,
                                consumed,
                                borrowed_out,
                            );
                        }
                    }
                }
            }
            syntax::Expr::Per {
                source,
                mode,
                pattern,
                state,
                body,
                exit,
                ..
            } => {
                let pat_span = self.ast(env.ctx.file).pattern(pattern).span;
                let pat_linear = self
                    .types
                    .get(&pat_span)
                    .cloned()
                    .is_some_and(|t| self.is_must_consume_ty(env, &t));
                let is_borrowed =
                    matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared) || !pat_linear;
                self.collect_closure_linear_uses(
                    env,
                    source,
                    outer_linear,
                    is_borrowed,
                    consumed,
                    borrowed_out,
                );
                if let Some(st) = state {
                    let st_borrowed = matches!(st.mode, Mode::Ref | Mode::Mut | Mode::Shared);
                    self.collect_closure_linear_uses(
                        env,
                        st.value,
                        outer_linear,
                        st_borrowed,
                        consumed,
                        borrowed_out,
                    );
                }
                self.collect_closure_linear_uses(
                    env,
                    body,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                if let Some(ex) = exit {
                    self.collect_closure_linear_uses(
                        env,
                        ex,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Loop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    let is_borrowed = matches!(init.mode, Mode::Ref | Mode::Mut | Mode::Shared);
                    self.collect_closure_linear_uses(
                        env,
                        init.value,
                        outer_linear,
                        is_borrowed,
                        consumed,
                        borrowed_out,
                    );
                }
                self.collect_closure_linear_uses(
                    env,
                    body,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
                if let Some(ex) = exit {
                    self.collect_closure_linear_uses(
                        env,
                        ex,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::RecurJump { args } => {
                for arg in args {
                    self.collect_closure_linear_uses(
                        env,
                        arg.value,
                        outer_linear,
                        matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared),
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Block {
                statements,
                helpers,
            } => {
                for stmt_id in statements.into_iter().chain(helpers) {
                    self.collect_stmt_linear_uses(
                        env,
                        stmt_id,
                        outer_linear,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Closure { body, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    body,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::Transfer { value: Some(v), .. } => {
                self.collect_closure_linear_uses(
                    env,
                    v,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::Expr::TailJump { args, .. } => {
                for a in args {
                    self.collect_closure_linear_uses(
                        env,
                        a.value,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::Expr::Unit
            | syntax::Expr::Literal(_)
            | syntax::Expr::Quote(_)
            | syntax::Expr::Meta(_)
            | syntax::Expr::Accessor(_)
            | syntax::Expr::Transfer { value: None, .. }
            | syntax::Expr::Macro(_)
            | syntax::Expr::Hole => {}
        }
    }

    fn collect_condition_linear_uses(
        &mut self,
        env: &Env,
        condition: &syntax::Condition,
        outer_linear: &HashSet<lang_hir::DefinitionId>,
        consumed: &mut HashSet<lang_hir::DefinitionId>,
        borrowed_out: &mut HashSet<lang_hir::DefinitionId>,
    ) {
        for item in &condition.items {
            match item {
                syntax::ConditionItem::Expr(e) => {
                    self.collect_closure_linear_uses(
                        env,
                        *e,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
                syntax::ConditionItem::Let { mode, value, .. } => {
                    self.collect_closure_linear_uses(
                        env,
                        *value,
                        outer_linear,
                        matches!(mode, Mode::Ref | Mode::Mut | Mode::Shared),
                        consumed,
                        borrowed_out,
                    );
                }
            }
        }
    }

    fn collect_stmt_linear_uses(
        &mut self,
        env: &Env,
        stmt_id: syntax::StmtId,
        outer_linear: &HashSet<lang_hir::DefinitionId>,
        consumed: &mut HashSet<lang_hir::DefinitionId>,
        borrowed_out: &mut HashSet<lang_hir::DefinitionId>,
    ) {
        let kind = self.ast(env.ctx.file).stmt(stmt_id).value.kind.clone();
        match kind {
            syntax::StmtKind::Expr(e) | syntax::StmtKind::Defer { body: e, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    e,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::StmtKind::Binding(b) => {
                if let Some(val) = b.value {
                    self.collect_closure_linear_uses(
                        env,
                        val,
                        outer_linear,
                        matches!(b.storage.mode, Mode::Ref | Mode::Mut | Mode::Shared),
                        consumed,
                        borrowed_out,
                    );
                }
                if let Some(fb) = b.fallback {
                    self.collect_closure_linear_uses(
                        env,
                        fb,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::StmtKind::With(handlers) => {
                for h in handlers {
                    self.collect_closure_linear_uses(
                        env,
                        h.value,
                        outer_linear,
                        matches!(h.mode, Mode::Ref | Mode::Mut | Mode::Shared),
                        consumed,
                        borrowed_out,
                    );
                }
            }
            syntax::StmtKind::WithCall { call, .. } => {
                self.collect_closure_linear_uses(
                    env,
                    call,
                    outer_linear,
                    false,
                    consumed,
                    borrowed_out,
                );
            }
            syntax::StmtKind::Function(f) => {
                if let Some(body) = f.body {
                    self.collect_closure_linear_uses(
                        env,
                        body,
                        outer_linear,
                        false,
                        consumed,
                        borrowed_out,
                    );
                }
            }
            _ => {}
        }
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
            (Ty::Callable(f), Ty::Callable(a)) if f.open_effects => {
                for eff in &a.effects {
                    if !f.effects.iter().any(|cov| self.effect_covers(cov, eff)) {
                        env.flow.effects.effects_seen.insert(eff.clone());
                    }
                }
                for &var in &a.effect_vars {
                    if !f.effect_vars.contains(&var) {
                        env.flow.effects.effect_vars_seen.insert(var);
                    }
                }
                if a.is_unrestricted_open() {
                    env.flow.effects.open_effects_seen = true;
                    env.flow.effects.record_open_forbids(&a.forbid_effects);
                } else if a.is_direct_open() {
                    env.flow.effects.direct_open_effects_seen = true;
                    env.flow.effects.record_open_forbids(&a.forbid_effects);
                }
            }
            (Ty::Array(fm), Ty::Array(am)) => {
                self.collect_open_callback_effects_seen(env, &fm.ty, &am.ty);
            }
            (Ty::Map(fk, fv), Ty::Map(ak, av)) => {
                self.collect_open_callback_effects_seen(env, fk, ak);
                self.collect_open_callback_effects_seen(env, &fv.ty, &av.ty);
            }
            (Ty::Set(fe), Ty::Set(ae)) => {
                self.collect_open_callback_effects_seen(env, fe, ae);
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
}
