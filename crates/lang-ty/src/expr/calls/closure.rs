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
        let mut local = env.clone();
        local.fn_ctx_mut().current_mut_params.clear();
        local.fn_ctx_mut().current_ref_params.clear();
        local.fn_ctx_mut().via_param_defs.clear();
        local.flow.refinements.unpacked.clear();
        // Closures may be invoked after outer live/var bindings are mutated; wipe all outer live facts.
        local
            .flow
            .refinements
            .options
            .retain(|p, _| !self.locals.live.contains(&p.root));
        local.flow.refinements.dbm.forget_matching(|a| match a {
            crate::solver::Atom::Val(p) | crate::solver::Atom::Len(p) => {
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
        local.fn_ctx_mut().exit_where_proofs.clear();
        local.fn_ctx_mut().active_handler_return_proofs = None;
        let pending_cb_proofs =
            std::mem::take(&mut self.proof_scratch.pending_closure_param_proofs);
        let pending_handler = self.proof_scratch.pending_handler_proofs.take();
        local.flags.checking_fn_tail = false;
        local.frame.active_defers.clear();
        let mut parameters = Vec::new();
        let mut closure_param_ids: Vec<Option<lang_hir::DefinitionId>> = Vec::new();
        let mut closure_has_explicit_refinement = false;
        if params.is_empty()
            && self.ast(env.ctx.file).is_synthetic_span(span)
            && let Some(exp) = expected_call
            && !exp.parameters.is_empty()
        {
            for exp_param in &exp.parameters {
                if matches!(exp_param.mode, Mode::Plain | Mode::New | Mode::Via)
                    && self.is_must_consume_ty(&local, &exp_param.ty)
                    && !env.flags.shadow
                {
                    self.error(
                        Code::E0625,
                        span,
                        "with expression omits 'as' binding for must-consume linear callback parameter",
                    );
                }
                parameters.push(Parameter {
                    label: None,
                    mode: exp_param.mode,
                    ty: exp_param.ty.clone(),
                    optional: false,
                    is_meta: exp_param.is_meta,
                });
                closure_param_ids.push(None);
            }
        }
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
            if mode != Mode::Plain
                && let Some(Some(pid)) = closure_param_ids.last()
            {
                self.locals.live_mode_defs.insert(*pid);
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
        let result_has_refinement =
            !infer_result
                && local.fn_ctx.expected_return.as_ref().is_some_and(|t| {
                    matches!(self.normalize(t), Ty::Refined(_, _) | Ty::Literal(_))
                });
        local.flags.checking_fn_tail = result_has_refinement;
        let result = self.expr(&mut local, body, target.as_ref());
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
        let inferred_direct_open = !open_effects
            && !env.flow.effects.direct_open_effects_seen
            && local.flow.effects.direct_open_effects_seen;
        let open_effects = open_effects || inferred_direct_open;
        let mut mv = HashSet::new();
        let mut rc = HashSet::new();
        let mut ho = false;
        self.collect_loop_mutations(&local, body, &mut mv, &mut rc, &mut ho);
        let body_span = self.ast(env.ctx.file).expr(body).span;
        let is_outer_span =
            |s: Span| !(s.file == span.file && s.start >= span.start && s.end <= span.end);
        let is_outer_live = |id: &lang_hir::DefinitionId| {
            self.locals.live.contains(id) && is_outer_span(self.hir.definition(*id).name.span)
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
        } else if expected_call.is_some_and(|sig| sig.is_detach()) {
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
        } else if captures_live_outer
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
            })
        {
            vec![crate::StateClause::UpRef]
        } else {
            Vec::new()
        };
        let result_mode = match expected_call {
            Some(exp) if exp.result_mode == Mode::New => Mode::New,
            _ => Mode::Plain,
        };
        if env.ctx.phase == Phase::TypeEval
            && expected_call.is_none()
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
        let forbid_effects = forbid_row.concrete;
        let forbid_all_effects = forbid_all_span.is_some();
        Ty::Callable(Arc::new(Callable {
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
                } else if a.is_direct_open() {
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
}
