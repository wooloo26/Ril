mod analysis;
mod jump;

use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Expr, ExprId, Mode};

use crate::{
    Ty,
    check::{Checker, Env},
};

pub(super) const LOOP_RES_VAL_ATOM: crate::solver::Atom = crate::solver::Atom::Temp(u32::MAX);
pub(super) const LOOP_RES_LEN_ATOM: crate::solver::Atom = crate::solver::Atom::Temp(u32::MAX - 1);

impl Checker<'_> {
    pub(crate) fn ty_has_len(&self, ty: &Ty) -> bool {
        let norm = self.normalize(ty);
        let base = norm.erased_base();
        matches!(
            base,
            Ty::Array(_) | Ty::Str | Ty::Bytes | Ty::Map(..) | Ty::Set(_)
        ) || base.as_set(self.hir).is_some()
            || matches!(base, Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition))
    }
    fn collect_loop_pat_defs(
        &self,
        file: lang_source::span::FileId,
        pat: syntax::PatternId,
        out: &mut Vec<DefinitionId>,
    ) {
        match &self.ast(file).pattern(pat).value {
            syntax::Pattern::Binding(_, name) => {
                if let Some(d) = self.resolve(name.span) {
                    out.push(d);
                }
            }
            syntax::Pattern::RangeBind { lo, hi, .. } => {
                if let Some(d) = self.resolve(lo.span) {
                    out.push(d);
                }
                if let Some(d) = self.resolve(hi.span) {
                    out.push(d);
                }
            }
            syntax::Pattern::Tuple(items)
            | syntax::Pattern::Wrap(_, items)
            | syntax::Pattern::Or(items) => {
                for &item in items {
                    self.collect_loop_pat_defs(file, item, out);
                }
            }
            syntax::Pattern::Slice { elements, .. } => {
                for &item in elements {
                    self.collect_loop_pat_defs(file, item, out);
                }
            }
            syntax::Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.collect_loop_pat_defs(file, *p, out);
            }
            syntax::Pattern::Constructor(_, Some(items)) => {
                for &item in items {
                    self.collect_loop_pat_defs(file, item, out);
                }
            }
            syntax::Pattern::Record { fields, rest } => {
                for field in fields {
                    if let Some(p) = field.pattern {
                        self.collect_loop_pat_defs(file, p, out);
                    } else if let Some(d) = self.resolve(field.name.span) {
                        out.push(d);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && let Some(d) = self.resolve(rest_name.span)
                {
                    out.push(d);
                }
            }
            syntax::Pattern::Rest(Some(name)) => {
                if let Some(d) = self.resolve(name.span) {
                    out.push(d);
                }
            }
            syntax::Pattern::Subset { binding, .. }
            | syntax::Pattern::Typed {
                pattern: binding, ..
            } => self.collect_loop_pat_defs(file, *binding, out),
            _ => {}
        }
    }

    fn project_out_loop_atoms(
        dbm: &mut crate::solver::Dbm,
        local_state_defs: &HashSet<DefinitionId>,
        loop_bound_ids: &HashSet<u32>,
        iter_len_ids: &[u32],
        iter_val_ids: &[u32],
    ) {
        use crate::solver::Atom;
        dbm.project_out(|a| match a {
            Atom::Val(p) | Atom::Len(p) => local_state_defs.contains(&p.root),
            Atom::LoopBound(id) => loop_bound_ids.contains(id),
            Atom::IterLen(id) => iter_len_ids.contains(id),
            Atom::IterVal(id) => iter_val_ids.contains(id),
            Atom::PopPreLen(_) => true,
            _ => false,
        });
    }

    /// Materialize each exit's expression facts before projecting out
    /// loop-local variables. Only bounds common to all exits survive the join.
    fn constrain_loop_result(
        &self,
        dctx: crate::env::DbmCtx<'_>,
        dbm: &mut crate::solver::Dbm,
        expr: ExprId,
    ) {
        self.constrain_expr(dctx, dbm, &LOOP_RES_VAL_ATOM, expr);
        self.seed_expr_ty_refinements_on_atom(dctx, dbm, &LOOP_RES_VAL_ATOM, expr);
    }

    fn export_loop_result_proofs(
        env: &mut Env,
        expr_id: ExprId,
        dbm: &mut crate::solver::Dbm,
        is_len: bool,
    ) {
        use crate::proofs::{CallReturnProof, ReturnAtom};
        use crate::solver::ProofPred;
        let target_atom = if is_len {
            &LOOP_RES_LEN_ATOM
        } else {
            &LOOP_RES_VAL_ATOM
        };
        let bounds = dbm.extract_atom_diff_bounds(target_atom);
        if !bounds.is_empty() {
            let mut proofs = Vec::with_capacity(bounds.len());
            for (target_is_lhs, other, c) in bounds {
                let subj = Some(if is_len {
                    ReturnAtom::SubjectLen(Vec::new())
                } else {
                    ReturnAtom::SubjectVal(Vec::new())
                });
                let other_ra = other.map(ReturnAtom::Caller);
                let pred = if target_is_lhs {
                    ProofPred::diff_le(subj, other_ra, c)
                } else {
                    ProofPred::diff_le(other_ra, subj, c)
                };
                proofs.push(CallReturnProof {
                    pred,
                    is_payload: false,
                });
            }
            env.flow
                .refinements
                .call_proofs
                .entry(expr_id)
                .or_default()
                .extend(proofs);
        }
        dbm.forget(&LOOP_RES_VAL_ATOM);
        dbm.forget(&LOOP_RES_LEN_ATOM);
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::expr) fn check_per_loop(
        &mut self,
        env: &mut Env,
        expr_id: ExprId,
        (is_meta, source, mode, mode_span, pattern): (
            bool,
            ExprId,
            Mode,
            Option<Span>,
            syntax::PatternId,
        ),
        state: Option<&syntax::LoopInit>,
        spec: &syntax::LoopSpec,
        (body, exit): (ExprId, Option<ExprId>),
        ctx: &mut super::ExprCheckCtx<'_>,
    ) -> Ty {
        let super::ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
            ..
        } = *ctx;
        if is_meta {
            return self.check_meta_per(env, source, pattern, body, span);
        }
        use crate::check::{RecurFrame, RecurSlot};
        use crate::sct::{LoopBreakTrack, LoopFrameKind, PerFoldState};
        use crate::solver::{Atom, Dbm, Place};

        let is_fold = state.is_some();
        let mut loop_bound_ids: HashSet<u32> = HashSet::new();
        let mut iter_val_ids: Vec<u32> = Vec::new();

        let (elem_ty, mut facts) = self.resolve_in_source(env, source);

        let evaluated_state = state.map(|st| {
            let pat_node = self.ast(env.ctx.file).pattern(st.pattern).clone();
            let val_span = self.ast(env.ctx.file).expr(st.value).span;
            let (acc_ty, inner_pat) = match &pat_node.value {
                syntax::Pattern::Typed {
                    pattern: inner,
                    ty: ty_id,
                } => {
                    let ann_ty = self.type_expr(env, *ty_id);
                    let val_ty = self.expr(env, st.value, Some(&ann_ty));
                    self.require(env, val_span, &val_ty, &ann_ty);
                    let norm_ann = self.normalize(&ann_ty);
                    if !env.flags.shadow && matches!(norm_ann, Ty::Refined(..) | Ty::Literal(_)) {
                        self.verify_ty_refinements(
                            env,
                            st.value,
                            &norm_ann,
                            val_span,
                            "initial `per` accumulator does not satisfy state refinement",
                        );
                    }
                    (norm_ann, *inner)
                }
                _ => {
                    let raw_ty = self.expr(env, st.value, expected);
                    let state_ty = match self.normalize(&raw_ty) {
                        Ty::Literal(v) => Ty::literal_base(&v),
                        other => other,
                    };
                    (state_ty, st.pattern)
                }
            };
            if !matches!(acc_ty, Ty::Unknown | Ty::Never) {
                let shape = self.pattern_shape(env, inner_pat, &acc_ty);
                if self.useful(env, &[shape], crate::coverage::Shape::Any, &acc_ty) {
                    self.error(
                        Code::E0345,
                        self.ast(env.ctx.file).pattern(inner_pat).span,
                        "per accumulator pattern must be irrefutable",
                    );
                }
            }
            (st, acc_ty, inner_pat)
        });

        let mut loop_env = Box::new(env.clone());
        self.snapshot_in_range_bounds(
            env,
            &mut loop_env.flow.refinements.dbm,
            &mut facts,
            Some(&mut loop_bound_ids),
        );

        let mut slots = Vec::new();
        let mut init_constraints: Vec<(DefinitionId, ExprId)> = Vec::new();
        let mut all_state_defs: Vec<DefinitionId> = Vec::new();
        let mut fold_state: Option<PerFoldState> = None;

        if let Some((st, acc_ty, inner_pat)) = evaluated_state {
            self.pattern(&mut loop_env, inner_pat, &acc_ty);
            let (slot_mode, simple_def, simple_name) =
                if let syntax::Pattern::Binding(storage, name) =
                    &self.ast(env.ctx.file).pattern(inner_pat).value
                {
                    (
                        storage.mode,
                        self.resolve(name.span),
                        Some(name.value.clone()),
                    )
                } else {
                    (Mode::Plain, None, None)
                };
            if let Some(d) = simple_def {
                let live_callable = self.carries_live_callable_ty(env, &acc_ty);
                if matches!(slot_mode, Mode::Mut | Mode::Ref | Mode::Shared | Mode::Via) {
                    self.locals.live.insert(d);
                    self.locals.live_mode_defs.insert(d);
                    if slot_mode == Mode::Shared {
                        self.locals.shared_live.insert(d);
                    }
                    if self.is_non_writable_ty(env, &acc_ty) {
                        self.error(
                            Code::E0401,
                            self.ast(env.ctx.file).pattern(inner_pat).span,
                            "access modes require a writable type",
                        );
                    }
                } else if live_callable {
                    self.locals.live.insert(d);
                    self.locals.live_mode_defs.insert(d);
                }
                init_constraints.push((d, st.value));
                self.seed_ty_refinements(&mut loop_env, &Place::local(d), &acc_ty);
            }
            self.collect_loop_pat_defs(env.ctx.file, st.pattern, &mut all_state_defs);
            let acyclic = slot_mode == Mode::Plain && self.is_inductively_acyclic(env, &acc_ty);
            slots.push(RecurSlot {
                is_range: None,
                ty: acc_ty.clone(),
                simple_def,
                simple_name,
                acyclic_structural: acyclic,
            });
            fold_state = Some(PerFoldState {
                ty: acc_ty,
                simple_def,
            });
        }

        let elem_simple_def = {
            let mut cur = pattern;
            while let syntax::Pattern::Typed { pattern: inner, .. } =
                &self.ast(env.ctx.file).pattern(cur).value
            {
                cur = *inner;
            }
            if let syntax::Pattern::Binding(_, name) = &self.ast(env.ctx.file).pattern(cur).value {
                self.resolve(name.span)
            } else {
                None
            }
        };

        let (range_cursor_def, iter_counter) = match &facts {
            InSourceFacts::Range {
                inclusive,
                snapped: Some((lo, hi)),
                ..
            } => {
                if let Some(i_def) = elem_simple_def {
                    (
                        Some(i_def),
                        Some((
                            Atom::Val(Place::local(i_def)),
                            lo.clone(),
                            hi.clone(),
                            *inclusive,
                        )),
                    )
                } else {
                    let (k_id, k_atom) = loop_env.flow.refinements.dbm.fresh_iter_val();
                    iter_val_ids.push(k_id);
                    (None, Some((k_atom, lo.clone(), hi.clone(), *inclusive)))
                }
            }
            InSourceFacts::Array { .. }
            | InSourceFacts::Bytes
            | InSourceFacts::Map { .. }
            | InSourceFacts::Set { .. } => {
                let (len_id, len_snap) = loop_env.flow.refinements.dbm.fresh_loop_bound();
                loop_bound_ids.insert(len_id);
                self.constrain_len_expr(
                    env.dbm_ctx(),
                    &mut loop_env.flow.refinements.dbm,
                    &len_snap,
                    source,
                );
                let (k_id, k_atom) = loop_env.flow.refinements.dbm.fresh_iter_val();
                iter_val_ids.push(k_id);
                (None, Some((k_atom, Atom::Zero, len_snap, false)))
            }
            _ => (None, None),
        };

        // Pre-bind range cursor `i` as plain erased `Ty::Int` (NEVER annotated element type)
        // so `where` helpers and invariants can reference `i` without injecting body-only
        // element refinements into entry/header/exit states.
        if let Some(i_def) = range_cursor_def {
            self.bindings.insert(i_def, Ty::Int);
        }

        for &helper in &spec.helpers {
            self.statement(&mut loop_env, helper, false);
        }
        for inv in &spec.invariants {
            if matches!(inv.kind, syntax::WhereProofKind::Recur(_)) {
                self.diagnostics.push(
                    lang_source::diag::Diagnostic::error(
                        Code::E0120,
                        inv.span,
                        "'where recur(...)' is not allowed on 'per' loops because finite iteration is guaranteed to terminate",
                    )
                    .with_help(
                        "remove `where recur(...)`; `per` loops over ranges and collections terminate automatically",
                    ),
                );
            } else {
                self.check_where_proof_item(&mut loop_env, inv);
            }
        }

        self.repack_all_unpacked(
            env,
            span,
            "mutable invariant must be restored before entering 'per' loop",
        );

        let entry_dbm = {
            let mut d = (*loop_env.flow.refinements.dbm).clone();
            if let Some((ref cnt, ref lo, _, _)) = iter_counter {
                d.add_le(cnt.clone(), lo.clone(), 0);
                d.add_le(lo.clone(), cnt.clone(), 0);
            }
            for &(def_id, init_expr) in &init_constraints {
                if self.is_int_expr_in(env.ctx.file, init_expr) {
                    let p_atom = Atom::Val(Place::local(def_id));
                    self.constrain_expr(env.dbm_ctx(), &mut d, &p_atom, init_expr);
                } else if slots
                    .iter()
                    .find(|s| s.simple_def == Some(def_id))
                    .is_some_and(|s| self.ty_has_len(&s.ty))
                {
                    let len_atom = Atom::Len(Place::local(def_id));
                    self.constrain_len_expr(env.dbm_ctx(), &mut d, &len_atom, init_expr);
                }
            }
            d.forget_temps();
            d
        };

        if !spec.invariants.is_empty() {
            let mut entry_env = Box::new((*loop_env).clone());
            entry_env.flow.refinements.dbm = entry_dbm.clone().into();
            self.verify_loop_invariants(
                &mut entry_env,
                &spec.invariants,
                span,
                "'per' loop invariant not satisfied on entry",
            );
        }

        let (mut loop_dbm, varying_outer, inv_lens, inv_vals) =
            self.loop_fallback_dbm_detailed(env, &loop_env.flow.refinements.dbm, body);
        loop_env
            .frame
            .merge_loop_invalidations(&inv_lens, &inv_vals);
        if let Some((ref cnt, ref lo, ref hi, inclusive)) = iter_counter {
            loop_dbm.add_le(lo.clone(), cnt.clone(), 0);
            let bonus = i128::from(inclusive);
            if entry_dbm.entails_le(lo, hi, bonus) {
                loop_dbm.add_le(cnt.clone(), hi.clone(), bonus);
            }
        }
        for &vid in &env.fn_ctx.via_param_defs {
            if varying_outer.contains(&vid) {
                loop_env.flow.refinements.protected_via_lens.insert(vid);
            }
        }
        let varying_outer_spans: HashSet<Span> = varying_outer
            .iter()
            .map(|&id| self.hir.definition(id).name.span)
            .collect();
        self.proofs
            .recur_varying_outer
            .insert(span, varying_outer_spans);

        let widen_iter = {
            let mut all_defs_set = HashSet::new();
            self.collect_pattern_def_ids(env.ctx.file, pattern, &mut all_defs_set);
            let all_defs: Vec<DefinitionId> = all_defs_set.into_iter().collect();
            let is_bytes = matches!(&facts, InSourceFacts::Bytes);
            crate::narrowing::WidenIterInit {
                def_id: elem_simple_def,
                all_defs,
                counter: iter_counter.clone(),
                is_bytes,
            }
        };
        let thresholds = self.collect_loop_thresholds(env.ctx.file, body);
        let widen_iters = [widen_iter];
        let widened_opt = self.infer_widened_loop_dbm(
            env,
            &crate::narrowing::WidenLoopInput {
                entry_base_dbm: &loop_env.flow.refinements.dbm,
                init_constraints: &init_constraints,
                range_init_constraints: &[],
                iter_inits: &widen_iters,
                auto_step_unit: !is_fold,
                thresholds: &thresholds,
                slots: &slots,
                single_cursors: &[],
                all_state_defs: &all_state_defs,
                body,
            },
        );
        if let Some(ref widened) = widened_opt {
            loop_dbm.meet_verified_from(widened);
        }

        loop_env.flow.refinements.dbm = loop_dbm.into();
        for &d in &all_state_defs {
            if let Some(bound_ty) = self.bindings.get(&d).cloned() {
                self.seed_type_invariants(&mut loop_env, &Place::local(d), &bound_ty);
            }
        }
        for slot in &slots {
            if let Some(d) = slot.simple_def {
                self.seed_ty_refinements(&mut loop_env, &Place::local(d), &slot.ty);
            }
        }
        let inv_env = Box::new((*loop_env).clone());
        let pre_inv_header_dbm = if !env.flags.shadow && !spec.invariants.is_empty() {
            Some(loop_env.flow.refinements.dbm.clone())
        } else {
            None
        };
        if let Some(ref pre_dbm) = pre_inv_header_dbm {
            self.detect_redundant_loop_invariants(&inv_env, pre_dbm, None, &spec.invariants);
        }
        self.seed_loop_invariants(
            &inv_env,
            &mut loop_env.flow.refinements.dbm,
            &spec.invariants,
        );

        let header_env = Box::new((*loop_env).clone());
        let all_iter_defs =
            self.bind_in_pattern(&mut loop_env, (mode, mode_span), pattern, &elem_ty, &facts);
        if range_cursor_def.is_none()
            && let Some((ref cnt, ref lo, ref hi, inclusive)) = iter_counter
        {
            let guard_bound = if inclusive { 0 } else { -1 };
            loop_env
                .flow
                .refinements
                .dbm
                .add_le(lo.clone(), cnt.clone(), 0);
            loop_env
                .flow
                .refinements
                .dbm
                .add_le(cnt.clone(), hi.clone(), guard_bound);
        }

        let entry_defer_depth = loop_env.frame.active_defers.len();
        let for_tail_inside = check_tail && fold_state.is_none() && exit.is_some();
        let break_expected = if let Some(ref fs) = fold_state {
            Some(fs.ty.clone())
        } else if exit.is_some() {
            expected.cloned()
        } else {
            Some(Ty::Unit)
        };
        loop_env.frame.recur_frame = Some(Box::new(RecurFrame {
            kind: LoopFrameKind::Per {
                state: fold_state.clone(),
                range_cursor_def,
                break_expected,
                has_exit: exit.is_some(),
            },
            slots,
            invariants: spec.invariants.clone(),
            rank_measures: Vec::new(),
            loop_span: span,
            varying_outer,
            all_state_defs: all_state_defs.clone(),
            tracked_containers: Vec::new(),
            tracked_int_places: Vec::new(),
            diff_pairs: Vec::new(),
            entry_defer_depth,
            is_fn_tail: for_tail_inside,
        }));
        self.proof_scratch
            .loop_breaks
            .insert(span, LoopBreakTrack::default());

        let mut unrolled_items: Option<Vec<crate::Value>> = None;
        if !is_meta
            && env.ctx.phase != crate::check::Phase::Runtime
            && self.for_body_needs_static_unroll(env.ctx.file, body)
        {
            for &def_id in &all_iter_defs {
                self.staging.meta_parameters.insert(def_id);
            }
            match self.eval_static_iterable_raw(env, source, span) {
                Ok(items) => {
                    if !env.flags.shadow {
                        self.staging.concrete_mapped.insert(span, items.clone());
                    }
                    unrolled_items = Some(items);
                }
                Err(_) => {
                    loop_env.flags.checking_mapped_dependent = true;
                }
            }
        }

        let body_span = self.ast(env.ctx.file).expr(body).span;
        let body_ty = if let Some(items) = unrolled_items {
            if items.is_empty() {
                fold_state.as_ref().map_or(Ty::Unit, |fs| fs.ty.clone())
            } else {
                let mut acc_ty = Ty::Never;
                for item in items {
                    let mut iter_env = Box::new((*loop_env).clone());
                    self.map_static_bindings(&mut iter_env, pattern, &item);
                    let found = if let Some(ref fs) = fold_state {
                        let f = self.expr(&mut iter_env, body, Some(&fs.ty));
                        if f != Ty::Never {
                            self.require(&iter_env, body_span, &f, &fs.ty);
                        }
                        f
                    } else {
                        self.expect(&mut iter_env, body, &Ty::Unit)
                    };
                    loop_env.merge_effects_from(&iter_env);
                    acc_ty = self.join(env, body_span, acc_ty, found);
                }
                acc_ty
            }
        } else if let Some(ref fs) = fold_state {
            let found = self.expr(&mut loop_env, body, Some(&fs.ty));
            if found != Ty::Never {
                self.require(&loop_env, body_span, &found, &fs.ty);
                if !env.flags.shadow
                    && matches!(self.normalize(&fs.ty), Ty::Refined(..) | Ty::Literal(_))
                {
                    self.verify_ty_refinements(
                        &mut loop_env,
                        body,
                        &fs.ty,
                        body_span,
                        "fold 'per' body does not satisfy accumulator refinement",
                    );
                }
                self.repack_all_unpacked(
                    &mut loop_env,
                    body_span,
                    "mutable invariant must be restored at end of 'per' iteration",
                );
                if !spec.invariants.is_empty() && !loop_env.flow.refinements.dbm.unsat {
                    let mut next_dbm = loop_env.flow.refinements.dbm.clone();
                    let acc_tmp = fs.simple_def.and_then(|acc_def| {
                        let tmp = next_dbm.fresh_temp();
                        if self.is_int_expr_in(env.ctx.file, body) {
                            self.constrain_expr(loop_env.dbm_ctx(), &mut next_dbm, &tmp, body);
                            Some((acc_def, true, tmp))
                        } else if self.ty_has_len(&fs.ty) {
                            self.constrain_len_expr(loop_env.dbm_ctx(), &mut next_dbm, &tmp, body);
                            Some((acc_def, false, tmp))
                        } else {
                            None
                        }
                    });
                    let cursor_tmp = range_cursor_def.map(|i_def| {
                        let tmp = next_dbm.fresh_temp();
                        next_dbm.add_eq(tmp.clone(), Atom::Val(Place::local(i_def)), 1);
                        (i_def, tmp)
                    });
                    if let Some((acc_def, is_int, _)) = &acc_tmp {
                        if *is_int {
                            next_dbm
                                .project_out(|a| matches!(a, Atom::Val(p) if p.root == *acc_def));
                        } else {
                            next_dbm
                                .project_out(|a| matches!(a, Atom::Len(p) if p.root == *acc_def));
                        }
                    }
                    if let Some((i_def, _)) = &cursor_tmp {
                        next_dbm.project_out(|a| matches!(a, Atom::Val(p) if p.root == *i_def));
                    }
                    if let Some((acc_def, is_int, tmp)) = acc_tmp {
                        if is_int {
                            next_dbm.add_eq(Atom::Val(Place::local(acc_def)), tmp, 0);
                        } else {
                            next_dbm.add_eq(Atom::Len(Place::local(acc_def)), tmp, 0);
                        }
                    }
                    if let Some((i_def, tmp)) = cursor_tmp {
                        next_dbm.add_eq(Atom::Val(Place::local(i_def)), tmp, 0);
                    }
                    next_dbm.forget_temps();
                    let mut next_env = Box::new((*loop_env).clone());
                    next_env.flow.refinements.dbm = next_dbm;
                    self.verify_loop_invariants(
                        &mut next_env,
                        &spec.invariants,
                        span,
                        "loop invariant is not preserved by 'per' iteration",
                    );
                }
            }
            found
        } else {
            let found = self.expect(&mut loop_env, body, &Ty::Unit);
            if found != Ty::Never && !loop_env.flow.refinements.dbm.unsat {
                self.repack_all_unpacked(
                    &mut loop_env,
                    body_span,
                    "mutable invariant must be restored at end of 'per' iteration",
                );
                if !spec.invariants.is_empty() {
                    if let Some(i_def) = range_cursor_def {
                        let mut next_dbm = loop_env.flow.refinements.dbm.clone();
                        let tmp_i = next_dbm.fresh_temp();
                        next_dbm.add_eq(tmp_i.clone(), Atom::Val(Place::local(i_def)), 1);
                        next_dbm.project_out(|a| matches!(a, Atom::Val(p) if p.root == i_def));
                        next_dbm.add_eq(Atom::Val(Place::local(i_def)), tmp_i, 0);
                        next_dbm.forget_temps();
                        let mut next_env = Box::new((*loop_env).clone());
                        next_env.flow.refinements.dbm = next_dbm;
                        self.verify_loop_invariants(
                            &mut next_env,
                            &spec.invariants,
                            span,
                            "loop invariant is not preserved by 'per' iteration",
                        );
                    } else {
                        self.verify_loop_invariants(
                            &mut loop_env,
                            &spec.invariants,
                            span,
                            "loop invariant is not preserved by 'per' iteration",
                        );
                    }
                }
            }
            found
        };
        let _ = body_ty;
        env.merge_effects_from(&loop_env);
        self.proofs.proved_terminating_loops.insert(span);

        let breaks_track = self
            .proof_scratch
            .loop_breaks
            .remove(&span)
            .unwrap_or_default();
        let mut local_state_defs: HashSet<DefinitionId> = all_state_defs.into_iter().collect();
        local_state_defs.extend(all_iter_defs);

        // Exact 2-branch exhaustion state:
        // - branch_a (lo <= hi + bonus): header invariant with counter == hi + bonus
        // - branch_b (lo > hi + bonus, 0 iterations): pre-loop entry state with counter == lo
        let exhaust_dbm: Dbm = if let Some((ref cnt, ref lo, ref hi, inclusive)) = iter_counter {
            let bonus = i128::from(inclusive);
            let mut branch_a = (*header_env.flow.refinements.dbm).clone();
            if !branch_a.unsat {
                branch_a.add_le(lo.clone(), hi.clone(), bonus);
                branch_a.add_eq(cnt.clone(), hi.clone(), bonus);
            }
            let mut branch_b = entry_dbm.clone();
            if !branch_b.unsat {
                branch_b.add_le(hi.clone(), lo.clone(), -(bonus + 1));
                branch_b.add_eq(cnt.clone(), lo.clone(), 0);
            }
            Dbm::join(&branch_a, &branch_b)
        } else {
            (*header_env.flow.refinements.dbm).clone()
        };

        if let Some(fs) = fold_state {
            let mut result_ty = fs.ty;
            let mut out_dbm = exhaust_dbm;
            let track_int_result = self.normalize(&result_ty).erased_base() == Ty::Int;
            let track_len_result = !track_int_result && self.ty_has_len(&result_ty);
            if !out_dbm.unsat
                && let Some(acc_def) = fs.simple_def
            {
                if track_int_result {
                    out_dbm.add_eq(LOOP_RES_VAL_ATOM, Atom::Val(Place::local(acc_def)), 0);
                } else if track_len_result {
                    out_dbm.add_eq(LOOP_RES_LEN_ATOM, Atom::Len(Place::local(acc_def)), 0);
                }
            }
            Self::project_out_loop_atoms(
                &mut out_dbm,
                &local_state_defs,
                &loop_bound_ids,
                &[],
                &iter_val_ids,
            );
            for (b_ty, b_span, mut b_dbm) in breaks_track.breaks {
                result_ty = self.join(env, b_span, result_ty, b_ty);
                Self::project_out_loop_atoms(
                    &mut b_dbm,
                    &local_state_defs,
                    &loop_bound_ids,
                    &[],
                    &iter_val_ids,
                );
                out_dbm = Dbm::join(&out_dbm, &b_dbm);
            }
            let final_is_int = self.normalize(&result_ty).erased_base() == Ty::Int;
            let final_has_len = !final_is_int && self.ty_has_len(&result_ty);
            if final_is_int {
                Self::export_loop_result_proofs(env, expr_id, &mut out_dbm, false);
            } else if final_has_len {
                Self::export_loop_result_proofs(env, expr_id, &mut out_dbm, true);
            } else {
                out_dbm.forget(&LOOP_RES_VAL_ATOM);
                out_dbm.forget(&LOOP_RES_LEN_ATOM);
            }
            env.flow.refinements.dbm = out_dbm.into();
            return result_ty;
        }

        if let Some(exit_expr) = exit {
            let mut exit_env = header_env;
            let mut projected_exhaust = exhaust_dbm;
            Self::project_out_loop_atoms(
                &mut projected_exhaust,
                &local_state_defs,
                &loop_bound_ids,
                &[],
                &iter_val_ids,
            );
            exit_env.flow.refinements.dbm = projected_exhaust.into();
            exit_env.frame.recur_frame = env.frame.recur_frame.clone();
            if for_tail_inside {
                exit_env.flags.checking_fn_tail = true;
                *tail_checked_inside = true;
            }
            let first_break_ty = breaks_track.breaks.first().map(|(ty, _, _)| ty.clone());
            let exit_expected = expected.or(first_break_ty.as_ref());
            let mut result_ty = self.expr(&mut exit_env, exit_expr, exit_expected);
            env.merge_effects_from(&exit_env);
            let mut out_dbm: Dbm = if result_ty == Ty::Never || exit_env.flow.refinements.dbm.unsat
            {
                Dbm::unsat_state()
            } else {
                let mut d = (*exit_env.flow.refinements.dbm).clone();
                if self.is_int_expr_in(env.ctx.file, exit_expr) {
                    self.constrain_loop_result(exit_env.dbm_ctx(), &mut d, exit_expr);
                } else if self.ty_has_len(&result_ty) {
                    self.constrain_len_expr(
                        exit_env.dbm_ctx(),
                        &mut d,
                        &LOOP_RES_LEN_ATOM,
                        exit_expr,
                    );
                }
                Self::project_out_loop_atoms(
                    &mut d,
                    &local_state_defs,
                    &loop_bound_ids,
                    &[],
                    &iter_val_ids,
                );
                d
            };
            for (b_ty, b_span, mut b_dbm) in breaks_track.breaks {
                result_ty = self.join(env, b_span, result_ty, b_ty);
                if !b_dbm.unsat {
                    Self::project_out_loop_atoms(
                        &mut b_dbm,
                        &local_state_defs,
                        &loop_bound_ids,
                        &[],
                        &iter_val_ids,
                    );
                    out_dbm = if out_dbm.unsat {
                        b_dbm
                    } else {
                        Dbm::join(&out_dbm, &b_dbm)
                    };
                }
            }
            let final_is_int = self.normalize(&result_ty).erased_base() == Ty::Int;
            let final_has_len = !final_is_int && self.ty_has_len(&result_ty);
            if final_is_int {
                Self::export_loop_result_proofs(env, expr_id, &mut out_dbm, false);
            } else if final_has_len {
                Self::export_loop_result_proofs(env, expr_id, &mut out_dbm, true);
            } else {
                out_dbm.forget(&LOOP_RES_VAL_ATOM);
                out_dbm.forget(&LOOP_RES_LEN_ATOM);
            }
            env.flow.refinements.dbm = out_dbm.into();
            return result_ty;
        }

        // 0-state `per` without `else`: evaluates to `()`.
        let mut out_dbm = exhaust_dbm;
        Self::project_out_loop_atoms(
            &mut out_dbm,
            &local_state_defs,
            &loop_bound_ids,
            &[],
            &iter_val_ids,
        );
        for (_, _, mut b_dbm) in breaks_track.breaks {
            if !b_dbm.unsat {
                Self::project_out_loop_atoms(
                    &mut b_dbm,
                    &local_state_defs,
                    &loop_bound_ids,
                    &[],
                    &iter_val_ids,
                );
                out_dbm = if out_dbm.unsat {
                    b_dbm
                } else {
                    Dbm::join(&out_dbm, &b_dbm)
                };
            }
        }
        out_dbm.forget(&LOOP_RES_VAL_ATOM);
        out_dbm.forget(&LOOP_RES_LEN_ATOM);
        env.flow.refinements.dbm = out_dbm.into();
        Ty::Unit
    }

    pub(in crate::expr) fn check_loop(
        &mut self,
        env: &mut Env,
        expr_id: ExprId,
        inits: &[syntax::LoopInit],
        spec: &syntax::LoopSpec,
        (allow_diverge, body, exit): (bool, ExprId, Option<ExprId>),
        ctx: &mut super::ExprCheckCtx<'_>,
    ) -> Ty {
        let super::ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
        } = *ctx;
        if allow_diverge && env.ctx.phase == crate::env::Phase::TypeEval {
            self.error(
                Code::E0810,
                span,
                "'loop @diverge' is not allowed inside erased type functions",
            );
        }
        use crate::check::{RecurFrame, RecurRangeSlot, RecurSlot, RecurTerminationTrack};
        use crate::sct::{LoopBreakTrack, LoopFrameKind};
        use crate::solver::{Atom, Dbm, Place};

        let mut loop_env = Box::new(env.clone());
        let mut slots = Vec::with_capacity(inits.len());
        let mut init_constraints: Vec<(DefinitionId, ExprId)> = Vec::new();
        let mut range_init_constraints: Vec<(
            Option<DefinitionId>,
            Option<DefinitionId>,
            Atom,
            Atom,
        )> = Vec::new();
        let mut loop_bound_ids: HashSet<u32> = HashSet::new();

        for init in inits {
            let pat_node = self.ast(env.ctx.file).pattern(init.pattern).clone();
            let val_span = self.ast(env.ctx.file).expr(init.value).span;
            let init_is_range = matches!(
                self.ast(env.ctx.file).expr(init.value).value,
                Expr::Range {
                    start: Some(_),
                    end: Some(_),
                    ..
                }
            );
            let single_cursor_binding = if init_is_range {
                match &pat_node.value {
                    syntax::Pattern::Binding(storage, name) => {
                        Some((storage.clone(), name.clone(), None))
                    }
                    syntax::Pattern::Typed { pattern, ty } => {
                        if let syntax::Pattern::Binding(storage, name) =
                            &self.ast(env.ctx.file).pattern(*pattern).value
                        {
                            Some((storage.clone(), name.clone(), Some(*ty)))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            } else {
                None
            };

            if let Some((storage, name, ann_ty_id)) = single_cursor_binding {
                if storage.mode != Mode::Plain {
                    self.error(
                        Code::E0401,
                        storage.mode_span.unwrap_or(pat_node.span),
                        "access modes are not valid on integer recur range cursor",
                    );
                }
                let Expr::Range {
                    start: Some(s),
                    end: Some(e),
                    inclusive,
                } = self.ast(env.ctx.file).expr(init.value).value
                else {
                    unreachable!();
                };
                self.expect(env, s, &Ty::Int);
                self.expect(env, e, &Ty::Int);
                let cursor_ty = if let Some(ty_id) = ann_ty_id {
                    let ann = self.type_expr(env, ty_id);
                    let norm = self.normalize(&ann);
                    if norm.erased_base() != Ty::Int && norm != Ty::Unknown {
                        self.error(
                            Code::E0301,
                            self.ast(env.ctx.file).ty(ty_id).span,
                            "recur range cursor type annotation must be 'int' or an integer refinement",
                        );
                    }
                    norm
                } else {
                    Ty::Int
                };
                let mut d = loop_env.flow.refinements.dbm.clone();
                let a_0 = self.expr_to_atom(env.dbm_ctx(), &mut d, s);
                let b_0 = self.expr_to_atom(env.dbm_ctx(), &mut d, e);
                let (lo_id, lo_snap) = d.fresh_loop_bound();
                loop_bound_ids.insert(lo_id);
                d.add_le(lo_snap.clone(), a_0.clone(), 0);
                d.add_le(a_0, lo_snap.clone(), 0);
                let (hi_id, hi_snap) = d.fresh_loop_bound();
                loop_bound_ids.insert(hi_id);
                d.add_le(hi_snap.clone(), b_0.clone(), 0);
                d.add_le(b_0, hi_snap.clone(), 0);
                loop_env.flow.refinements.dbm = d;
                self.define_name(&name, cursor_ty.clone());
                let lo_def = self.resolve(name.span);
                range_init_constraints.push((lo_def, None, lo_snap.clone(), hi_snap.clone()));
                if let Some(ld) = lo_def {
                    self.seed_ty_refinements(&mut loop_env, &Place::local(ld), &cursor_ty);
                }
                slots.push(RecurSlot {
                    is_range: Some(RecurRangeSlot {
                        inclusive,
                        single_cursor: true,
                        lo_def,
                        lo_name: Some(name.value.clone()),
                        hi_def: None,
                        hi_name: None,
                        init_lo: lo_snap,
                        init_hi: hi_snap,
                    }),
                    ty: cursor_ty,
                    simple_def: lo_def,
                    simple_name: Some(name.value),
                    acyclic_structural: false,
                });
                continue;
            }

            match &pat_node.value {
                syntax::Pattern::RangeBind { lo, hi, inclusive } => {
                    let val_expr = self.ast(env.ctx.file).expr(init.value).value.clone();
                    let (init_lo, init_hi) = match val_expr {
                        Expr::Range {
                            start: Some(s),
                            end: Some(e),
                            inclusive: init_inc,
                        } => {
                            if init_inc != *inclusive {
                                self.error(
                                    Code::E0301,
                                    pat_node.span,
                                    "recur range pattern inclusiveness ('..' vs '..=') must match initializer",
                                );
                            }
                            self.expect(env, s, &Ty::Int);
                            self.expect(env, e, &Ty::Int);
                            let mut d = loop_env.flow.refinements.dbm.clone();
                            let a_0 = self.expr_to_atom(env.dbm_ctx(), &mut d, s);
                            let b_0 = self.expr_to_atom(env.dbm_ctx(), &mut d, e);
                            let (lo_id, lo_snap) = d.fresh_loop_bound();
                            loop_bound_ids.insert(lo_id);
                            d.add_le(lo_snap.clone(), a_0.clone(), 0);
                            d.add_le(a_0, lo_snap.clone(), 0);
                            let (hi_id, hi_snap) = d.fresh_loop_bound();
                            loop_bound_ids.insert(hi_id);
                            d.add_le(hi_snap.clone(), b_0.clone(), 0);
                            d.add_le(b_0, hi_snap.clone(), 0);
                            loop_env.flow.refinements.dbm = d;
                            (lo_snap, hi_snap)
                        }
                        _ => {
                            self.error(
                                Code::E0301,
                                val_span,
                                "range pattern 'lo..hi' requires a bounded range initializer 'a..b' or 'a..=b'",
                            );
                            let mut d = loop_env.flow.refinements.dbm.clone();
                            let (lo_id, a_0) = d.fresh_loop_bound();
                            let (hi_id, b_0) = d.fresh_loop_bound();
                            loop_bound_ids.insert(lo_id);
                            loop_bound_ids.insert(hi_id);
                            loop_env.flow.refinements.dbm = d;
                            (a_0, b_0)
                        }
                    };
                    self.define_name(lo, Ty::Int);
                    let lo_def = self.resolve(lo.span);
                    self.define_name(hi, Ty::Int);
                    let hi_def = self.resolve(hi.span);
                    range_init_constraints.push((lo_def, hi_def, init_lo.clone(), init_hi.clone()));
                    slots.push(RecurSlot {
                        is_range: Some(RecurRangeSlot {
                            inclusive: *inclusive,
                            single_cursor: false,
                            lo_def,
                            lo_name: Some(lo.value.clone()),
                            hi_def,
                            hi_name: Some(hi.value.clone()),
                            init_lo,
                            init_hi,
                        }),
                        ty: Ty::Int,
                        simple_def: None,
                        simple_name: None,
                        acyclic_structural: false,
                    });
                }
                syntax::Pattern::Typed {
                    pattern: inner,
                    ty: ty_id,
                } => {
                    let ann_ty = self.type_expr(env, *ty_id);
                    let val_ty = self.expr(env, init.value, Some(&ann_ty));
                    self.require(env, val_span, &val_ty, &ann_ty);
                    let norm_ann = self.normalize(&ann_ty);
                    if !env.flags.shadow && matches!(norm_ann, Ty::Refined(..) | Ty::Literal(_)) {
                        self.verify_ty_refinements(
                            env,
                            init.value,
                            &norm_ann,
                            val_span,
                            "recur initial value does not satisfy state refinement",
                        );
                    }
                    if !matches!(norm_ann, Ty::Unknown | Ty::Never) {
                        let shape = self.pattern_shape(env, *inner, &norm_ann);
                        if self.useful(env, &[shape], crate::coverage::Shape::Any, &norm_ann) {
                            self.error(
                                Code::E0345,
                                self.ast(env.ctx.file).pattern(*inner).span,
                                "recur state pattern must be irrefutable",
                            );
                        }
                    }
                    self.pattern(&mut loop_env, *inner, &norm_ann);
                    let (slot_mode, simple_def, simple_name) =
                        if let syntax::Pattern::Binding(storage, name) =
                            &self.ast(env.ctx.file).pattern(*inner).value
                        {
                            (
                                storage.mode,
                                self.resolve(name.span),
                                Some(name.value.clone()),
                            )
                        } else {
                            (Mode::Plain, None, None)
                        };
                    if let Some(d) = simple_def {
                        let live_callable = self.carries_live_callable_ty(env, &norm_ann);
                        if matches!(slot_mode, Mode::Mut | Mode::Ref | Mode::Shared | Mode::Via) {
                            self.locals.live.insert(d);
                            self.locals.live_mode_defs.insert(d);
                            if slot_mode == Mode::Shared {
                                self.locals.shared_live.insert(d);
                            }
                            if self.is_non_writable_ty(env, &norm_ann) {
                                self.error(
                                    Code::E0401,
                                    self.ast(env.ctx.file).pattern(*inner).span,
                                    "access modes require a writable type",
                                );
                            }
                        } else if live_callable {
                            self.locals.live.insert(d);
                            self.locals.live_mode_defs.insert(d);
                        }
                        init_constraints.push((d, init.value));
                        self.seed_ty_refinements(&mut loop_env, &Place::local(d), &norm_ann);
                    }
                    let acyclic =
                        slot_mode == Mode::Plain && self.is_inductively_acyclic(env, &norm_ann);
                    slots.push(RecurSlot {
                        is_range: None,
                        ty: norm_ann,
                        simple_def,
                        simple_name,
                        acyclic_structural: acyclic,
                    });
                }
                _ => {
                    let soft_expected = if inits.len() == 1
                        && let Some(exp) = expected
                        && !matches!(self.normalize(exp), Ty::Unknown | Ty::Never | Ty::Unit)
                        && let syntax::Pattern::Binding(_, name) = &pat_node.value
                        && let Some(slot_def) = self.resolve(name.span)
                        && self.recur_directly_returns_slot(env.ctx.file, exit, body, slot_def)
                    {
                        Some(exp)
                    } else {
                        None
                    };
                    let raw_ty = self.expr(env, init.value, soft_expected);
                    let state_ty = match self.normalize(&raw_ty) {
                        Ty::Literal(v) => Ty::literal_base(&v),
                        other => other,
                    };
                    if !matches!(state_ty, Ty::Unknown | Ty::Never) {
                        let shape = self.pattern_shape(env, init.pattern, &state_ty);
                        if self.useful(env, &[shape], crate::coverage::Shape::Any, &state_ty) {
                            self.error(
                                Code::E0345,
                                pat_node.span,
                                "recur state pattern must be irrefutable",
                            );
                        }
                    }
                    self.pattern(&mut loop_env, init.pattern, &state_ty);
                    let (slot_mode, simple_def, simple_name) =
                        if let syntax::Pattern::Binding(storage, name) = &pat_node.value {
                            (
                                storage.mode,
                                self.resolve(name.span),
                                Some(name.value.clone()),
                            )
                        } else {
                            (Mode::Plain, None, None)
                        };
                    if let Some(d) = simple_def {
                        let live_callable = self.carries_live_callable_ty(env, &state_ty);
                        if matches!(slot_mode, Mode::Mut | Mode::Ref | Mode::Shared | Mode::Via) {
                            self.locals.live.insert(d);
                            self.locals.live_mode_defs.insert(d);
                            if slot_mode == Mode::Shared {
                                self.locals.shared_live.insert(d);
                            }
                            if self.is_non_writable_ty(env, &state_ty) {
                                self.error(
                                    Code::E0401,
                                    pat_node.span,
                                    "access modes require a writable type",
                                );
                            }
                        } else if live_callable {
                            self.locals.live.insert(d);
                            self.locals.live_mode_defs.insert(d);
                        }
                        init_constraints.push((d, init.value));
                        self.seed_ty_refinements(&mut loop_env, &Place::local(d), &state_ty);
                    }
                    let acyclic =
                        slot_mode == Mode::Plain && self.is_inductively_acyclic(env, &state_ty);
                    slots.push(RecurSlot {
                        is_range: None,
                        ty: state_ty,
                        simple_def,
                        simple_name,
                        acyclic_structural: acyclic,
                    });
                }
            }
        }

        // Check `where` helpers and invariants in `loop_env`.
        for &helper in &spec.helpers {
            self.statement(&mut loop_env, helper, false);
        }
        for inv in &spec.invariants {
            self.check_where_proof_item(&mut loop_env, inv);
        }

        // Pack/Unpack: any unpacked mutable-invariant objects must be repacked before entering a recur loop.
        self.repack_all_unpacked(
            env,
            span,
            "mutable invariant must be restored before entering recur loop",
        );

        let rank_measures = self.where_proofs_rank_measures(&spec.invariants);
        let mut entry_rank_invalid = false;

        // Verify entry invariants before widening to loop-invariant DBM.
        if !spec.invariants.is_empty() {
            let mut entry_env = Box::new((*loop_env).clone());
            let mut d = entry_env.flow.refinements.dbm.clone();
            for &(def_id, init_expr) in &init_constraints {
                let p_atom = Atom::Val(Place::local(def_id));
                self.constrain_expr(env.dbm_ctx(), &mut d, &p_atom, init_expr);
            }
            for (lo_def, hi_def, init_lo, init_hi) in &range_init_constraints {
                if let Some(ld) = lo_def {
                    let a = Atom::Val(Place::local(*ld));
                    d.add_le(a.clone(), init_lo.clone(), 0);
                    d.add_le(init_lo.clone(), a, 0);
                }
                if let Some(hd) = hi_def {
                    let a = Atom::Val(Place::local(*hd));
                    d.add_le(a.clone(), init_hi.clone(), 0);
                    d.add_le(init_hi.clone(), a, 0);
                }
            }
            entry_env.flow.refinements.dbm = d;
            self.verify_loop_invariants(
                &mut entry_env,
                &spec.invariants,
                span,
                "recur loop invariant not satisfied on entry",
            );
            if !rank_measures.is_empty()
                && !entry_env.flags.shadow
                && !entry_env.flow.refinements.dbm.unsat
            {
                let mut rank_dbm = entry_env.flow.refinements.dbm.clone();
                for (measures, rspan) in &rank_measures {
                    for &m_expr in measures {
                        let atom = self.expr_to_atom(entry_env.dbm_ctx(), &mut rank_dbm, m_expr);
                        if !rank_dbm.entails_le(&Atom::Zero, &atom, 0) {
                            entry_rank_invalid = true;
                            let m_span = self.ast(env.ctx.file).expr(m_expr).span;
                            let mut diag = lang_source::diag::Diagnostic::error(
                                Code::E0710,
                                m_span,
                                "recur termination measure must be non-negative on entry",
                            );
                            if !self.hir.is_stdlib_file(rspan.file) && *rspan != m_span {
                                diag = diag.with_label(
                                    *rspan,
                                    "required by this 'where recur(...)' clause",
                                );
                            }
                            let goal =
                                crate::solver::ProofPred::diff_le(Some(Atom::Zero), Some(atom), 0);
                            self.attach_proof_failure_notes(
                                Some(&env.frame),
                                &mut diag,
                                &rank_dbm,
                                &goal,
                            );
                            diag = diag.with_help(
                                "prove measure >= 0 on loop entry (e.g. via a loop invariant `where (m >= 0)`)",
                            );
                            self.diagnostics.push(diag);
                        }
                    }
                }
            }
        }

        // Collect every definition bound by any `LoopInit` pattern (including destructured
        // tuples/records) so exit projection, invariant substitution, and SCT varying roots
        // never miss a loop-local state binding.
        let mut all_state_defs = Vec::new();
        for init in inits {
            self.collect_loop_pat_defs(env.ctx.file, init.pattern, &mut all_state_defs);
        }

        // Drop DBM facts on outer `var`/`mut`/`^mut` mutated inside `body`,
        // then seed `K-RECUR-RANGE` monotonic containment invariants + explicit loop invariants.
        let (mut loop_dbm, varying_outer, inv_lens, inv_vals) =
            self.loop_fallback_dbm_detailed(env, &loop_env.flow.refinements.dbm, body);
        loop_env
            .frame
            .merge_loop_invalidations(&inv_lens, &inv_vals);
        for &vid in &env.fn_ctx.via_param_defs {
            if varying_outer.contains(&vid) {
                loop_env.flow.refinements.protected_via_lens.insert(vid);
            }
        }
        let varying_outer_spans: HashSet<Span> = varying_outer
            .iter()
            .map(|&id| self.hir.definition(id).name.span)
            .collect();
        self.proofs
            .recur_varying_outer
            .insert(span, varying_outer_spans);

        for (slot_idx, slot) in slots.iter().enumerate() {
            if let Some(rs) = &slot.is_range {
                if let Some(ld) = rs.lo_def {
                    loop_dbm.add_le(rs.init_lo.clone(), Atom::Val(Place::local(ld)), 0);
                }
                if let Some(hd) = rs.hi_def {
                    loop_dbm.add_le(Atom::Val(Place::local(hd)), rs.init_hi.clone(), 0);
                }
            } else if slot.ty == Ty::Int
                && let Some(def_id) = slot.simple_def
                && let Some(&(_, init_expr)) = init_constraints.iter().find(|&&(d, _)| d == def_id)
                && {
                    let mut entry_d = env.flow.refinements.dbm.clone();
                    let a = Atom::Val(Place::local(def_id));
                    self.constrain_expr(env.dbm_ctx(), &mut entry_d, &a, init_expr);
                    entry_d.is_nonneg(&a)
                }
                && self.recur_slot_only_nonneg_steps(
                    env.ctx.file,
                    body,
                    slot_idx,
                    slot.simple_name.as_deref(),
                    def_id,
                )
            {
                loop_dbm.add_le(Atom::Zero, Atom::Val(Place::local(def_id)), 0);
            }
        }
        let range_cursors: Vec<RecurRangeSlot> =
            slots.iter().filter_map(|s| s.is_range.clone()).collect();

        // Post-fixpoint-verified bounded 2-3 step loop widening (falls back safely on non-inductive or budget hit).
        let thresholds = self.collect_loop_thresholds(env.ctx.file, body);
        let widened_opt = self.infer_widened_loop_dbm(
            env,
            &crate::narrowing::WidenLoopInput {
                entry_base_dbm: &loop_env.flow.refinements.dbm,
                init_constraints: &init_constraints,
                range_init_constraints: &range_init_constraints,
                iter_inits: &[],
                auto_step_unit: false,
                thresholds: &thresholds,
                slots: &slots,
                single_cursors: &range_cursors,
                all_state_defs: &all_state_defs,
                body,
            },
        );
        if let Some(ref widened) = widened_opt {
            loop_dbm.meet_verified_from(widened);
        }

        let mut iter_len_ids: Vec<u32> = Vec::new();
        let mut iter_val_ids: Vec<u32> = Vec::new();
        let mut tracked_containers: Vec<(DefinitionId, Atom)> = Vec::new();
        {
            let popped = self.collect_popped_container_roots(env.ctx.file, body);
            for c_def in popped {
                if !all_state_defs.contains(&c_def)
                    && self.locals.exclusive_mut_locals.contains(&c_def)
                    && !self.locals.shared_live.contains(&c_def)
                    && !self.locals.captured_locals.contains(&c_def)
                    && self
                        .bindings
                        .get(&c_def)
                        .cloned()
                        .is_some_and(|t| self.is_finite_collection_ty(&t))
                {
                    let (id, iter_atom) = loop_dbm.fresh_iter_len();
                    iter_len_ids.push(id);
                    loop_dbm.add_eq(Atom::Len(Place::local(c_def)), iter_atom.clone(), 0);
                    tracked_containers.push((c_def, iter_atom));
                }
            }
        }
        // Track confined outer `var` locals and exclusive `mut` integer field places for SCT termination.
        let mut tracked_int_places: Vec<(Place, Atom)> = Vec::new();
        {
            let mutated_ints = self.collect_mutated_int_places(env.ctx.file, body);
            for p in mutated_ints {
                if all_state_defs.contains(&p.root)
                    || self.locals.shared_live.contains(&p.root)
                    || self.locals.shared_escaped_locals.contains(&p.root)
                    || self.locals.captured_locals.contains(&p.root)
                {
                    continue;
                }
                let root_exclusive = if p.path.is_empty() {
                    self.locals.confined_locals.contains(&p.root)
                } else {
                    self.locals.exclusive_mut_locals.contains(&p.root)
                };
                if !root_exclusive {
                    continue;
                }
                let Some(leaf_ty) = self.place_spine_exclusive_leaf(&p) else {
                    continue;
                };
                if self.normalize(&leaf_ty).erased_base() != Ty::Int {
                    continue;
                }
                let (id, iter_atom) = loop_dbm.fresh_iter_val();
                iter_val_ids.push(id);
                loop_dbm.add_eq(Atom::Val(p.clone()), iter_atom.clone(), 0);
                tracked_int_places.push((p, iter_atom));
            }
        }
        // Build capped (<= 12) ordered `(lo_idx, hi_idx)` integer slot pairs for SCT `hi - lo` columns.
        let mut diff_pairs: Vec<(usize, usize)> = Vec::new();
        let int_slot_indices: Vec<usize> = slots
            .iter()
            .enumerate()
            .filter_map(|(i, s)| {
                (s.is_range.is_none() && s.simple_def.is_some() && s.ty.erased_base() == Ty::Int)
                    .then_some(i)
            })
            .collect();
        if int_slot_indices.len() >= 2 {
            // Prioritize pairs that already have a known entry difference bound (`lo <= hi`).
            for &li in &int_slot_indices {
                for &hi in &int_slot_indices {
                    if li == hi || diff_pairs.len() >= 12 {
                        continue;
                    }
                    if let (Some(ld), Some(hd)) = (
                        slots.get(li).and_then(|s| s.simple_def),
                        slots.get(hi).and_then(|s| s.simple_def),
                    ) && loop_dbm
                        .diff_ub(&Atom::Val(Place::local(ld)), &Atom::Val(Place::local(hd)))
                        .is_some()
                    {
                        diff_pairs.push((li, hi));
                    }
                }
            }
            for &li in &int_slot_indices {
                for &hi in &int_slot_indices {
                    if li == hi || diff_pairs.len() >= 12 || diff_pairs.contains(&(li, hi)) {
                        continue;
                    }
                    diff_pairs.push((li, hi));
                }
            }
        }
        loop_env.flow.refinements.dbm = loop_dbm.into();
        for &d in &all_state_defs {
            if let Some(bound_ty) = self.bindings.get(&d).cloned() {
                self.seed_type_invariants(&mut loop_env, &Place::local(d), &bound_ty);
            }
        }
        for slot in &slots {
            if let Some(d) = slot.simple_def {
                self.seed_ty_refinements(&mut loop_env, &Place::local(d), &slot.ty);
            }
        }
        let inv_env = Box::new((*loop_env).clone());
        let pre_inv_header_dbm = if !env.flags.shadow && !spec.invariants.is_empty() {
            Some(loop_env.flow.refinements.dbm.clone())
        } else {
            None
        };
        if let Some(ref pre_dbm) = pre_inv_header_dbm {
            self.detect_redundant_loop_invariants(&inv_env, pre_dbm, None, &spec.invariants);
        }
        self.seed_loop_invariants(
            &inv_env,
            &mut loop_env.flow.refinements.dbm,
            &spec.invariants,
        );

        let has_auto_exit = !range_cursors.is_empty();
        if let Some(exit_expr) = exit
            && !has_auto_exit
        {
            self.diagnostics.push(
                lang_source::diag::Diagnostic::error(
                    Code::E0120,
                    self.ast(env.ctx.file).expr(exit_expr).span,
                    "'loop ... else' exit block requires a bounded range cursor",
                )
                .with_help(
                    "add a bounded range cursor like `loop 0..n as i { ... } else { ... }`, or exit via `leave val`",
                ),
            );
        }

        // Snapshot loop-header environment (before range guards) for the exit path.
        let header_env = Box::new((*loop_env).clone());
        for rs in &range_cursors {
            if let Some(ld) = rs.lo_def {
                let hi_atom = if rs.single_cursor {
                    Some(rs.init_hi.clone())
                } else {
                    rs.hi_def.map(|hd| Atom::Val(Place::local(hd)))
                };
                if let Some(hi_a) = hi_atom {
                    loop_env.flow.refinements.dbm.add_le(
                        Atom::Val(Place::local(ld)),
                        hi_a,
                        if rs.inclusive { 0 } else { -1 },
                    );
                }
            }
        }

        let entry_defer_depth = loop_env.frame.active_defers.len();
        let has_rank = !rank_measures.is_empty();
        let loop_tail_inside = check_tail && !(has_auto_exit && exit.is_none());
        let break_expected = if has_auto_exit && exit.is_none() {
            Some(Ty::Unit)
        } else {
            expected.cloned()
        };
        loop_env.frame.recur_frame = Some(Box::new(RecurFrame {
            kind: LoopFrameKind::Loop { break_expected },
            slots,
            invariants: spec.invariants.clone(),
            rank_measures,
            loop_span: span,
            varying_outer,
            all_state_defs: all_state_defs.clone(),
            tracked_containers,
            tracked_int_places,
            diff_pairs,
            entry_defer_depth,
            is_fn_tail: loop_tail_inside,
        }));
        self.proof_scratch.recur_sct.insert(
            span,
            RecurTerminationTrack {
                has_rank,
                invalid_jump: entry_rank_invalid,
                ..RecurTerminationTrack::default()
            },
        );
        self.proof_scratch
            .loop_breaks
            .insert(span, LoopBreakTrack::default());

        let body_expected = if has_auto_exit && exit.is_none() {
            Some(&Ty::Never)
        } else {
            expected
        };
        if loop_tail_inside {
            loop_env.flags.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let body_ty = self.expr(&mut loop_env, body, body_expected);
        env.merge_effects_from(&loop_env);

        if let Some(track) = self.proof_scratch.recur_sct.remove(&span) {
            if track.jump_count == 0 {
                self.proofs.zero_jump_loops.insert(span);
            }
            if track.has_rank
                && track.jump_count > 0
                && !env.flags.shadow
                && track.is_sct_terminating()
            {
                for wp in &spec.invariants {
                    if matches!(wp.kind, syntax::WhereProofKind::Recur(_)) {
                        self.proofs.redundant_recur_measures.insert(wp.span);
                    }
                }
            }
            if track.is_terminating() {
                self.proofs.proved_terminating_loops.insert(span);
            } else if !allow_diverge && !env.flags.shadow && !(track.has_rank && !track.rank_all_ok)
            {
                let mut diag = lang_source::diag::Diagnostic::error(
                    Code::E0709,
                    span,
                    "loop is not proved to terminate; use a bounded cursor, add 'where recur(...)', or mark explicitly as 'loop @diverge'",
                );
                if let Some(crate::sct::NonAdvancingHint::StalledCursor {
                    arg_span,
                    cursor_name,
                }) = track
                    .hints
                    .iter()
                    .find(|h| matches!(h, crate::sct::NonAdvancingHint::StalledCursor { .. }))
                {
                    diag = diag.with_label(
                        *arg_span,
                        format!(
                            "cursor '{cursor_name}' does not strictly advance toward its upper bound; did you mean '{cursor_name} + 1'?"
                        ),
                    );
                } else if let Some(crate::sct::NonAdvancingHint::IdentityJump { jump_span }) = track
                    .hints
                    .iter()
                    .find(|h| matches!(h, crate::sct::NonAdvancingHint::IdentityJump { .. }))
                {
                    diag = diag.with_label(
                        *jump_span,
                        "recur(...) jump passes all loop state unchanged",
                    );
                }
                self.diagnostics.push(diag);
            }
        }

        let breaks_track = self
            .proof_scratch
            .loop_breaks
            .remove(&span)
            .unwrap_or_default();
        let local_state_defs: HashSet<DefinitionId> = all_state_defs.into_iter().collect();

        if has_auto_exit {
            let mut exit_env = header_env;
            exit_env.frame.recur_frame = env.frame.recur_frame.clone();
            if let [only_cursor] = range_cursors.as_slice()
                && let Some(ld) = only_cursor.lo_def
            {
                let hi_atom = if only_cursor.single_cursor {
                    Some(only_cursor.init_hi.clone())
                } else {
                    only_cursor.hi_def.map(|hd| Atom::Val(Place::local(hd)))
                };
                if let Some(hi_a) = hi_atom {
                    // Negated guard on loop exit: `hi <= lo` (for `..`) or `hi < lo` (for `..=`).
                    exit_env.flow.refinements.dbm.add_le(
                        hi_a,
                        Atom::Val(Place::local(ld)),
                        if only_cursor.inclusive { -1 } else { 0 },
                    );
                }
            }
            if let Some(exit_expr) = exit {
                if check_tail {
                    exit_env.flags.checking_fn_tail = true;
                }
                let first_break_ty = breaks_track.breaks.first().map(|(ty, _, _)| ty.clone());
                let exit_expected = expected
                    .or_else(|| {
                        (body_ty != Ty::Never && body_ty != Ty::Unknown).then_some(&body_ty)
                    })
                    .or(first_break_ty.as_ref());
                let exit_ty = self.expr(&mut exit_env, exit_expr, exit_expected);
                env.merge_effects_from(&exit_env);
                if body_ty != Ty::Never && !loop_env.flow.refinements.dbm.unsat {
                    if self.is_int_expr_in(env.ctx.file, body) {
                        let (dctx, dbm) = loop_env.split_dbm();
                        self.constrain_loop_result(dctx, dbm, body);
                    } else if self.ty_has_len(&body_ty) {
                        let (dctx, dbm) = loop_env.split_dbm();
                        self.constrain_len_expr(dctx, dbm, &LOOP_RES_LEN_ATOM, body);
                    }
                }
                if exit_ty != Ty::Never && !exit_env.flow.refinements.dbm.unsat {
                    if self.is_int_expr_in(env.ctx.file, exit_expr) {
                        let (dctx, dbm) = exit_env.split_dbm();
                        self.constrain_loop_result(dctx, dbm, exit_expr);
                    } else if self.ty_has_len(&exit_ty) {
                        let (dctx, dbm) = exit_env.split_dbm();
                        self.constrain_len_expr(dctx, dbm, &LOOP_RES_LEN_ATOM, exit_expr);
                    }
                }
                let mut merged = self.merge_refinements(&loop_env, &exit_env, &body_ty, &exit_ty);
                Self::project_out_loop_atoms(
                    &mut merged.dbm,
                    &local_state_defs,
                    &loop_bound_ids,
                    &iter_len_ids,
                    &iter_val_ids,
                );
                let mut result_ty = self.join(env, span, body_ty, exit_ty);
                for (b_ty, b_span, mut b_dbm) in breaks_track.breaks {
                    result_ty = self.join(env, b_span, result_ty, b_ty);
                    if !b_dbm.unsat {
                        Self::project_out_loop_atoms(
                            &mut b_dbm,
                            &local_state_defs,
                            &loop_bound_ids,
                            &iter_len_ids,
                            &iter_val_ids,
                        );
                        merged.dbm = if merged.dbm.unsat {
                            b_dbm.into()
                        } else {
                            Dbm::join(&merged.dbm, &b_dbm).into()
                        };
                    }
                }
                let final_is_int = self.normalize(&result_ty).erased_base() == Ty::Int;
                let final_has_len = !final_is_int && self.ty_has_len(&result_ty);
                if final_is_int {
                    Self::export_loop_result_proofs(env, expr_id, &mut merged.dbm, false);
                } else if final_has_len {
                    Self::export_loop_result_proofs(env, expr_id, &mut merged.dbm, true);
                } else {
                    merged.dbm.forget(&LOOP_RES_VAL_ATOM);
                    merged.dbm.forget(&LOOP_RES_LEN_ATOM);
                }
                env.flow.refinements.dbm = merged.dbm;
                result_ty
            } else {
                if body_ty != Ty::Never && body_ty != Ty::Unknown {
                    self.error(
                        Code::E0707,
                        self.ast(env.ctx.file).expr(body).span,
                        "bounded loop without 'else' must end every body path with 'recur(...)', 'leave', 'return', '^', or 'panic'. For an early value exit add 'else { ... }'",
                    );
                }
                let mut exit_dbm = exit_env.flow.refinements.dbm;
                Self::project_out_loop_atoms(
                    &mut exit_dbm,
                    &local_state_defs,
                    &loop_bound_ids,
                    &iter_len_ids,
                    &iter_val_ids,
                );
                for (_, _, mut b_dbm) in breaks_track.breaks {
                    if !b_dbm.unsat {
                        Self::project_out_loop_atoms(
                            &mut b_dbm,
                            &local_state_defs,
                            &loop_bound_ids,
                            &iter_len_ids,
                            &iter_val_ids,
                        );
                        exit_dbm = Dbm::join(&exit_dbm, &b_dbm).into();
                    }
                }
                env.flow.refinements.dbm = exit_dbm;
                Ty::Unit
            }
        } else {
            if let Some(exit_expr) = exit {
                let mut exit_env = header_env;
                exit_env.frame.recur_frame = env.frame.recur_frame.clone();
                let _ = self.expr(&mut exit_env, exit_expr, expected);
                env.merge_effects_from(&exit_env);
            }
            if body_ty == Ty::Never && breaks_track.breaks.is_empty() {
                env.flow.refinements.dbm.unsat = true;
                return Ty::Never;
            }
            let mut result_ty = body_ty.clone();
            let mut exit_dbm: Dbm = if body_ty == Ty::Never || loop_env.flow.refinements.dbm.unsat {
                Dbm::unsat_state()
            } else {
                let mut d = (*loop_env.flow.refinements.dbm).clone();
                if self.is_int_expr_in(env.ctx.file, body) {
                    self.constrain_loop_result(loop_env.dbm_ctx(), &mut d, body);
                } else if self.ty_has_len(&body_ty) {
                    self.constrain_len_expr(loop_env.dbm_ctx(), &mut d, &LOOP_RES_LEN_ATOM, body);
                }
                Self::project_out_loop_atoms(
                    &mut d,
                    &local_state_defs,
                    &loop_bound_ids,
                    &iter_len_ids,
                    &iter_val_ids,
                );
                d
            };
            for (b_ty, b_span, mut b_dbm) in breaks_track.breaks {
                result_ty = self.join(env, b_span, result_ty, b_ty);
                if !b_dbm.unsat {
                    Self::project_out_loop_atoms(
                        &mut b_dbm,
                        &local_state_defs,
                        &loop_bound_ids,
                        &iter_len_ids,
                        &iter_val_ids,
                    );
                    exit_dbm = if exit_dbm.unsat {
                        b_dbm
                    } else {
                        Dbm::join(&exit_dbm, &b_dbm)
                    };
                }
            }
            let final_is_int = self.normalize(&result_ty).erased_base() == Ty::Int;
            let final_has_len = !final_is_int && self.ty_has_len(&result_ty);
            if final_is_int {
                Self::export_loop_result_proofs(env, expr_id, &mut exit_dbm, false);
            } else if final_has_len {
                Self::export_loop_result_proofs(env, expr_id, &mut exit_dbm, true);
            } else {
                exit_dbm.forget(&LOOP_RES_VAL_ATOM);
                exit_dbm.forget(&LOOP_RES_LEN_ATOM);
            }
            env.flow.refinements.dbm = exit_dbm.into();
            result_ty
        }
    }

    fn recur_directly_returns_slot(
        &self,
        file: lang_source::span::FileId,
        exit: Option<ExprId>,
        body: ExprId,
        slot_def: DefinitionId,
    ) -> bool {
        let is_slot_path = |e: ExprId| -> bool {
            let mut cur = e;
            let ast = self.ast(file);
            loop {
                match &ast.expr(cur).value {
                    Expr::Path(p) => return self.resolve(p.span) == Some(slot_def),
                    Expr::Block {
                        statements,
                        helpers,
                    } if helpers.is_empty() => {
                        if let Some(&last) = statements.last()
                            && let syntax::StmtKind::Expr(tail) = ast.stmt(last).value.kind
                        {
                            cur = tail;
                            continue;
                        }
                        return false;
                    }
                    _ => return false,
                }
            }
        };
        if let Some(ex) = exit {
            return is_slot_path(ex);
        }
        // Without `else`, check if the sole non-jump exit branch of `body` directly returns `slot`.
        let ast = self.ast(file);
        let mut cur = body;
        while let Expr::Block {
            statements,
            helpers,
        } = &ast.expr(cur).value
        {
            if !helpers.is_empty() {
                return false;
            }
            if let Some(&last) = statements.last()
                && let syntax::StmtKind::Expr(tail) = ast.stmt(last).value.kind
            {
                cur = tail;
            } else {
                return false;
            }
        }
        match &ast.expr(cur).value {
            Expr::If {
                yes, no: Some(no), ..
            } => {
                let yes_jumps = matches!(ast.expr(*yes).value, Expr::RecurJump { .. })
                    || matches!(&ast.expr(*yes).value, Expr::Block { statements, .. }
                        if statements.last().is_some_and(|&s| matches!(ast.stmt(s).value.kind,
                            syntax::StmtKind::Expr(t) if matches!(ast.expr(t).value, Expr::RecurJump { .. }))));
                let no_jumps = matches!(ast.expr(*no).value, Expr::RecurJump { .. })
                    || matches!(&ast.expr(*no).value, Expr::Block { statements, .. }
                        if statements.last().is_some_and(|&s| matches!(ast.stmt(s).value.kind,
                            syntax::StmtKind::Expr(t) if matches!(ast.expr(t).value, Expr::RecurJump { .. }))));
                (yes_jumps && is_slot_path(*no)) || (no_jumps && is_slot_path(*yes))
            }
            _ => is_slot_path(cur),
        }
    }

    fn resolve_in_source(&mut self, env: &mut Env, source: ExprId) -> (Ty, InSourceFacts) {
        let source_span = self.ast(env.ctx.file).expr(source).span;
        if let Expr::Range {
            start,
            end,
            inclusive,
        } = self.ast(env.ctx.file).expr(source).value
        {
            if let (Some(s), Some(e)) = (start, end) {
                self.expect(env, s, &Ty::Int);
                self.expect(env, e, &Ty::Int);
                self.types.insert(source_span, Ty::Int);
                return (
                    Ty::Int,
                    InSourceFacts::Range {
                        start: s,
                        end: e,
                        inclusive,
                        snapped: None,
                    },
                );
            }
            self.error(
                Code::E0301,
                source_span,
                "iteration range requires both start and end bounds (e.g. '0..n' or '0..=n')",
            );
            return (Ty::Unknown, InSourceFacts::None);
        }
        let source_ty = self.expr(env, source, None);
        let mut base = self.normalize(&source_ty);
        while let Ty::Refined(inner, _) = base {
            base = self.normalize(&inner);
        }
        let source_place = self.resolve_place_in(env.ctx.file, source);
        if let Some(elem) = base.as_set(self.hir).cloned() {
            return (
                elem,
                InSourceFacts::Set {
                    place: source_place,
                },
            );
        }
        match base {
            Ty::Array(member) => (
                member.ty.clone(),
                InSourceFacts::Array {
                    place: source_place,
                },
            ),
            Ty::Bytes => (Ty::Int, InSourceFacts::Bytes),
            Ty::Map(k, v) => (
                Ty::Tuple(vec![crate::Member::plain((*k).clone()), (*v).clone()]),
                InSourceFacts::Map {
                    place: source_place,
                },
            ),
            Ty::Unknown | Ty::Never => (Ty::Unknown, InSourceFacts::None),
            _ => {
                self.error(
                    Code::E0301,
                    source_span,
                    "cannot iterate over this type with 'in(...) as ...'; expected a bounded range, array, bytes, map, or Set",
                );
                (Ty::Unknown, InSourceFacts::None)
            }
        }
    }

    fn check_in_pattern_modes(&mut self, env: &Env, pattern: syntax::PatternId, inherited: Mode) {
        let ast = self.ast(env.ctx.file);
        let node = ast.pattern(pattern);
        match &node.value {
            syntax::Pattern::Binding(storage, name) => {
                let effective = if storage.mode == Mode::Plain {
                    inherited
                } else {
                    storage.mode
                };
                if matches!(effective, Mode::Ref | Mode::Via)
                    && let Some(def) = self.resolve(name.span)
                    && let Some(bty) = self.bindings.get(&def).cloned()
                {
                    let explicit = storage.mode == effective;
                    if self.is_non_writable_ty(env, &bty) {
                        if explicit {
                            if effective == Mode::Via {
                                self.error(
                                    Code::E0550,
                                    storage.mode_span.unwrap_or(name.span),
                                    "via is invalid on a non-writable binding",
                                );
                            } else {
                                self.error(
                                    Code::E0401,
                                    storage.mode_span.unwrap_or(name.span),
                                    "access modes require a writable type",
                                );
                            }
                        }
                    } else {
                        self.locals.live.insert(def);
                        self.locals.live_mode_defs.insert(def);
                    }
                }
            }
            syntax::Pattern::Tuple(items)
            | syntax::Pattern::Wrap(_, items)
            | syntax::Pattern::Or(items) => {
                let items = items.clone();
                for item in items {
                    self.check_in_pattern_modes(env, item, inherited);
                }
            }
            syntax::Pattern::Slice { elements, .. } => {
                let elements = elements.clone();
                for item in elements {
                    self.check_in_pattern_modes(env, item, inherited);
                }
            }
            syntax::Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.check_in_pattern_modes(env, *p, inherited);
            }
            syntax::Pattern::Constructor(_, Some(items)) => {
                let items = items.clone();
                for item in items {
                    self.check_in_pattern_modes(env, item, inherited);
                }
            }
            syntax::Pattern::Record { fields, .. } => {
                let fields = fields.clone();
                for field in fields {
                    let next_mode = if field.storage.mode == Mode::Plain {
                        inherited
                    } else {
                        field.storage.mode
                    };
                    if let Some(sub) = field.pattern {
                        self.check_in_pattern_modes(env, sub, next_mode);
                    } else if matches!(next_mode, Mode::Ref | Mode::Via)
                        && let Some(def) = self.resolve(field.name.span)
                        && let Some(bty) = self.bindings.get(&def).cloned()
                    {
                        let explicit = field.storage.mode == next_mode;
                        if self.is_non_writable_ty(env, &bty) {
                            if explicit {
                                if next_mode == Mode::Via {
                                    self.error(
                                        Code::E0550,
                                        field.storage.mode_span.unwrap_or(field.name.span),
                                        "via is invalid on a non-writable binding",
                                    );
                                } else {
                                    self.error(
                                        Code::E0401,
                                        field.storage.mode_span.unwrap_or(field.name.span),
                                        "access modes require a writable type",
                                    );
                                }
                            }
                        } else {
                            self.locals.live.insert(def);
                            self.locals.live_mode_defs.insert(def);
                        }
                    }
                }
            }
            syntax::Pattern::Subset { binding, .. }
            | syntax::Pattern::Typed {
                pattern: binding, ..
            } => {
                self.check_in_pattern_modes(env, *binding, inherited);
            }
            _ => {}
        }
    }

    fn bind_in_pattern(
        &mut self,
        env: &mut Env,
        (mode, mode_span): (Mode, Option<Span>),
        pattern: syntax::PatternId,
        elem_ty: &Ty,
        facts: &InSourceFacts,
    ) -> Vec<DefinitionId> {
        use crate::solver::{Atom, Place};
        let pat_span = self.ast(env.ctx.file).pattern(pattern).span;
        let (inner_pat, ann_ty_id) = match &self.ast(env.ctx.file).pattern(pattern).value {
            syntax::Pattern::Typed { pattern: inner, ty } => (*inner, Some(*ty)),
            _ => (pattern, None),
        };
        let norm_elem = self.normalize(elem_ty);
        let ann_ty = ann_ty_id.map(|ty_id| {
            let resolved = self.type_expr(env, ty_id);
            let norm = self.normalize(&resolved);
            let norm = match norm {
                Ty::Refined(base, preds) if matches!(*base, Ty::Unknown) => {
                    Ty::Refined(Box::new(norm_elem.erased_base()), preds)
                }
                other => other,
            };
            self.require(env, pat_span, &norm_elem, &norm);
            (ty_id, norm)
        });
        let effective_ty = match &ann_ty {
            Some((_, norm_ann)) if matches!(norm_elem, Ty::Unknown | Ty::Infer(_)) => {
                norm_ann.clone()
            }
            _ => norm_elem.clone(),
        };
        if mode == Mode::Ref && self.is_non_writable_ty(env, &effective_ty) {
            self.error(
                Code::E0401,
                mode_span.unwrap_or(pat_span),
                "access modes require a writable type",
            );
        } else if mode == Mode::Via && self.is_non_writable_ty(env, &effective_ty) {
            self.error(
                Code::E0550,
                mode_span.unwrap_or(pat_span),
                "via is invalid on a non-writable binding",
            );
        }
        if !matches!(effective_ty, Ty::Unknown | Ty::Never) {
            let shape = self.pattern_shape(env, inner_pat, &effective_ty);
            if self.useful(env, &[shape], crate::coverage::Shape::Any, &effective_ty) {
                self.error(
                    Code::E0345,
                    self.ast(env.ctx.file).pattern(inner_pat).span,
                    "'in(...) as ...' iteration pattern must be irrefutable",
                );
            }
        }
        self.types.insert(pat_span, effective_ty.clone());
        self.pattern(env, inner_pat, &effective_ty);
        let mut bound_defs = Vec::new();
        self.collect_pattern_defs(env, inner_pat, &mut bound_defs);
        self.check_in_pattern_modes(env, inner_pat, mode);
        for &d in &bound_defs {
            if let Some(bty) = self.bindings.get(&d).cloned() {
                self.seed_type_invariants(env, &Place::local(d), &bty);
            }
        }
        let simple_def = match &self.ast(env.ctx.file).pattern(inner_pat).value {
            syntax::Pattern::Binding(_, name) => self.resolve(name.span),
            _ => None,
        };
        let mut d = env.flow.refinements.dbm.clone();
        match facts {
            InSourceFacts::Range {
                start,
                end,
                inclusive,
                snapped,
            } => {
                if let Some(def) = simple_def {
                    let (lo, hi) = if let Some((lo_snap, hi_snap)) = snapped {
                        (lo_snap.clone(), hi_snap.clone())
                    } else {
                        (
                            self.expr_to_atom(env.dbm_ctx(), &mut d, *start),
                            self.expr_to_atom(env.dbm_ctx(), &mut d, *end),
                        )
                    };
                    let var = Atom::Val(Place::local(def));
                    d.add_le(lo, var.clone(), 0);
                    d.add_le(var, hi, if *inclusive { 0 } else { -1 });
                }
            }
            InSourceFacts::Bytes => {
                if let Some(def) = simple_def {
                    let var = Atom::Val(Place::local(def));
                    d.add_le(Atom::Zero, var.clone(), 0);
                    d.add_le(var, Atom::Zero, 255);
                }
            }
            InSourceFacts::Array {
                place: Some(src_place),
            } => {
                if let Some(def) = simple_def {
                    let idx = d.fresh_temp();
                    d.add_le(Atom::Zero, idx.clone(), 0);
                    d.add_le(idx.clone(), Atom::Len(src_place.clone()), -1);
                    d.instantiate_foralls_at(src_place, &idx, &Atom::Val(Place::local(def)));
                    d.project_out(|a| *a == idx);
                }
            }
            InSourceFacts::Set {
                place: Some(src_place),
            } => {
                if let Some(def) = simple_def {
                    d.add_contains(Atom::Val(src_place.clone()), Atom::Val(Place::local(def)));
                }
            }
            InSourceFacts::Map {
                place: Some(src_place),
            } => {
                let key_def = match &self.ast(env.ctx.file).pattern(inner_pat).value {
                    syntax::Pattern::Tuple(items) => match items.as_slice() {
                        [first, _] => match &self.ast(env.ctx.file).pattern(*first).value {
                            syntax::Pattern::Binding(_, name) => self.resolve(name.span),
                            syntax::Pattern::Typed { pattern: inner, .. } => {
                                if let syntax::Pattern::Binding(_, name) =
                                    &self.ast(env.ctx.file).pattern(*inner).value
                                {
                                    self.resolve(name.span)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(kdef) = key_def {
                    d.add_contains(Atom::Val(src_place.clone()), Atom::Val(Place::local(kdef)));
                }
            }
            _ => {}
        }
        env.flow.refinements.dbm = d;
        if let Some((ty_id, norm_ann)) = ann_ty
            && !env.flags.shadow
            && matches!(norm_ann, Ty::Refined(..) | Ty::Literal(_))
        {
            let guard_span = self.ast(env.ctx.file).ty(ty_id).span;
            let mut verify_dbm = env.flow.refinements.dbm.clone();
            let target_atom = if let Some(def) = simple_def {
                Atom::Val(Place::local(def))
            } else {
                verify_dbm.fresh_temp()
            };
            self.verify_ty_refinements_on_atom(
                env,
                &verify_dbm,
                target_atom,
                None,
                &norm_ann,
                crate::proofs::ProofReport {
                    report_span: pat_span,
                    guard_span,
                    msg_prefix: "'in(...) as ...' element does not satisfy annotated refinement",
                    failure_code: Code::E0364,
                },
            );
        }
        bound_defs
    }

    pub(in crate::expr) fn check_array_comp(
        &mut self,
        env: &mut Env,
        (mode, mode_span, pattern, source, body): (
            Mode,
            Option<Span>,
            syntax::PatternId,
            ExprId,
            ExprId,
        ),
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let mode = (mode, mode_span);
        let (elem_ty, mut facts) = self.resolve_in_source(env, source);
        let expected_elem = expected.and_then(|t| {
            let mut cur = self.normalize(t);
            while let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
            }
            if let Ty::Array(m) = cur {
                Some(m.ty.clone())
            } else {
                None
            }
        });
        self.repack_all_unpacked(
            env,
            span,
            "mutable invariant must be restored before entering array comprehension",
        );
        let mut body_env = env.clone();
        self.snapshot_in_range_bounds(env, &mut body_env.flow.refinements.dbm, &mut facts, None);
        self.invalidate_loop_mutations(&mut body_env, body);
        body_env.frame.recur_frame = None;
        let _bound = self.bind_in_pattern(&mut body_env, mode, pattern, &elem_ty, &facts);
        let out_ty = self.expr(&mut body_env, body, expected_elem.as_ref());
        let final_elem_ty = if let Some(exp) = &expected_elem
            && matches!(
                self.normalize(exp),
                Ty::Refined(..) | Ty::Literal(_) | Ty::Callable(_)
            )
            && self.fits(&body_env, &out_ty, exp)
        {
            if !env.flags.shadow {
                let body_span = self.ast(env.ctx.file).expr(body).span;
                self.verify_ty_refinements(
                    &mut body_env,
                    body,
                    exp,
                    body_span,
                    "comprehension element does not satisfy refined type",
                );
            }
            exp.clone()
        } else {
            out_ty
        };
        env.merge_effects_from(&body_env);
        self.proofs.proved_terminating_loops.insert(span);
        self.invalidate_loop_mutations(env, body);
        Ty::Array(Box::new(crate::Member::plain(final_elem_ty)))
    }

    pub(in crate::expr) fn check_map_comp(
        &mut self,
        env: &mut Env,
        (mode, mode_span, pattern, source, key, value): (
            Mode,
            Option<Span>,
            syntax::PatternId,
            ExprId,
            ExprId,
            ExprId,
        ),
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let mode = (mode, mode_span);
        let (elem_ty, mut facts) = self.resolve_in_source(env, source);
        let expected_map = expected.and_then(|t| {
            let mut cur = self.normalize(t);
            while let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
            }
            if let Ty::Map(k, v) = cur {
                Some((*k, *v))
            } else {
                None
            }
        });
        self.repack_all_unpacked(
            env,
            span,
            "mutable invariant must be restored before entering map comprehension",
        );
        let mut body_env = env.clone();
        self.snapshot_in_range_bounds(env, &mut body_env.flow.refinements.dbm, &mut facts, None);
        self.invalidate_loop_mutations(&mut body_env, key);
        self.invalidate_loop_mutations(&mut body_env, value);
        body_env.frame.recur_frame = None;
        let _bound = self.bind_in_pattern(&mut body_env, mode, pattern, &elem_ty, &facts);

        let exp_k = expected_map.as_ref().map(|(k, _)| k);
        let key_ty = self.expr(&mut body_env, key, exp_k);
        if !env.flags.shadow
            && let Some(ek) = exp_k
            && matches!(self.normalize(ek), Ty::Refined(..) | Ty::Literal(_))
        {
            let key_span = self.ast(env.ctx.file).expr(key).span;
            self.verify_ty_refinements(
                &mut body_env,
                key,
                ek,
                key_span,
                "map comprehension key does not satisfy refined type",
            );
        }

        let exp_v = expected_map.as_ref().map(|(_, v)| v);
        let val_ty = self.expr(&mut body_env, value, exp_v.map(|v| &v.ty));
        if !env.flags.shadow
            && let Some(ev) = exp_v
            && matches!(self.normalize(&ev.ty), Ty::Refined(..) | Ty::Literal(_))
        {
            let val_span = self.ast(env.ctx.file).expr(value).span;
            self.verify_ty_refinements(
                &mut body_env,
                value,
                &ev.ty,
                val_span,
                "map comprehension value does not satisfy refined type",
            );
        }

        let val_mode = if let Some(ev) = exp_v {
            self.literal_element(&body_env, Some(value), ev).mode
        } else {
            self.literal_element_mode(&body_env, Some(value))
        };

        let norm_key = self.normalize(&key_ty);
        if self.contains_infer(&norm_key) {
            if !env.flags.shadow {
                self.pending_infer_checks
                    .push(crate::check::PendingInferCheck::MapKey {
                        env: Box::new(env.clone()),
                        key: key_ty.clone(),
                        span,
                    });
            }
        } else if !self.eligible_key(env, &norm_key) {
            self.error(Code::E0328, span, "invalid map key type");
        }

        env.merge_effects_from(&body_env);
        self.proofs.proved_terminating_loops.insert(span);
        self.invalidate_loop_mutations(env, key);
        self.invalidate_loop_mutations(env, value);
        Ty::Map(
            Box::new(key_ty),
            Box::new(crate::Member {
                mode: val_mode,
                ty: val_ty,
            }),
        )
    }

    fn for_body_needs_static_unroll(&self, file: lang_source::span::FileId, body: ExprId) -> bool {
        use lang_syntax::visit::{AstVisitor, walk_expr, walk_pattern, walk_stmt, walk_ty};

        struct StaticUnrollScan {
            needed: bool,
        }

        impl<'ast> AstVisitor<'ast> for StaticUnrollScan {
            fn visit_stmt(
                &mut self,
                ast: &'ast lang_syntax::syntax::Ast,
                id: lang_syntax::syntax::StmtId,
            ) {
                if self.needed {
                    return;
                }
                match &ast.stmt(id).value.kind {
                    lang_syntax::syntax::StmtKind::Function(_)
                    | lang_syntax::syntax::StmtKind::Type(_) => {}
                    _ => walk_stmt(self, ast, id),
                }
            }

            fn visit_expr(&mut self, ast: &'ast lang_syntax::syntax::Ast, id: ExprId) {
                if self.needed {
                    return;
                }
                match &ast.expr(id).value {
                    Expr::Quote(_)
                    | Expr::DynamicMember { .. }
                    | Expr::MappedRecord { .. }
                    | Expr::MappedTuple { .. }
                    | Expr::Member {
                        member: syntax::Member::Computed(_),
                        ..
                    } => {
                        self.needed = true;
                    }
                    Expr::Match { arms, .. } => {
                        if arms
                            .iter()
                            .any(|a| !matches!(a, syntax::MatchArm::Case { .. }))
                        {
                            self.needed = true;
                            return;
                        }
                        walk_expr(self, ast, id);
                    }
                    _ => walk_expr(self, ast, id),
                }
            }

            fn visit_ty(
                &mut self,
                ast: &'ast lang_syntax::syntax::Ast,
                id: lang_syntax::syntax::TypeId,
            ) {
                if self.needed {
                    return;
                }
                match &ast.ty(id).value {
                    syntax::Type::Project {
                        field: syntax::Member::Computed(_),
                        ..
                    }
                    | syntax::Type::Mapped { .. }
                    | syntax::Type::MappedTuple { .. } => {
                        self.needed = true;
                    }
                    _ => walk_ty(self, ast, id),
                }
            }

            fn visit_pattern(
                &mut self,
                ast: &'ast lang_syntax::syntax::Ast,
                id: syntax::PatternId,
            ) {
                if self.needed {
                    return;
                }
                if matches!(
                    ast.pattern(id).value,
                    syntax::Pattern::DynamicConstructor { .. }
                ) {
                    self.needed = true;
                    return;
                }
                walk_pattern(self, ast, id);
            }
        }

        let mut scan = StaticUnrollScan { needed: false };
        scan.visit_expr(self.ast(file), body);
        scan.needed
    }

    #[inline(never)]
    fn check_meta_per(
        &mut self,
        env: &mut Env,
        source: ExprId,
        pattern: syntax::PatternId,
        body: ExprId,
        span: Span,
    ) -> Ty {
        if !env.flags.shadow {
            self.staging.static_mapped.insert(
                span,
                crate::staging::StaticMapped {
                    caller: crate::env::StagingEnv::from_env(env),
                    iterable: source,
                    pattern,
                    body,
                    kind: crate::staging::MappedKind::MetaRecur,
                },
            );
        }
        let elem_ty = self.infer_iterable_element_ty(env, source);
        match self.eval_static_iterable_raw(env, source, span) {
            Ok(items) => {
                if !env.flags.shadow {
                    self.staging.concrete_mapped.insert(span, items.clone());
                }
                if items.is_empty() {
                    self.proofs.proved_terminating_loops.insert(span);
                    return Ty::Unit;
                }
                if items.len() > 1 {
                    self.invalidate_loop_mutations(env, body);
                }
                let defs = self.pattern_binding_defs(env.ctx.file, pattern);
                for &def_id in &defs {
                    self.staging.meta_parameters.insert(def_id);
                }
                for item in items {
                    let mut local = env.clone();
                    self.pattern(&mut local, pattern, &elem_ty);
                    self.map_static_bindings(&mut local, pattern, &item);
                    let _ = self.expect(&mut local, body, &Ty::Unit);
                    env.merge_effects_from(&local);
                }
                self.invalidate_loop_mutations(env, body);
            }
            Err(crate::eval::Signal::Dependent(_)) => {
                self.invalidate_loop_mutations(env, body);
                let mut local = env.clone();
                local.flags.checking_mapped_dependent = true;
                self.pattern(&mut local, pattern, &elem_ty);
                for def_id in self.pattern_binding_defs(env.ctx.file, pattern) {
                    self.staging.meta_parameters.insert(def_id);
                }
                let _ = self.expect(&mut local, body, &Ty::Unit);
                env.merge_effects_from(&local);
            }
            Err(failure) => {
                self.diagnostics.push(failure.diagnostic(span));
            }
        }
        self.proofs.proved_terminating_loops.insert(span);
        Ty::Unit
    }

    fn snapshot_in_range_bounds(
        &self,
        env: &Env,
        target_dbm: &mut crate::solver::Dbm,
        facts: &mut InSourceFacts,
        bound_ids: Option<&mut HashSet<u32>>,
    ) {
        if let InSourceFacts::Range {
            start,
            end,
            snapped,
            ..
        } = facts
        {
            let a_0 = self.expr_to_atom(env.dbm_ctx(), target_dbm, *start);
            let b_0 = self.expr_to_atom(env.dbm_ctx(), target_dbm, *end);
            let (lo_id, lo_snap) = target_dbm.fresh_loop_bound();
            target_dbm.add_le(lo_snap.clone(), a_0.clone(), 0);
            target_dbm.add_le(a_0, lo_snap.clone(), 0);
            let (hi_id, hi_snap) = target_dbm.fresh_loop_bound();
            target_dbm.add_le(hi_snap.clone(), b_0.clone(), 0);
            target_dbm.add_le(b_0, hi_snap.clone(), 0);
            if let Some(ids) = bound_ids {
                ids.insert(lo_id);
                ids.insert(hi_id);
            }
            *snapped = Some((lo_snap, hi_snap));
        }
    }
}

enum InSourceFacts {
    None,
    Range {
        start: ExprId,
        end: ExprId,
        inclusive: bool,
        snapped: Option<(crate::solver::Atom, crate::solver::Atom)>,
    },
    Array {
        place: Option<crate::solver::Place>,
    },
    Bytes,
    Map {
        place: Option<crate::solver::Place>,
    },
    Set {
        place: Option<crate::solver::Place>,
    },
}
