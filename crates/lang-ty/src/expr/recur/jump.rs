use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Expr, ExprId};

use crate::{
    Ty,
    check::{Checker, Env},
};

impl Checker<'_> {
    #[inline(never)]
    pub(in crate::expr) fn check_recur_jump(
        &mut self,
        env: &mut Env,
        args: &[syntax::RecurArg],
        span: Span,
    ) -> Ty {
        use crate::check::{SctMatrix, SctRel};
        use crate::solver::{Atom, Place};

        let Some(frame) = env.frame.recur_frame.clone() else {
            for arg in args {
                let _ = self.expr(env, arg.value, None);
            }
            return Ty::Never;
        };

        let has_named = args.iter().any(|a| a.name.is_some());
        let has_positional = args.iter().any(|a| a.name.is_none());

        if has_named && has_positional {
            self.error(
                Code::E0314,
                span,
                "recur(...) cannot mix positional and named arguments",
            );
            for arg in args {
                let _ = self.expr(env, arg.value, None);
            }
            if let Some(track) = self.proof_scratch.recur_sct.get_mut(&frame.loop_span) {
                track.jump_count += 1;
                track.invalid_jump = true;
            }
            return Ty::Never;
        }

        if !has_named && args.len() != frame.slots.len() {
            self.error(
                Code::E0314,
                span,
                format!(
                    "recur(...) expects {} argument(s), found {}",
                    frame.slots.len(),
                    args.len()
                ),
            );
            for arg in args {
                if let Expr::Range {
                    start: Some(s),
                    end: Some(e),
                    ..
                } = self.ast(env.ctx.file).expr(arg.value).value
                {
                    self.expect(env, s, &Ty::Int);
                    self.expect(env, e, &Ty::Int);
                } else {
                    let _ = self.expr(env, arg.value, None);
                }
            }
            if let Some(track) = self.proof_scratch.recur_sct.get_mut(&frame.loop_span) {
                track.jump_count += 1;
                track.invalid_jump = true;
            }
            return Ty::Never;
        }

        // Resolve per-slot updates (either from named updates or positional args).
        enum ResolvedSlot {
            Carry,
            Value(ExprId, Span),
            RangeEndpoints {
                lo: Option<(ExprId, Span)>,
                hi: Option<(ExprId, Span)>,
                inclusive: Option<bool>,
                arg_span: Span,
            },
        }
        let mut resolved: Vec<ResolvedSlot> = (0..frame.slots.len())
            .map(|_| ResolvedSlot::Carry)
            .collect();

        if has_named {
            let mut seen_names: HashSet<String> = HashSet::new();
            for arg in args {
                let Some(name) = &arg.name else { continue };
                let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                if !seen_names.insert(name.value.clone()) {
                    self.error(
                        Code::E0210,
                        name.span,
                        format!("duplicate recur argument '{}'", name.value),
                    );
                    let _ = self.expr(env, arg.value, None);
                    continue;
                }
                let mut matched = false;
                for (slot, res_slot) in frame.slots.iter().zip(resolved.iter_mut()) {
                    if let Some(rs) = &slot.is_range {
                        if rs.single_cursor && rs.lo_name.as_deref() == Some(name.value.as_str()) {
                            *res_slot = ResolvedSlot::Value(arg.value, arg_span);
                            matched = true;
                            break;
                        }
                        if !rs.single_cursor {
                            let is_lo = rs.lo_name.as_deref() == Some(name.value.as_str());
                            let is_hi = rs.hi_name.as_deref() == Some(name.value.as_str());
                            if is_lo || is_hi {
                                let entry = match std::mem::replace(res_slot, ResolvedSlot::Carry) {
                                    ResolvedSlot::RangeEndpoints {
                                        lo,
                                        hi,
                                        inclusive,
                                        arg_span: s,
                                    } => ResolvedSlot::RangeEndpoints {
                                        lo: if is_lo {
                                            Some((arg.value, arg_span))
                                        } else {
                                            lo
                                        },
                                        hi: if is_hi {
                                            Some((arg.value, arg_span))
                                        } else {
                                            hi
                                        },
                                        inclusive,
                                        arg_span: s,
                                    },
                                    _ => ResolvedSlot::RangeEndpoints {
                                        lo: is_lo.then_some((arg.value, arg_span)),
                                        hi: is_hi.then_some((arg.value, arg_span)),
                                        inclusive: Some(rs.inclusive),
                                        arg_span,
                                    },
                                };
                                *res_slot = entry;
                                matched = true;
                                break;
                            }
                        }
                    } else if slot.simple_name.as_deref() == Some(name.value.as_str()) {
                        *res_slot = ResolvedSlot::Value(arg.value, arg_span);
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    self.error(
                        Code::E0204,
                        name.span,
                        format!("unknown recur state binding '{}'", name.value),
                    );
                    let _ = self.expr(env, arg.value, None);
                }
            }
        } else {
            for ((arg, slot), res_slot) in
                args.iter().zip(frame.slots.iter()).zip(resolved.iter_mut())
            {
                let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                let arg_val = self.ast(env.ctx.file).expr(arg.value).value.clone();
                if let Some(rs) = &slot.is_range
                    && !rs.single_cursor
                {
                    match arg_val {
                        Expr::Range {
                            start: Some(s),
                            end: Some(e),
                            inclusive: arg_inc,
                        } => {
                            let lo = Some((s, self.ast(env.ctx.file).expr(s).span));
                            let hi = Some((e, self.ast(env.ctx.file).expr(e).span));
                            *res_slot = ResolvedSlot::RangeEndpoints {
                                lo,
                                hi,
                                inclusive: Some(arg_inc),
                                arg_span,
                            };
                        }
                        _ => {
                            self.error(
                                Code::E0301,
                                arg_span,
                                "recur(...) expects a bounded range argument 'a..b' or 'a..=b' for this slot",
                            );
                        }
                    }
                } else {
                    *res_slot = ResolvedSlot::Value(arg.value, arg_span);
                }
            }
        }

        let sct_dim = frame.slots.len() * 2
            + frame.tracked_containers.len()
            + frame.diff_pairs.len()
            + frame.tracked_int_places.len() * 2;
        let mut sct_mat = SctMatrix::new(sct_dim);
        let mut slot_next_exprs: Vec<Option<ExprId>> = vec![None; frame.slots.len()];
        let mut slot_is_carry: Vec<bool> = vec![false; frame.slots.len()];
        let mut varying_roots: HashSet<DefinitionId> = frame.varying_outer.clone();
        varying_roots.extend(frame.all_state_defs.iter().copied());
        let mut inv_val_updates: Vec<(DefinitionId, Option<ExprId>)> = Vec::new();
        let mut inv_len_updates: Vec<(DefinitionId, Option<ExprId>)> = Vec::new();
        let mut stalled_cursor: Option<(Span, String)> = None;
        let mut all_identity = !frame.slots.is_empty();
        let jump_file = env.ctx.file;
        let expr_resolves_to = |checker: &Self, expr_id: ExprId, target: Option<DefinitionId>| {
            target.is_some_and(|def| {
                matches!(
                    &checker.ast(jump_file).expr(expr_id).value,
                    Expr::Path(p) if checker.resolve(p.span) == Some(def)
                )
            })
        };

        for (slot_idx, (update, slot)) in resolved.into_iter().zip(frame.slots.iter()).enumerate() {
            if let Some(rs) = &slot.is_range {
                if rs.single_cursor {
                    match update {
                        ResolvedSlot::Carry => {
                            if let Some(ld) = rs.lo_def {
                                inv_val_updates.push((ld, None));
                            }
                            sct_mat.set(slot_idx * 2, slot_idx * 2, SctRel::Le);
                        }
                        ResolvedSlot::Value(arg, arg_span) => {
                            if !expr_resolves_to(self, arg, rs.lo_def) {
                                all_identity = false;
                            }
                            let arg_ty = self.expr(env, arg, Some(&slot.ty));
                            self.require(env, arg_span, &arg_ty, &slot.ty);
                            if !env.flags.shadow
                                && matches!(
                                    self.normalize(&slot.ty),
                                    Ty::Refined(..) | Ty::Literal(_)
                                )
                            {
                                self.verify_ty_refinements(
                                    env,
                                    arg,
                                    &slot.ty,
                                    arg_span,
                                    "recur(...) cursor does not satisfy state refinement",
                                );
                            }
                            let mut arg_dbm = env.flow.refinements.dbm.clone();
                            if !env.flags.shadow
                                && !arg_dbm.unsat
                                && let Some(ld) = rs.lo_def
                            {
                                let cur_atom = Atom::Val(Place::local(ld));
                                let next_atom = self.expr_to_atom(env.dbm_ctx(), &mut arg_dbm, arg);
                                if !arg_dbm.entails_le(&cur_atom, &next_atom, 0) {
                                    let mut diag = lang_source::diag::Diagnostic::error(
                                        Code::E0364,
                                        arg_span,
                                        "recur range cursor may move backward below loop invariant",
                                    );
                                    let goal = crate::solver::ProofPred::diff_le(
                                        Some(cur_atom.clone()),
                                        Some(next_atom.clone()),
                                        0,
                                    );
                                    self.attach_proof_failure_notes(
                                        Some(&env.frame),
                                        &mut diag,
                                        &arg_dbm,
                                        &goal,
                                    );
                                    self.diagnostics.push(diag);
                                } else if arg_dbm.entails_le(&cur_atom, &next_atom, -1) {
                                    sct_mat.set(slot_idx * 2, slot_idx * 2, SctRel::Lt);
                                } else {
                                    sct_mat.set(slot_idx * 2, slot_idx * 2, SctRel::Le);
                                    if stalled_cursor.is_none() {
                                        stalled_cursor = Some((
                                            arg_span,
                                            self.hir.definition(ld).name.value.clone(),
                                        ));
                                    }
                                }
                                inv_val_updates.push((ld, Some(arg)));
                            }
                        }
                        ResolvedSlot::RangeEndpoints { .. } => {}
                    }
                } else {
                    match update {
                        ResolvedSlot::Carry => {
                            if let Some(ld) = rs.lo_def {
                                inv_val_updates.push((ld, None));
                            }
                            if let Some(hd) = rs.hi_def {
                                inv_val_updates.push((hd, None));
                            }
                            sct_mat.set(slot_idx * 2, slot_idx * 2, SctRel::Le);
                        }
                        ResolvedSlot::RangeEndpoints {
                            lo,
                            hi,
                            inclusive,
                            arg_span,
                        } => {
                            if lo.is_some_and(|(s, _)| !expr_resolves_to(self, s, rs.lo_def))
                                || hi.is_some_and(|(e, _)| !expr_resolves_to(self, e, rs.hi_def))
                            {
                                all_identity = false;
                            }
                            if inclusive.is_some_and(|inc| inc != rs.inclusive) {
                                self.error(
                                    Code::E0301,
                                    arg_span,
                                    "recur(...) range argument inclusiveness ('..' vs '..=') must match loop header",
                                );
                            }
                            if let Some((s, _)) = lo {
                                self.expect(env, s, &Ty::Int);
                            }
                            if let Some((e, _)) = hi {
                                self.expect(env, e, &Ty::Int);
                            }
                            let mut arg_dbm = env.flow.refinements.dbm.clone();
                            if !env.flags.shadow && !arg_dbm.unsat {
                                let mut lo_strict = false;
                                let mut hi_strict = false;
                                let mut non_expanding = true;
                                if let Some(ld) = rs.lo_def {
                                    let lo_atom = Atom::Val(Place::local(ld));
                                    if let Some((s, s_span)) = lo {
                                        let s_atom =
                                            self.expr_to_atom(env.dbm_ctx(), &mut arg_dbm, s);
                                        if !arg_dbm.entails_le(&lo_atom, &s_atom, 0) {
                                            non_expanding = false;
                                            let mut diag = lang_source::diag::Diagnostic::error(
                                                Code::E0364,
                                                s_span,
                                                "recur range lower bound may expand below loop invariant",
                                            );
                                            let goal = crate::solver::ProofPred::diff_le(
                                                Some(lo_atom.clone()),
                                                Some(s_atom.clone()),
                                                0,
                                            );
                                            self.attach_proof_failure_notes(
                                                Some(&env.frame),
                                                &mut diag,
                                                &arg_dbm,
                                                &goal,
                                            );
                                            self.diagnostics.push(diag);
                                        } else if arg_dbm.entails_le(&lo_atom, &s_atom, -1) {
                                            lo_strict = true;
                                        }
                                        inv_val_updates.push((ld, Some(s)));
                                    } else {
                                        inv_val_updates.push((ld, None));
                                    }
                                }
                                if let Some(hd) = rs.hi_def {
                                    let hi_atom = Atom::Val(Place::local(hd));
                                    if let Some((e, e_span)) = hi {
                                        let e_atom =
                                            self.expr_to_atom(env.dbm_ctx(), &mut arg_dbm, e);
                                        if !arg_dbm.entails_le(&e_atom, &hi_atom, 0) {
                                            non_expanding = false;
                                            let mut diag = lang_source::diag::Diagnostic::error(
                                                Code::E0364,
                                                e_span,
                                                "recur range upper bound may expand above loop invariant",
                                            );
                                            let goal = crate::solver::ProofPred::diff_le(
                                                Some(e_atom.clone()),
                                                Some(hi_atom.clone()),
                                                0,
                                            );
                                            self.attach_proof_failure_notes(
                                                Some(&env.frame),
                                                &mut diag,
                                                &arg_dbm,
                                                &goal,
                                            );
                                            self.diagnostics.push(diag);
                                        } else if arg_dbm.entails_le(&e_atom, &hi_atom, -1) {
                                            hi_strict = true;
                                        }
                                        inv_val_updates.push((hd, Some(e)));
                                    } else {
                                        inv_val_updates.push((hd, None));
                                    }
                                }
                                if non_expanding {
                                    let bounded = match (rs.lo_def, rs.hi_def) {
                                        (Some(ld), Some(hd)) => {
                                            let lo_a = Atom::Val(Place::local(ld));
                                            let hi_a = Atom::Val(Place::local(hd));
                                            arg_dbm.entails_le(
                                                &lo_a,
                                                &hi_a,
                                                if rs.inclusive { 1 } else { 0 },
                                            )
                                        }
                                        (Some(ld), None) => {
                                            let lo_a = Atom::Val(Place::local(ld));
                                            arg_dbm.entails_le(
                                                &lo_a,
                                                &rs.init_hi,
                                                if rs.inclusive { 1 } else { 0 },
                                            )
                                        }
                                        _ => false,
                                    };
                                    let rel = if (lo_strict || hi_strict) && bounded {
                                        SctRel::Lt
                                    } else {
                                        SctRel::Le
                                    };
                                    sct_mat.set(slot_idx * 2, slot_idx * 2, rel);
                                }
                            }
                        }
                        ResolvedSlot::Value(..) => {}
                    }
                }
            } else {
                match update {
                    ResolvedSlot::Carry => {
                        if let Some(slot_c) = slot_is_carry.get_mut(slot_idx) {
                            *slot_c = true;
                        }
                        if let Some(def_id) = slot.simple_def {
                            let cur_dbm = &env.flow.refinements.dbm;
                            if !cur_dbm.unsat && slot.ty.erased_base() == Ty::Int {
                                let cur = Atom::Val(Place::local(def_id));
                                if cur_dbm.has_lower_bound_atom(&cur, &varying_roots) {
                                    sct_mat.set(slot_idx * 2, slot_idx * 2, SctRel::Le);
                                }
                                sct_mat.set(slot_idx * 2 + 1, slot_idx * 2 + 1, SctRel::Le);
                                inv_val_updates.push((def_id, None));
                            } else if !cur_dbm.unsat {
                                inv_len_updates.push((def_id, None));
                            }
                            if slot.acyclic_structural {
                                sct_mat.set(slot_idx * 2, slot_idx * 2, SctRel::Le);
                            }
                        }
                    }
                    ResolvedSlot::Value(arg, arg_span) => {
                        if let Some(ne) = slot_next_exprs.get_mut(slot_idx) {
                            *ne = Some(arg);
                        }
                        if !expr_resolves_to(self, arg, slot.simple_def) {
                            all_identity = false;
                        }
                        let arg_ty = self.expr(env, arg, Some(&slot.ty));
                        self.require(env, arg_span, &arg_ty, &slot.ty);
                        if !env.flags.shadow
                            && matches!(self.normalize(&slot.ty), Ty::Refined(..) | Ty::Literal(_))
                        {
                            self.verify_ty_refinements(
                                env,
                                arg,
                                &slot.ty,
                                arg_span,
                                "recur(...) argument does not satisfy state refinement",
                            );
                        }
                        let mut arg_dbm = env.flow.refinements.dbm.clone();
                        if let Some(def_id) = slot.simple_def {
                            if !arg_dbm.unsat && slot.ty.erased_base() == Ty::Int {
                                let cur_atom = Atom::Val(Place::local(def_id));
                                let next_atom = self.expr_to_atom(env.dbm_ctx(), &mut arg_dbm, arg);
                                for (src_idx, src_slot) in frame.slots.iter().enumerate() {
                                    if src_slot.is_range.is_none()
                                        && src_slot.ty.erased_base() == Ty::Int
                                        && let Some(src_def) = src_slot.simple_def
                                    {
                                        let src_atom = Atom::Val(Place::local(src_def));
                                        if arg_dbm.has_lower_bound_atom(&src_atom, &varying_roots) {
                                            if arg_dbm.entails_le(&next_atom, &src_atom, -1) {
                                                sct_mat.set(src_idx * 2, slot_idx * 2, SctRel::Lt);
                                            } else if arg_dbm.entails_le(&next_atom, &src_atom, 0) {
                                                sct_mat.set(src_idx * 2, slot_idx * 2, SctRel::Le);
                                            }
                                        }
                                    }
                                }
                                if arg_dbm.entails_le(&cur_atom, &next_atom, -1)
                                    && arg_dbm.has_upper_bound_atom(&cur_atom, &varying_roots)
                                {
                                    sct_mat.set(slot_idx * 2 + 1, slot_idx * 2 + 1, SctRel::Lt);
                                } else if arg_dbm.entails_le(&cur_atom, &next_atom, 0) {
                                    sct_mat.set(slot_idx * 2 + 1, slot_idx * 2 + 1, SctRel::Le);
                                }
                                inv_val_updates.push((def_id, Some(arg)));
                            } else if !arg_dbm.unsat {
                                inv_len_updates.push((def_id, Some(arg)));
                            }
                            if slot.acyclic_structural {
                                let direct_ref = if let Expr::Path(p) =
                                    &self.ast(env.ctx.file).expr(arg).value
                                {
                                    self.resolve(p.span)
                                } else {
                                    None
                                };
                                for (src_idx, src_slot) in frame.slots.iter().enumerate() {
                                    if src_slot.acyclic_structural
                                        && let Some(src_def) = src_slot.simple_def
                                    {
                                        if self.is_structural_subterm_of(env, arg, src_def) {
                                            sct_mat.set(src_idx * 2, slot_idx * 2, SctRel::Lt);
                                        } else if direct_ref == Some(src_def) {
                                            sct_mat.set(src_idx * 2, slot_idx * 2, SctRel::Le);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ResolvedSlot::RangeEndpoints { .. } => {}
                }
            }
        }

        // Populate capped `(lo, hi)` difference columns `hi - lo` in the SCT matrix.
        if !frame.diff_pairs.is_empty() && !env.flow.refinements.dbm.unsat {
            let diff_col_base = frame.slots.len() * 2 + frame.tracked_containers.len();
            let mut diff_dbm = env.flow.refinements.dbm.clone();
            let next_atoms: Vec<Option<Atom>> = frame
                .slots
                .iter()
                .enumerate()
                .map(|(idx, slot)| {
                    if slot.is_range.is_some() || slot.ty.erased_base() != Ty::Int {
                        return None;
                    }
                    let def_id = slot.simple_def?;
                    if slot_is_carry.get(idx).copied().unwrap_or(false) {
                        Some(Atom::Val(Place::local(def_id)))
                    } else {
                        let arg_e = slot_next_exprs.get(idx).copied().flatten()?;
                        Some(self.expr_to_atom(env.dbm_ctx(), &mut diff_dbm, arg_e))
                    }
                })
                .collect();
            for (p_idx, &(lo_idx, hi_idx)) in frame.diff_pairs.iter().enumerate() {
                let (Some(lo_def), Some(hi_def)) = (
                    frame.slots.get(lo_idx).and_then(|s| s.simple_def),
                    frame.slots.get(hi_idx).and_then(|s| s.simple_def),
                ) else {
                    continue;
                };
                let (Some(next_lo), Some(next_hi)) = (
                    next_atoms.get(lo_idx).and_then(Option::as_ref),
                    next_atoms.get(hi_idx).and_then(Option::as_ref),
                ) else {
                    continue;
                };
                let cur_lo = Atom::Val(Place::local(lo_def));
                let cur_hi = Atom::Val(Place::local(hi_def));
                // Well-foundedness: require a loop-invariant constant lower bound on `hi - lo`
                // (`cur_lo - cur_hi <= K` <=> `cur_hi - cur_lo >= -K`).
                if diff_dbm.diff_ub(&cur_lo, &cur_hi).is_none() {
                    continue;
                }
                let col = diff_col_base + p_idx;
                let hi_lt = diff_dbm.entails_le(next_hi, &cur_hi, -1);
                let hi_le = hi_lt || diff_dbm.entails_le(next_hi, &cur_hi, 0);
                let lo_gt = diff_dbm.entails_le(&cur_lo, next_lo, -1);
                let lo_ge = lo_gt || diff_dbm.entails_le(&cur_lo, next_lo, 0);
                if (hi_lt && lo_ge) || (hi_le && lo_gt) {
                    sct_mat.set(col, col, SctRel::Lt);
                } else if hi_le && lo_ge {
                    sct_mat.set(col, col, SctRel::Le);
                } else {
                    // 4-variable LinLe fallback for synchronized shifts (e.g. `recur(l + 2, r + 1)`):
                    // `(next_hi - next_lo) - (cur_hi - cur_lo) <= -1` (or `<= 0`).
                    let diff_terms = vec![
                        (next_hi.clone(), 1),
                        (next_lo.clone(), -1),
                        (cur_hi, -1),
                        (cur_lo, 1),
                    ];
                    if let Some(lt_pred) =
                        crate::solver::ProofPred::try_lin_le(diff_terms.clone(), -1)
                        && diff_dbm.entails_mut(&lt_pred)
                    {
                        sct_mat.set(col, col, SctRel::Lt);
                    } else if let Some(le_pred) =
                        crate::solver::ProofPred::try_lin_le(diff_terms, 0)
                        && diff_dbm.entails_mut(&le_pred)
                    {
                        sct_mat.set(col, col, SctRel::Le);
                    }
                }
            }
        }

        // Apply active loop-internal `defer` mutations before checking tracked container columns
        // and loop invariants, because `defer` blocks armed inside the loop run before jumping.
        let mut post_env = env.clone();
        if let Some(loop_defers) = env.frame.active_defers.get(frame.entry_defer_depth..) {
            let defers_owned: Vec<ExprId> = loop_defers.to_vec();
            for defer_expr in defers_owned {
                self.invalidate_loop_mutations(&mut post_env, defer_expr);
            }
        }
        self.repack_all_unpacked(
            &mut post_env,
            span,
            "mutable invariant must be restored before recur(...) jump",
        );

        // Populate tracked exclusive-`mut` container draining columns and confined/exclusive
        // integer place columns in the SCT matrix (checked AFTER loop-internal `defer`s).
        if !post_env.flow.refinements.dbm.unsat {
            let col_base = frame.slots.len() * 2;
            for (idx, (c_def, iter_atom)) in frame.tracked_containers.iter().enumerate() {
                let col = col_base + idx;
                let cur_len = Atom::Len(Place::local(*c_def));
                if post_env
                    .flow
                    .refinements
                    .dbm
                    .entails_le(&cur_len, iter_atom, -1)
                {
                    sct_mat.set(col, col, SctRel::Lt);
                } else if post_env
                    .flow
                    .refinements
                    .dbm
                    .entails_le(&cur_len, iter_atom, 0)
                {
                    sct_mat.set(col, col, SctRel::Le);
                }
            }
            let int_col_base =
                frame.slots.len() * 2 + frame.tracked_containers.len() + frame.diff_pairs.len();
            let post_dbm = &post_env.flow.refinements.dbm;
            for (idx, (place, iter_atom)) in frame.tracked_int_places.iter().enumerate() {
                let dec_col = int_col_base + idx * 2;
                let inc_col = dec_col + 1;
                let cur_val = Atom::Val(place.clone());
                if post_dbm.has_lower_bound_atom(iter_atom, &varying_roots) {
                    if post_dbm.entails_le(&cur_val, iter_atom, -1) {
                        sct_mat.set(dec_col, dec_col, SctRel::Lt);
                    } else if post_dbm.entails_le(&cur_val, iter_atom, 0) {
                        sct_mat.set(dec_col, dec_col, SctRel::Le);
                    }
                }
                if post_dbm.has_upper_bound_atom(iter_atom, &varying_roots) {
                    if post_dbm.entails_le(iter_atom, &cur_val, -1) {
                        sct_mat.set(inc_col, inc_col, SctRel::Lt);
                    } else if post_dbm.entails_le(iter_atom, &cur_val, 0) {
                        sct_mat.set(inc_col, inc_col, SctRel::Le);
                    }
                }
            }
        }

        // Re-verify explicit loop invariants and `where recur(...)` termination measures for the next iteration state.
        let post_unsat = post_env.flow.refinements.dbm.unsat;
        let mut jump_rank_ok = true;
        if (!frame.invariants.is_empty() || !frame.rank_measures.is_empty())
            && !env.flags.shadow
            && !post_env.flow.refinements.dbm.unsat
        {
            let mut next_dbm = post_env.flow.refinements.dbm.clone();
            let cur_rank_temps: Vec<Vec<Atom>> = frame
                .rank_measures
                .iter()
                .map(|(measures, _)| {
                    measures
                        .iter()
                        .map(|&m_expr| {
                            let a = self.expr_to_atom(post_env.dbm_ctx(), &mut next_dbm, m_expr);
                            let tmp = next_dbm.fresh_temp();
                            next_dbm.add_le(tmp.clone(), a.clone(), 0);
                            next_dbm.add_le(a, tmp.clone(), 0);
                            tmp
                        })
                        .collect()
                })
                .collect();
            let all_defs: HashSet<DefinitionId> = frame.all_state_defs.iter().copied().collect();
            let mut next_val_temps = Vec::with_capacity(inv_val_updates.len());
            for (def_id, expr_opt) in inv_val_updates {
                let next_atom = match expr_opt {
                    Some(arg) => self.expr_to_atom(post_env.dbm_ctx(), &mut next_dbm, arg),
                    None => Atom::Val(Place::local(def_id)),
                };
                let tmp = next_dbm.fresh_temp();
                next_dbm.add_le(tmp.clone(), next_atom.clone(), 0);
                next_dbm.add_le(next_atom, tmp.clone(), 0);
                next_val_temps.push((def_id, tmp));
            }
            let mut next_len_temps = Vec::with_capacity(inv_len_updates.len());
            for (def_id, expr_opt) in inv_len_updates {
                let len_atom = match expr_opt {
                    Some(arg) => {
                        let Some(arg_place) = self.resolve_place(&post_env, arg) else {
                            continue;
                        };
                        Atom::Len(arg_place)
                    }
                    None => Atom::Len(Place::local(def_id)),
                };
                let tmp = next_dbm.fresh_temp();
                next_dbm.add_le(tmp.clone(), len_atom.clone(), 0);
                next_dbm.add_le(len_atom, tmp.clone(), 0);
                next_len_temps.push((def_id, tmp));
            }
            next_dbm.project_out(|a| match a {
                Atom::Val(p) | Atom::Len(p) => all_defs.contains(&p.root),
                _ => false,
            });
            for (def_id, tmp) in next_val_temps {
                let cur = Atom::Val(Place::local(def_id));
                next_dbm.add_le(cur.clone(), tmp.clone(), 0);
                next_dbm.add_le(tmp, cur, 0);
            }
            for (def_id, tmp) in next_len_temps {
                let cur = Atom::Len(Place::local(def_id));
                next_dbm.add_le(cur.clone(), tmp.clone(), 0);
                next_dbm.add_le(tmp, cur, 0);
            }
            for ((measures, rspan), cur_atoms) in
                frame.rank_measures.iter().zip(cur_rank_temps.iter())
            {
                let next_atoms: Vec<Atom> = measures
                    .iter()
                    .map(|&m_expr| self.expr_to_atom(post_env.dbm_ctx(), &mut next_dbm, m_expr))
                    .collect();
                let mut all_nonneg = true;
                let mut failing_nonneg = None;
                for next_a in &next_atoms {
                    if !next_dbm.entails_le(&Atom::Zero, next_a, 0) {
                        all_nonneg = false;
                        failing_nonneg = Some(next_a.clone());
                        break;
                    }
                }
                let mut lex_dec = false;
                if all_nonneg {
                    for k in 0..next_atoms.len() {
                        let prefix_le =
                            (0..k).all(|j| match (next_atoms.get(j), cur_atoms.get(j)) {
                                (Some(na), Some(ca)) => next_dbm.entails_le(na, ca, 0),
                                _ => false,
                            });
                        if prefix_le
                            && let (Some(na), Some(ca)) = (next_atoms.get(k), cur_atoms.get(k))
                            && next_dbm.entails_le(na, ca, -1)
                        {
                            lex_dec = true;
                            break;
                        }
                    }
                }
                if !all_nonneg || !lex_dec {
                    jump_rank_ok = false;
                    let msg = if !all_nonneg {
                        "recur(...) jump does not keep termination measure non-negative"
                    } else {
                        "recur(...) jump does not strictly decrease termination measure"
                    };
                    let mut diag = lang_source::diag::Diagnostic::error(Code::E0710, span, msg);
                    if !self.hir.is_stdlib_file(rspan.file) {
                        diag =
                            diag.with_label(*rspan, "required by this 'where recur(...)' clause");
                    }
                    if let Some(bad_a) = failing_nonneg {
                        let goal =
                            crate::solver::ProofPred::diff_le(Some(Atom::Zero), Some(bad_a), 0);
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            &next_dbm,
                            &goal,
                        );
                        diag = diag.with_help(
                            "ensure the updated termination measure stays >= 0 before jumping",
                        );
                    } else if let (Some(na), Some(ca)) = (next_atoms.first(), cur_atoms.first()) {
                        let goal = crate::solver::ProofPred::diff_le(
                            Some(na.clone()),
                            Some(ca.clone()),
                            -1,
                        );
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            &next_dbm,
                            &goal,
                        );
                        diag = diag.with_help(
                            "ensure at least one termination measure component strictly decreases while earlier components do not grow",
                        );
                    }
                    self.diagnostics.push(diag);
                }
            }
            let mut next_env = Box::new(post_env);
            next_env.flow.refinements.dbm = next_dbm;
            self.verify_loop_invariants(
                &mut next_env,
                &frame.invariants,
                span,
                "recur loop invariant not preserved by recur(...)",
            );
        }

        if let Some(track) = self.proof_scratch.recur_sct.get_mut(&frame.loop_span)
            && !post_unsat
        {
            track.jump_count += 1;
            if !jump_rank_ok {
                track.rank_all_ok = false;
                track.invalid_jump = true;
            }
            if !frame.slots.is_empty() && !sct_mat.has_strict_diagonal() {
                if let Some((arg_span, cursor_name)) = stalled_cursor {
                    track
                        .hints
                        .push(crate::sct::NonAdvancingHint::StalledCursor {
                            arg_span,
                            cursor_name,
                        });
                } else if all_identity {
                    track
                        .hints
                        .push(crate::sct::NonAdvancingHint::IdentityJump { jump_span: span });
                }
            }
            track.matrices.push(sct_mat);
        }
        Ty::Never
    }

    pub(in crate::expr) fn check_loop_break(
        &mut self,
        env: &mut Env,
        value: Option<ExprId>,
        span: Span,
    ) {
        use crate::sct::LoopFrameKind;
        let Some(frame) = env.frame.recur_frame.clone() else {
            if let Some(v) = value {
                let _ = self.expr(env, v, None);
            }
            return;
        };

        let val_ty = match &frame.kind {
            LoopFrameKind::For {
                state: None,
                has_exit: false,
                ..
            } => {
                if let Some(val_expr) = value {
                    let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                    let found = self.expr(env, val_expr, Some(&Ty::Unit));
                    let norm = self.normalize(&found);
                    if !matches!(norm, Ty::Unit | Ty::Never | Ty::Unknown) {
                        self.error_diag(
                            lang_source::diag::Diagnostic::error(
                                Code::E0301,
                                val_span,
                                "'for' loop with a value-returning 'break' requires an 'else { ... }' block",
                            )
                            .with_help(
                                "add 'else { <default> }' after the 'for' body, or use bare 'break'",
                            ),
                        );
                    }
                }
                Ty::Unit
            }
            LoopFrameKind::For {
                state: Some(fold_state),
                ..
            } => {
                if let Some(val_expr) = value {
                    let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                    let found = self.expr(env, val_expr, Some(&fold_state.ty));
                    self.require(env, val_span, &found, &fold_state.ty);
                    if !env.flags.shadow
                        && matches!(
                            self.normalize(&fold_state.ty),
                            Ty::Refined(..) | Ty::Literal(_)
                        )
                    {
                        self.verify_ty_refinements(
                            env,
                            val_expr,
                            &fold_state.ty,
                            val_span,
                            "break value does not satisfy accumulator refinement",
                        );
                    }
                    found
                } else {
                    if !self.fits(env, &Ty::Unit, &fold_state.ty) {
                        self.error_diag(
                            lang_source::diag::Diagnostic::error(
                                Code::E0301,
                                span,
                                "fold 'for' requires 'break <value>' matching the accumulator type",
                            )
                            .with_help(
                                "pass a break value matching the accumulator, e.g. 'break acc'",
                            ),
                        );
                    }
                    Ty::Unit
                }
            }
            LoopFrameKind::For {
                state: None,
                break_expected,
                has_exit: true,
                ..
            }
            | LoopFrameKind::Loop { break_expected, .. } => {
                let eff_expected = break_expected.clone().or_else(|| {
                    self.proof_scratch
                        .loop_breaks
                        .get(&frame.loop_span)
                        .and_then(|t| t.breaks.first().map(|(ty, _, _)| ty.clone()))
                });
                if let Some(val_expr) = value {
                    let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                    let found = self.expr(env, val_expr, eff_expected.as_ref());
                    if let Some(exp) = &eff_expected {
                        self.require(env, val_span, &found, exp);
                        if !frame.is_fn_tail
                            && !env.flags.shadow
                            && matches!(self.normalize(exp), Ty::Refined(..) | Ty::Literal(_))
                        {
                            self.verify_ty_refinements(
                                env,
                                val_expr,
                                exp,
                                val_span,
                                "break value does not satisfy refined type",
                            );
                        }
                    }
                    found
                } else {
                    if let Some(exp) = &eff_expected {
                        self.require(env, span, &Ty::Unit, exp);
                    }
                    Ty::Unit
                }
            }
        };

        let mut post_env = env.clone();
        if let Some(loop_defers) = env.frame.active_defers.get(frame.entry_defer_depth..) {
            let defers_owned: Vec<ExprId> = loop_defers.to_vec();
            for defer_expr in defers_owned {
                self.invalidate_loop_mutations(&mut post_env, defer_expr);
            }
        }
        self.repack_all_unpacked(
            &mut post_env,
            span,
            "mutable invariant must be restored before 'break'",
        );
        if frame.is_fn_tail {
            self.verify_fn_return_proofs(&mut post_env, value, span);
        }
        let mut post_dbm = (*post_env.flow.refinements.dbm).clone();
        if let Some(val_expr) = value
            && !post_dbm.unsat
        {
            if self.is_int_expr_in(env.ctx.file, val_expr) {
                self.constrain_expr(
                    post_env.dbm_ctx(),
                    &mut post_dbm,
                    &super::LOOP_RES_VAL_ATOM,
                    val_expr,
                );
            } else if self.ty_has_len(&val_ty) {
                self.constrain_len_expr(
                    post_env.dbm_ctx(),
                    &mut post_dbm,
                    &super::LOOP_RES_LEN_ATOM,
                    val_expr,
                );
            }
            post_dbm.project_out(|a| {
                matches!(
                    a,
                    crate::solver::Atom::Temp(t)
                        if *t != u32::MAX && *t != u32::MAX - 1
                )
            });
        }
        if let Some(track) = self.proof_scratch.loop_breaks.get_mut(&frame.loop_span) {
            track.breaks.push((val_ty, span, post_dbm));
        }
    }

    pub(in crate::expr) fn check_loop_continue(
        &mut self,
        env: &mut Env,
        value: Option<ExprId>,
        span: Span,
    ) {
        use crate::sct::LoopFrameKind;
        use crate::solver::{Atom, Place};
        let Some(frame) = env.frame.recur_frame.clone() else {
            if let Some(v) = value {
                let _ = self.expr(env, v, None);
            }
            return;
        };
        let LoopFrameKind::For {
            state,
            range_cursor_def,
            ..
        } = &frame.kind
        else {
            if let Some(v) = value {
                let _ = self.expr(env, v, None);
            }
            return;
        };

        match state {
            None => {
                if let Some(val_expr) = value {
                    let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                    let found = self.expr(env, val_expr, Some(&Ty::Unit));
                    let norm = self.normalize(&found);
                    if !matches!(norm, Ty::Unit | Ty::Never | Ty::Unknown) {
                        self.error_diag(
                            lang_source::diag::Diagnostic::error(
                                Code::E0301,
                                val_span,
                                "'continue' in a 0-state 'for' loop cannot take a value",
                            )
                            .with_help(
                                "use bare 'continue', or add an accumulator state ', init as acc' to pass a value with 'continue'",
                            ),
                        );
                    }
                }
            }
            Some(fold_state) => {
                if let Some(val_expr) = value {
                    let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                    let found = self.expr(env, val_expr, Some(&fold_state.ty));
                    self.require(env, val_span, &found, &fold_state.ty);
                    if !env.flags.shadow
                        && matches!(
                            self.normalize(&fold_state.ty),
                            Ty::Refined(..) | Ty::Literal(_)
                        )
                    {
                        self.verify_ty_refinements(
                            env,
                            val_expr,
                            &fold_state.ty,
                            val_span,
                            "continue value does not satisfy accumulator refinement",
                        );
                    }
                } else if !self.fits(env, &Ty::Unit, &fold_state.ty) {
                    self.error_diag(
                        lang_source::diag::Diagnostic::error(
                            Code::E0301,
                            span,
                            "fold 'for' requires 'continue <next_acc>' with the next accumulator value",
                        )
                        .with_help("pass the next accumulator value, e.g. 'continue acc'"),
                    );
                }
            }
        }

        let mut post_env = env.clone();
        if let Some(loop_defers) = env.frame.active_defers.get(frame.entry_defer_depth..) {
            let defers_owned: Vec<ExprId> = loop_defers.to_vec();
            for defer_expr in defers_owned {
                self.invalidate_loop_mutations(&mut post_env, defer_expr);
            }
        }
        self.repack_all_unpacked(
            &mut post_env,
            span,
            "mutable invariant must be restored before 'continue'",
        );

        if !frame.invariants.is_empty() && !env.flags.shadow && !post_env.flow.refinements.dbm.unsat
        {
            let mut next_dbm = post_env.flow.refinements.dbm.clone();
            let acc_tmp = if let Some(fold_state) = state
                && let Some(acc_def) = fold_state.simple_def
                && let Some(val_expr) = value
            {
                let tmp = next_dbm.fresh_temp();
                if self.is_int_expr_in(env.ctx.file, val_expr) {
                    self.constrain_expr(post_env.dbm_ctx(), &mut next_dbm, &tmp, val_expr);
                    Some((acc_def, true, tmp))
                } else if self.ty_has_len(&fold_state.ty) {
                    self.constrain_len_expr(post_env.dbm_ctx(), &mut next_dbm, &tmp, val_expr);
                    Some((acc_def, false, tmp))
                } else {
                    None
                }
            } else {
                None
            };
            let cursor_tmp = range_cursor_def.map(|i_def| {
                let tmp = next_dbm.fresh_temp();
                next_dbm.add_eq(tmp.clone(), Atom::Val(Place::local(i_def)), 1);
                (i_def, tmp)
            });
            if let Some((acc_def, is_int, _)) = &acc_tmp {
                if *is_int {
                    next_dbm.project_out(|a| matches!(a, Atom::Val(p) if p.root == *acc_def));
                } else {
                    next_dbm.project_out(|a| matches!(a, Atom::Len(p) if p.root == *acc_def));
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
            let mut next_env = Box::new(post_env);
            next_env.flow.refinements.dbm = next_dbm;
            self.verify_loop_invariants(
                &mut next_env,
                &frame.invariants,
                span,
                "for loop invariant not preserved by 'continue'",
            );
        }

        if let Some(track) = self.proof_scratch.loop_breaks.get_mut(&frame.loop_span) {
            track.continue_count += 1;
        }
    }
}
