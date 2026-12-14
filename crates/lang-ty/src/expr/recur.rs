use std::collections::HashSet;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Expr, ExprId, Mode, StmtKind};

use crate::{
    Ty,
    check::{Checker, Env},
};

impl Checker<'_> {
    pub(super) fn check_recur_loop(
        &mut self,
        env: &mut Env,
        inits: &[syntax::RecurInit],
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
                "'recur @diverge' is not allowed inside erased type functions",
            );
        }
        use crate::check::{RecurFrame, RecurRangeSlot, RecurSlot, RecurTerminationTrack};
        use crate::dbm::{Atom, Place};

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
                        Code::E0410,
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
                        if matches!(slot_mode, Mode::Mut | Mode::Ref | Mode::Shared | Mode::Via) {
                            self.locals.live.insert(d);
                            if slot_mode == Mode::Shared {
                                self.locals.shared_live.insert(d);
                            }
                            if self.is_value_ty(env, &norm_ann) {
                                self.error(
                                    Code::E0410,
                                    self.ast(env.ctx.file).pattern(*inner).span,
                                    "access modes require a shared object type",
                                );
                            } else if matches!(slot_mode, Mode::Mut | Mode::Shared | Mode::Via)
                                && self.is_let_type_ty(env, &norm_ann)
                            {
                                self.error(
                                    Code::E0410,
                                    self.ast(env.ctx.file).pattern(*inner).span,
                                    "let type cannot carry mut, ^mut, or via access mode",
                                );
                            }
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
                    let raw_ty = self.expr(env, init.value, None);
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
                        if matches!(slot_mode, Mode::Mut | Mode::Ref | Mode::Shared | Mode::Via) {
                            self.locals.live.insert(d);
                            if slot_mode == Mode::Shared {
                                self.locals.shared_live.insert(d);
                            }
                            if self.is_value_ty(env, &state_ty) {
                                self.error(
                                    Code::E0410,
                                    pat_node.span,
                                    "access modes require a shared object type",
                                );
                            } else if matches!(slot_mode, Mode::Mut | Mode::Shared | Mode::Via)
                                && self.is_let_type_ty(env, &state_ty)
                            {
                                self.error(
                                    Code::E0410,
                                    pat_node.span,
                                    "let type cannot carry mut, ^mut, or via access mode",
                                );
                            }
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
            self.check_where_pred(&mut loop_env, &inv.pred);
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
                                Code::E0323,
                                m_span,
                                "recur Rank termination measure must be non-negative on entry",
                            );
                            if !self.hir.is_stdlib_file(rspan.file) && *rspan != m_span {
                                diag = diag.with_label(*rspan, "required by this Rank clause");
                            }
                            let goal =
                                crate::dbm::ProofPred::diff_le(Some(Atom::Zero), Some(atom), 0);
                            self.attach_proof_failure_notes(&mut diag, &rank_dbm, &goal);
                            diag = diag.with_help(
                                "prove measure >= 0 on loop entry (e.g. via a loop invariant `where (m >= 0)`)",
                            );
                            self.diagnostics.push(diag);
                        }
                    }
                }
            }
        }

        // Collect every definition bound by any `RecurInit` pattern (including destructured
        // tuples/records) so exit projection, invariant substitution, and SCT varying roots
        // never miss a loop-local state binding.
        let mut all_state_defs = Vec::new();
        {
            fn collect_pat_defs(
                checker: &Checker<'_>,
                file: lang_source::span::FileId,
                pat: syntax::PatternId,
                out: &mut Vec<DefinitionId>,
            ) {
                match &checker.ast(file).pattern(pat).value {
                    syntax::Pattern::Binding(_, name) => {
                        if let Some(d) = checker.resolve(name.span) {
                            out.push(d);
                        }
                    }
                    syntax::Pattern::RangeBind { lo, hi, .. } => {
                        if let Some(d) = checker.resolve(lo.span) {
                            out.push(d);
                        }
                        if let Some(d) = checker.resolve(hi.span) {
                            out.push(d);
                        }
                    }
                    syntax::Pattern::Tuple(items)
                    | syntax::Pattern::Wrap(_, items)
                    | syntax::Pattern::Or(items) => {
                        for &item in items {
                            collect_pat_defs(checker, file, item, out);
                        }
                    }
                    syntax::Pattern::Slice { elements, .. } => {
                        for &item in elements {
                            collect_pat_defs(checker, file, item, out);
                        }
                    }
                    syntax::Pattern::Constructor(_, Some(items)) => {
                        for &item in items {
                            collect_pat_defs(checker, file, item, out);
                        }
                    }
                    syntax::Pattern::Record { fields, rest } => {
                        for field in fields {
                            if let Some(p) = field.pattern {
                                collect_pat_defs(checker, file, p, out);
                            } else if let Some(d) = checker.resolve(field.name.span) {
                                out.push(d);
                            }
                        }
                        if let Some(rest_name) = rest.binding()
                            && let Some(d) = checker.resolve(rest_name.span)
                        {
                            out.push(d);
                        }
                    }
                    syntax::Pattern::Rest(Some(name)) => {
                        if let Some(d) = checker.resolve(name.span) {
                            out.push(d);
                        }
                    }
                    syntax::Pattern::Subset { binding, .. }
                    | syntax::Pattern::Typed {
                        pattern: binding, ..
                    } => collect_pat_defs(checker, file, *binding, out),
                    _ => {}
                }
            }
            for init in inits {
                collect_pat_defs(self, env.ctx.file, init.pattern, &mut all_state_defs);
            }
        }

        // Drop DBM facts on outer `var`/`mut`/`^mut` mutated inside `body`,
        // then seed `K-RECUR-RANGE` monotonic containment invariants + explicit loop invariants.
        let (mut loop_dbm, varying_outer) =
            self.loop_fallback_dbm_with_varying(env, &loop_env.flow.refinements.dbm, body);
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
        let single_cursors: Vec<RecurRangeSlot> = slots
            .iter()
            .filter_map(|s| s.is_range.as_ref().filter(|r| r.single_cursor).cloned())
            .collect();

        // Post-fixpoint-verified bounded 2-3 step loop widening (falls back safely on non-inductive or budget hit).
        if let Some(widened) = self.infer_widened_loop_dbm(
            env,
            &crate::narrowing::WidenLoopInput {
                entry_base_dbm: &loop_env.flow.refinements.dbm,
                init_constraints: &init_constraints,
                range_init_constraints: &range_init_constraints,
                slots: &slots,
                single_cursors: &single_cursors,
                all_state_defs: &all_state_defs,
                body,
            },
        ) {
            loop_dbm.meet_verified_from(&widened);
        }

        let mut iter_len_ids: Vec<u32> = Vec::new();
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
        loop_env.flow.refinements.dbm = loop_dbm.into();
        for slot in &slots {
            if let Some(d) = slot.simple_def {
                self.seed_ty_refinements(&mut loop_env, &Place::local(d), &slot.ty);
            }
        }
        let inv_env = Box::new((*loop_env).clone());
        self.seed_loop_invariants(
            &inv_env,
            &mut loop_env.flow.refinements.dbm,
            &spec.invariants,
        );

        let has_single_cursor = !single_cursors.is_empty();
        if let Some(exit_expr) = exit
            && !has_single_cursor
        {
            self.error(
                Code::E0120,
                self.ast(env.ctx.file).expr(exit_expr).span,
                "recur 'else' exit block requires a single-cursor range initializer ('lo..hi as i')",
            );
        }

        // Snapshot loop-header environment (before single-cursor entry guard) for the exit path.
        let header_env = Box::new((*loop_env).clone());
        for rs in &single_cursors {
            if let Some(ld) = rs.lo_def {
                loop_env.flow.refinements.dbm.add_le(
                    Atom::Val(Place::local(ld)),
                    rs.init_hi.clone(),
                    if rs.inclusive { 0 } else { -1 },
                );
            }
        }

        let entry_defer_depth = loop_env.frame.active_defers.len();
        let has_rank = !rank_measures.is_empty();
        loop_env.frame.recur_frame = Some(Box::new(RecurFrame {
            slots,
            invariants: spec.invariants.clone(),
            rank_measures,
            loop_span: span,
            varying_outer,
            all_state_defs: all_state_defs.clone(),
            tracked_containers,
            entry_defer_depth,
        }));
        self.proof_scratch.recur_sct.insert(
            span,
            RecurTerminationTrack {
                has_rank,
                invalid_jump: entry_rank_invalid,
                ..RecurTerminationTrack::default()
            },
        );

        let body_expected = if has_single_cursor && exit.is_none() {
            Some(&Ty::Never)
        } else {
            expected
        };
        if check_tail && !(has_single_cursor && exit.is_none()) {
            loop_env.flags.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let body_ty = self.expr(&mut loop_env, body, body_expected);
        env.merge_effects_from(&loop_env);

        if let Some(track) = self.proof_scratch.recur_sct.remove(&span) {
            if track.jump_count == 0 {
                self.proofs.zero_jump_loops.insert(span);
            }
            if track.is_terminating() {
                self.proofs.proved_terminating_loops.insert(span);
            } else if !allow_diverge && !env.flags.shadow && !(track.has_rank && !track.rank_all_ok)
            {
                let mut diag = lang_source::diag::Diagnostic::error(
                    Code::E0709,
                    span,
                    "recur loop is not proved to terminate; use a bounded cursor, add 'where Rank<...>', or mark explicitly as 'recur @diverge'",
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

        let local_state_defs: HashSet<DefinitionId> = all_state_defs.into_iter().collect();

        if has_single_cursor {
            let mut exit_env = header_env;
            exit_env.frame.recur_frame = env.frame.recur_frame.clone();
            if let [only_cursor] = single_cursors.as_slice()
                && let Some(ld) = only_cursor.lo_def
            {
                // Negated guard on loop exit: `init_hi <= i` (for `..`) or `init_hi < i` (for `..=`).
                exit_env.flow.refinements.dbm.add_le(
                    only_cursor.init_hi.clone(),
                    Atom::Val(Place::local(ld)),
                    if only_cursor.inclusive { -1 } else { 0 },
                );
            }
            if let Some(exit_expr) = exit {
                if check_tail {
                    exit_env.flags.checking_fn_tail = true;
                }
                let exit_expected = expected.or_else(|| {
                    (body_ty != Ty::Never && body_ty != Ty::Unknown).then_some(&body_ty)
                });
                let exit_ty = self.expr(&mut exit_env, exit_expr, exit_expected);
                env.merge_effects_from(&exit_env);
                let mut merged = self.merge_refinements(&loop_env, &exit_env, &body_ty, &exit_ty);
                merged.dbm.project_out(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => local_state_defs.contains(&p.root),
                    Atom::LoopBound(id) => loop_bound_ids.contains(id),
                    Atom::IterLen(id) => iter_len_ids.contains(id),
                    Atom::PopPreLen(_) => true,
                    _ => false,
                });
                env.flow.refinements = merged;
                self.join(env, span, body_ty, exit_ty)
            } else {
                if body_ty != Ty::Never && body_ty != Ty::Unknown {
                    self.error(
                        Code::E0707,
                        self.ast(env.ctx.file).expr(body).span,
                        "single-cursor recur loop without 'else' must end every body path with recur(...), return, ?, or panic; for early exit add 'else { () }' (returning '()' on exit branches) or 'else { ... }'",
                    );
                }
                let mut exit_dbm = exit_env.flow.refinements.dbm;
                exit_dbm.project_out(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => local_state_defs.contains(&p.root),
                    Atom::LoopBound(id) => loop_bound_ids.contains(id),
                    Atom::IterLen(id) => iter_len_ids.contains(id),
                    Atom::PopPreLen(_) => true,
                    _ => false,
                });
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
            if body_ty == Ty::Never || loop_env.flow.refinements.dbm.unsat {
                env.flow.refinements.dbm.unsat = true;
            } else {
                let mut exit_dbm = loop_env.flow.refinements.dbm.clone();
                exit_dbm.project_out(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => local_state_defs.contains(&p.root),
                    Atom::LoopBound(id) => loop_bound_ids.contains(id),
                    Atom::IterLen(id) => iter_len_ids.contains(id),
                    Atom::PopPreLen(_) => true,
                    _ => false,
                });
                env.flow.refinements.dbm = exit_dbm;
            }
            body_ty
        }
    }

    #[inline(never)]
    pub(super) fn check_recur_jump(
        &mut self,
        env: &mut Env,
        args: &[syntax::RecurArg],
        span: Span,
    ) -> Ty {
        use crate::check::{SctMatrix, SctRel};
        use crate::dbm::{Atom, Place};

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

        let mut sct_mat = SctMatrix::new(frame.slots.len() * 2 + frame.tracked_containers.len());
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
                                    self.error(
                                        Code::E0323,
                                        arg_span,
                                        "recur range cursor may move backward below loop invariant",
                                    );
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
                                            self.error(
                                                Code::E0323,
                                                s_span,
                                                "recur range lower bound may expand below loop invariant",
                                            );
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
                                            self.error(
                                                Code::E0323,
                                                e_span,
                                                "recur range upper bound may expand above loop invariant",
                                            );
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

        // Populate tracked exclusive-`mut` container draining columns in the SCT matrix.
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
        }

        // Re-verify explicit loop invariants and `where Rank<...>` termination measures for the next iteration state.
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
                        "recur(...) jump does not keep Rank termination measure non-negative"
                    } else {
                        "recur(...) jump does not strictly decrease Rank termination measure"
                    };
                    let mut diag = lang_source::diag::Diagnostic::error(Code::E0323, span, msg);
                    if !self.hir.is_stdlib_file(rspan.file) {
                        diag = diag.with_label(*rspan, "required by this Rank clause");
                    }
                    if let Some(bad_a) = failing_nonneg {
                        let goal = crate::dbm::ProofPred::diff_le(Some(Atom::Zero), Some(bad_a), 0);
                        self.attach_proof_failure_notes(&mut diag, &next_dbm, &goal);
                        diag = diag
                            .with_help("ensure the updated Rank measure stays >= 0 before jumping");
                    } else if let (Some(na), Some(ca)) = (next_atoms.first(), cur_atoms.first()) {
                        let goal =
                            crate::dbm::ProofPred::diff_le(Some(na.clone()), Some(ca.clone()), -1);
                        self.attach_proof_failure_notes(&mut diag, &next_dbm, &goal);
                        diag = diag.with_help(
                            "ensure at least one Rank component strictly decreases while earlier components do not grow",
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

    fn is_finite_collection_ty(&self, ty: &Ty) -> bool {
        let norm = self.normalize(ty);
        matches!(norm, Ty::Array(_) | Ty::Map(..)) || norm.as_set(self.hir).is_some()
    }

    fn collect_popped_container_roots(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Vec<DefinitionId> {
        use lang_syntax::visit::{AstVisitor, WithExprMode, walk_expr};

        struct PoppedCollector<'a> {
            checker: &'a Checker<'a>,
            seen: HashSet<DefinitionId>,
            out: Vec<DefinitionId>,
        }

        impl PoppedCollector<'_> {
            fn record_call(
                &mut self,
                ast: &syntax::Ast,
                callee: ExprId,
                first_arg: Option<ExprId>,
            ) {
                if let Expr::Path(p) = &ast.expr(callee).value
                    && let Some(def_id) = self.checker.resolve(p.span)
                    && (matches!(
                        self.checker.hir.intrinsic(def_id),
                        Some(Intrinsic::ArrayPop | Intrinsic::MapPopEntry | Intrinsic::MapRemove)
                    ) || self.checker.is_array_stdlib_callee(def_id, "remove")
                        || self.checker.is_array_stdlib_callee(def_id, "pop_front"))
                    && let Some(arg0) = first_arg
                    && let Expr::Path(ap) = &ast.expr(arg0).value
                    && let Some(root) = self.checker.resolve(ap.span)
                    && self.seen.insert(root)
                {
                    self.out.push(root);
                }
            }
        }

        impl<'ast> AstVisitor<'ast> for PoppedCollector<'_> {
            fn with_expr_mode(&self) -> WithExprMode {
                WithExprMode::Desugared
            }

            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Call { callee, args } => {
                        self.record_call(ast, *callee, args.first().map(|a| a.value));
                        walk_expr(self, ast, id);
                    }
                    Expr::Pipeline { value, target, .. } => {
                        self.visit_expr(ast, *value);
                        match &ast.expr(*target).value {
                            Expr::Call { callee, args } => {
                                self.record_call(ast, *callee, Some(*value));
                                self.visit_expr(ast, *callee);
                                for arg in args {
                                    self.visit_expr(ast, arg.value);
                                }
                            }
                            _ => {
                                self.record_call(ast, *target, Some(*value));
                                self.visit_expr(ast, *target);
                            }
                        }
                    }
                    Expr::Closure { .. } | Expr::Meta(_) | Expr::MetaBlock { .. } => {}
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut collector = PoppedCollector {
            checker: self,
            seen: HashSet::new(),
            out: Vec::new(),
        };
        collector.visit_expr(self.ast(file), expr);
        collector.out
    }

    fn recur_slot_only_nonneg_steps(
        &self,
        file: lang_source::span::FileId,
        body: ExprId,
        slot_idx: usize,
        slot_name: Option<&str>,
        slot_def: DefinitionId,
    ) -> bool {
        let mut jumps = Vec::new();
        self.collect_direct_recur_jumps(file, body, &mut jumps);
        if jumps.is_empty() {
            return true;
        }
        let ast = self.ast(file);
        for args in jumps {
            let is_named = args.iter().any(|a| a.name.is_some());
            let arg_expr = if is_named {
                let Some(name) = slot_name else {
                    return false;
                };
                match args
                    .iter()
                    .find(|a| a.name.as_ref().is_some_and(|n| n.value == name))
                {
                    Some(a) => a.value,
                    None => continue,
                }
            } else if let Some(a) = args.get(slot_idx) {
                a.value
            } else {
                return false;
            };
            if !self.is_slot_or_slot_plus_nonneg_lit(file, arg_expr, slot_def, ast) {
                return false;
            }
        }
        true
    }

    fn is_slot_or_slot_plus_nonneg_lit(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
        slot_def: DefinitionId,
        ast: &syntax::Ast,
    ) -> bool {
        match &ast.expr(expr).value {
            Expr::Path(path) => self.resolve(path.span) == Some(slot_def),
            Expr::Binary { op, left, right } if op.value == "+" => {
                let lhs_is_slot = matches!(&ast.expr(*left).value, Expr::Path(p) if self.resolve(p.span) == Some(slot_def));
                let rhs_is_slot = matches!(&ast.expr(*right).value, Expr::Path(p) if self.resolve(p.span) == Some(slot_def));
                (lhs_is_slot && self.nonneg_int_literal(file, *right).is_some())
                    || (rhs_is_slot && self.nonneg_int_literal(file, *left).is_some())
            }
            _ => self.nonneg_int_literal(file, expr).is_some(),
        }
    }

    fn collect_direct_recur_jumps<'a>(
        &'a self,
        file: lang_source::span::FileId,
        expr: ExprId,
        out: &mut Vec<&'a [syntax::RecurArg]>,
    ) {
        use lang_syntax::visit::{AstVisitor, WithExprMode, walk_expr};

        struct DirectRecurCollector<'a, 'b> {
            out: &'b mut Vec<&'a [syntax::RecurArg]>,
        }

        impl<'ast> AstVisitor<'ast> for DirectRecurCollector<'ast, '_> {
            fn with_expr_mode(&self) -> WithExprMode {
                WithExprMode::Desugared
            }

            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}
            fn visit_pattern(&mut self, _ast: &'ast syntax::Ast, _id: syntax::PatternId) {}

            fn visit_stmt(&mut self, ast: &'ast syntax::Ast, id: syntax::StmtId) {
                match &ast.stmt(id).value.kind {
                    StmtKind::Function(_) | StmtKind::Defer(_) => {}
                    _ => lang_syntax::visit::walk_stmt(self, ast, id),
                }
            }

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Closure { .. } | Expr::Meta(_) | Expr::MetaBlock { .. } => {}
                    Expr::RecurLoop { inits, exit, .. } => {
                        for init in inits {
                            self.visit_expr(ast, init.value);
                        }
                        if let Some(exit) = exit {
                            self.visit_expr(ast, *exit);
                        }
                    }
                    Expr::RecurJump { args } => {
                        self.out.push(args.as_slice());
                    }
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut collector = DirectRecurCollector { out };
        collector.visit_expr(self.ast(file), expr);
    }
}
