use std::collections::HashSet;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Condition, Expr, ExprId, Mode, StmtKind};

use crate::ty::{
    Ty,
    check::{Checker, Env},
};

impl Checker<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_recur_loop(
        &mut self,
        env: &mut Env,
        inits: &[syntax::RecurInit],
        spec: &syntax::LoopSpec,
        body: ExprId,
        exit: Option<ExprId>,
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
        tail_checked_inside: &mut bool,
    ) -> Ty {
        use crate::ty::check::{RecurFrame, RecurRangeSlot, RecurSlot, RecurTerminationTrack};
        use crate::ty::dbm::{Atom, Place};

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
            let pat_node = self.ast(env.file).pattern(init.pattern).clone();
            let val_span = self.ast(env.file).expr(init.value).span;
            let init_is_range = matches!(
                self.ast(env.file).expr(init.value).value,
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
                            &self.ast(env.file).pattern(*pattern).value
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
                } = self.ast(env.file).expr(init.value).value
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
                            self.ast(env.file).ty(ty_id).span,
                            "recur range cursor type annotation must be 'int' or an integer refinement",
                        );
                    }
                    norm
                } else {
                    Ty::Int
                };
                let mut d = loop_env.refinements.dbm.clone();
                let a_0 = self.expr_to_atom(env, &mut d, s);
                let b_0 = self.expr_to_atom(env, &mut d, e);
                let (lo_id, lo_snap) = d.fresh_loop_bound();
                loop_bound_ids.insert(lo_id);
                d.add_le(lo_snap.clone(), a_0.clone(), 0);
                d.add_le(a_0, lo_snap.clone(), 0);
                let (hi_id, hi_snap) = d.fresh_loop_bound();
                loop_bound_ids.insert(hi_id);
                d.add_le(hi_snap.clone(), b_0.clone(), 0);
                d.add_le(b_0, hi_snap.clone(), 0);
                loop_env.refinements.dbm = d;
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
                    let val_expr = self.ast(env.file).expr(init.value).value.clone();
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
                            let mut d = loop_env.refinements.dbm.clone();
                            let a_0 = self.expr_to_atom(env, &mut d, s);
                            let b_0 = self.expr_to_atom(env, &mut d, e);
                            let (lo_id, lo_snap) = d.fresh_loop_bound();
                            loop_bound_ids.insert(lo_id);
                            d.add_le(lo_snap.clone(), a_0.clone(), 0);
                            d.add_le(a_0, lo_snap.clone(), 0);
                            let (hi_id, hi_snap) = d.fresh_loop_bound();
                            loop_bound_ids.insert(hi_id);
                            d.add_le(hi_snap.clone(), b_0.clone(), 0);
                            d.add_le(b_0, hi_snap.clone(), 0);
                            loop_env.refinements.dbm = d;
                            (lo_snap, hi_snap)
                        }
                        _ => {
                            self.error(
                                Code::E0301,
                                val_span,
                                "range pattern 'lo..hi' requires a bounded range initializer 'a..b' or 'a..=b'",
                            );
                            let mut d = loop_env.refinements.dbm.clone();
                            let (lo_id, a_0) = d.fresh_loop_bound();
                            let (hi_id, b_0) = d.fresh_loop_bound();
                            loop_bound_ids.insert(lo_id);
                            loop_bound_ids.insert(hi_id);
                            loop_env.refinements.dbm = d;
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
                    if !env.shadow && matches!(norm_ann, Ty::Refined(..) | Ty::Literal(_)) {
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
                        if self.useful(env, &[shape], crate::ty::coverage::Shape::Any, &norm_ann) {
                            self.error(
                                Code::E0345,
                                self.ast(env.file).pattern(*inner).span,
                                "recur state pattern must be irrefutable",
                            );
                        }
                    }
                    self.pattern(&mut loop_env, *inner, &norm_ann);
                    let (slot_mode, simple_def, simple_name) =
                        if let syntax::Pattern::Binding(storage, name) =
                            &self.ast(env.file).pattern(*inner).value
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
                            self.live.insert(d);
                            if slot_mode == Mode::Shared {
                                self.shared_live.insert(d);
                            }
                            if self.is_value_ty(env, &norm_ann) {
                                self.error(
                                    Code::E0410,
                                    self.ast(env.file).pattern(*inner).span,
                                    "access modes require a shared object type",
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
                        if self.useful(env, &[shape], crate::ty::coverage::Shape::Any, &state_ty) {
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
                            self.live.insert(d);
                            if slot_mode == Mode::Shared {
                                self.shared_live.insert(d);
                            }
                            if self.is_value_ty(env, &state_ty) {
                                self.error(
                                    Code::E0410,
                                    pat_node.span,
                                    "access modes require a shared object type",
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

        // Verify entry invariants before widening to loop-invariant DBM.
        if !spec.invariants.is_empty() {
            let mut entry_env = Box::new((*loop_env).clone());
            let mut d = entry_env.refinements.dbm.clone();
            for &(def_id, init_expr) in &init_constraints {
                let p_atom = Atom::Val(Place::local(def_id));
                self.constrain_expr(env, &mut d, &p_atom, init_expr);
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
            entry_env.refinements.dbm = d;
            self.verify_loop_invariants(
                &mut entry_env,
                &spec.invariants,
                span,
                "recur loop invariant not satisfied on entry",
            );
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
                    syntax::Pattern::Record { fields, .. } => {
                        for field in fields {
                            if let Some(p) = field.pattern {
                                collect_pat_defs(checker, file, p, out);
                            } else if let Some(d) = checker.resolve(field.name.span) {
                                out.push(d);
                            }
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
                collect_pat_defs(self, env.file, init.pattern, &mut all_state_defs);
            }
        }

        // Drop DBM facts on outer `var`/`mut`/`^mut` mutated inside `body`,
        // then seed `K-RECUR-RANGE` monotonic containment invariants + explicit loop invariants.
        let (mut loop_dbm, varying_outer) =
            self.loop_fallback_dbm_with_varying(env, &loop_env.refinements.dbm, body);
        let varying_outer_spans: HashSet<Span> = varying_outer
            .iter()
            .map(|&id| self.hir.definition(id).name.span)
            .collect();
        self.recur_varying_outer.insert(span, varying_outer_spans);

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
                    let mut entry_d = env.refinements.dbm.clone();
                    let a = Atom::Val(Place::local(def_id));
                    self.constrain_expr(env, &mut entry_d, &a, init_expr);
                    entry_d.is_nonneg(&a)
                }
                && self.recur_slot_only_nonneg_steps(
                    env.file,
                    body,
                    slot_idx,
                    slot.simple_name.as_deref(),
                    def_id,
                )
            {
                loop_dbm.add_le(Atom::Zero, Atom::Val(Place::local(def_id)), 0);
            }
        }
        let mut iter_len_ids: Vec<u32> = Vec::new();
        let mut tracked_containers: Vec<(DefinitionId, Atom)> = Vec::new();
        {
            let popped = self.collect_popped_container_roots(env.file, body);
            for c_def in popped {
                if !all_state_defs.contains(&c_def)
                    && self.exclusive_mut_locals.contains(&c_def)
                    && !self.shared_live.contains(&c_def)
                    && !self.captured_locals.contains(&c_def)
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
        loop_env.refinements.dbm = loop_dbm;
        for slot in &slots {
            if let Some(d) = slot.simple_def {
                self.seed_ty_refinements(&mut loop_env, &Place::local(d), &slot.ty);
            }
        }
        let inv_env = Box::new((*loop_env).clone());
        self.seed_loop_invariants(&inv_env, &mut loop_env.refinements.dbm, &spec.invariants);

        let single_cursors: Vec<RecurRangeSlot> = slots
            .iter()
            .filter_map(|s| s.is_range.as_ref().filter(|r| r.single_cursor).cloned())
            .collect();
        let has_single_cursor = !single_cursors.is_empty();
        if let Some(exit_expr) = exit
            && !has_single_cursor
        {
            self.error(
                Code::E0120,
                self.ast(env.file).expr(exit_expr).span,
                "recur 'else' exit block requires a single-cursor range initializer ('lo..hi as i')",
            );
        }

        // Snapshot loop-header environment (before single-cursor entry guard) for the exit path.
        let header_env = Box::new((*loop_env).clone());
        for rs in &single_cursors {
            if let Some(ld) = rs.lo_def {
                loop_env.refinements.dbm.add_le(
                    Atom::Val(Place::local(ld)),
                    rs.init_hi.clone(),
                    if rs.inclusive { 0 } else { -1 },
                );
            }
        }

        let entry_defer_depth = loop_env.active_defers.len();
        loop_env.recur_frame = Some(RecurFrame {
            slots,
            invariants: spec.invariants.clone(),
            loop_span: span,
            varying_outer,
            all_state_defs: all_state_defs.clone(),
            tracked_containers,
            entry_defer_depth,
        });
        self.recur_sct
            .insert(span, RecurTerminationTrack::default());

        let body_expected = if has_single_cursor && exit.is_none() {
            Some(&Ty::Never)
        } else {
            expected
        };
        if check_tail && !(has_single_cursor && exit.is_none()) {
            loop_env.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let body_ty = self.expr(&mut loop_env, body, body_expected);
        env.merge_effects_from(&loop_env);

        if let Some(track) = self.recur_sct.remove(&span) {
            if track.jump_count == 0 {
                self.zero_jump_loops.insert(span);
            }
            if track.is_terminating() {
                self.proved_terminating_loops.insert(span);
            }
        }

        let local_state_defs: HashSet<DefinitionId> = all_state_defs.into_iter().collect();

        if has_single_cursor {
            let mut exit_env = header_env;
            exit_env.recur_frame = env.recur_frame.clone();
            if let [only_cursor] = single_cursors.as_slice()
                && let Some(ld) = only_cursor.lo_def
            {
                // Negated guard on loop exit: `init_hi <= i` (for `..`) or `init_hi < i` (for `..=`).
                exit_env.refinements.dbm.add_le(
                    only_cursor.init_hi.clone(),
                    Atom::Val(Place::local(ld)),
                    if only_cursor.inclusive { -1 } else { 0 },
                );
            }
            if let Some(exit_expr) = exit {
                if check_tail {
                    exit_env.checking_fn_tail = true;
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
                env.refinements = merged;
                self.join(env, span, body_ty, exit_ty)
            } else {
                if body_ty != Ty::Never && body_ty != Ty::Unknown {
                    self.error(
                        Code::E0707,
                        self.ast(env.file).expr(body).span,
                        "single-cursor recur loop without 'else' must end every body path with recur(...), return, ?, or panic; add 'else { ... }' for an explicit exit value",
                    );
                }
                let mut exit_dbm = exit_env.refinements.dbm;
                exit_dbm.project_out(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => local_state_defs.contains(&p.root),
                    Atom::LoopBound(id) => loop_bound_ids.contains(id),
                    Atom::IterLen(id) => iter_len_ids.contains(id),
                    Atom::PopPreLen(_) => true,
                    _ => false,
                });
                env.refinements.dbm = exit_dbm;
                Ty::Unit
            }
        } else {
            if let Some(exit_expr) = exit {
                let mut exit_env = header_env;
                exit_env.recur_frame = env.recur_frame.clone();
                let _ = self.expr(&mut exit_env, exit_expr, expected);
                env.merge_effects_from(&exit_env);
            }
            if body_ty == Ty::Never || loop_env.refinements.dbm.unsat {
                env.refinements.dbm.unsat = true;
            } else {
                let mut exit_dbm = loop_env.refinements.dbm.clone();
                exit_dbm.project_out(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => local_state_defs.contains(&p.root),
                    Atom::LoopBound(id) => loop_bound_ids.contains(id),
                    Atom::IterLen(id) => iter_len_ids.contains(id),
                    Atom::PopPreLen(_) => true,
                    _ => false,
                });
                env.refinements.dbm = exit_dbm;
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
        use crate::ty::check::{SctMatrix, SctRel};
        use crate::ty::dbm::{Atom, Place};

        let Some(frame) = env.recur_frame.clone() else {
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
            if let Some(track) = self.recur_sct.get_mut(&frame.loop_span) {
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
                } = self.ast(env.file).expr(arg.value).value
                {
                    self.expect(env, s, &Ty::Int);
                    self.expect(env, e, &Ty::Int);
                } else {
                    let _ = self.expr(env, arg.value, None);
                }
            }
            if let Some(track) = self.recur_sct.get_mut(&frame.loop_span) {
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
                let arg_span = self.ast(env.file).expr(arg.value).span;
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
                let arg_span = self.ast(env.file).expr(arg.value).span;
                let arg_val = self.ast(env.file).expr(arg.value).value.clone();
                if let Some(rs) = &slot.is_range
                    && !rs.single_cursor
                {
                    match arg_val {
                        Expr::Range {
                            start: Some(s),
                            end: Some(e),
                            inclusive: arg_inc,
                        } => {
                            let lo = Some((s, self.ast(env.file).expr(s).span));
                            let hi = Some((e, self.ast(env.file).expr(e).span));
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
                            let arg_ty = self.expr(env, arg, Some(&slot.ty));
                            self.require(env, arg_span, &arg_ty, &slot.ty);
                            if !env.shadow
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
                            let mut arg_dbm = env.refinements.dbm.clone();
                            if !env.shadow
                                && !arg_dbm.unsat
                                && let Some(ld) = rs.lo_def
                            {
                                let cur_atom = Atom::Val(Place::local(ld));
                                let next_atom = self.expr_to_atom(env, &mut arg_dbm, arg);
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
                            let mut arg_dbm = env.refinements.dbm.clone();
                            if !env.shadow && !arg_dbm.unsat {
                                let mut lo_strict = false;
                                let mut hi_strict = false;
                                let mut non_expanding = true;
                                if let Some(ld) = rs.lo_def {
                                    let lo_atom = Atom::Val(Place::local(ld));
                                    if let Some((s, s_span)) = lo {
                                        let s_atom = self.expr_to_atom(env, &mut arg_dbm, s);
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
                                        let e_atom = self.expr_to_atom(env, &mut arg_dbm, e);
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
                            let cur_dbm = &env.refinements.dbm;
                            if !cur_dbm.unsat && slot.ty.erased_base() == Ty::Int {
                                let cur = Atom::Val(Place::local(def_id));
                                if cur_dbm.entails_le(&Atom::Zero, &cur, 0) {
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
                        let arg_ty = self.expr(env, arg, Some(&slot.ty));
                        self.require(env, arg_span, &arg_ty, &slot.ty);
                        if !env.shadow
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
                        let mut arg_dbm = env.refinements.dbm.clone();
                        if let Some(def_id) = slot.simple_def {
                            if !arg_dbm.unsat && slot.ty.erased_base() == Ty::Int {
                                let cur_atom = Atom::Val(Place::local(def_id));
                                let next_atom = self.expr_to_atom(env, &mut arg_dbm, arg);
                                for (src_idx, src_slot) in frame.slots.iter().enumerate() {
                                    if src_slot.is_range.is_none()
                                        && src_slot.ty.erased_base() == Ty::Int
                                        && let Some(src_def) = src_slot.simple_def
                                    {
                                        let src_atom = Atom::Val(Place::local(src_def));
                                        if arg_dbm.entails_le(&Atom::Zero, &src_atom, 0) {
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
                                let direct_ref =
                                    if let Expr::Path(p) = &self.ast(env.file).expr(arg).value {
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
        if let Some(loop_defers) = env.active_defers.get(frame.entry_defer_depth..) {
            let defers_owned: Vec<ExprId> = loop_defers.to_vec();
            for defer_expr in defers_owned {
                self.invalidate_loop_mutations(&mut post_env, defer_expr);
            }
        }

        // Populate tracked exclusive-`mut` container draining columns in the SCT matrix.
        if !post_env.refinements.dbm.unsat {
            let col_base = frame.slots.len() * 2;
            for (idx, (c_def, iter_atom)) in frame.tracked_containers.iter().enumerate() {
                let col = col_base + idx;
                let cur_len = Atom::Len(Place::local(*c_def));
                if post_env.refinements.dbm.entails_le(&cur_len, iter_atom, -1) {
                    sct_mat.set(col, col, SctRel::Lt);
                } else if post_env.refinements.dbm.entails_le(&cur_len, iter_atom, 0) {
                    sct_mat.set(col, col, SctRel::Le);
                }
            }
        }

        // Re-verify explicit loop invariants for the next iteration state.
        if !frame.invariants.is_empty() && !env.shadow && !post_env.refinements.dbm.unsat {
            let mut next_dbm = post_env.refinements.dbm.clone();
            let all_defs: HashSet<DefinitionId> = frame.all_state_defs.iter().copied().collect();
            let mut next_val_temps = Vec::with_capacity(inv_val_updates.len());
            for (def_id, expr_opt) in inv_val_updates {
                let next_atom = match expr_opt {
                    Some(arg) => self.expr_to_atom(&post_env, &mut next_dbm, arg),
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
            let mut next_env = Box::new(post_env);
            next_env.refinements.dbm = next_dbm;
            self.verify_loop_invariants(
                &mut next_env,
                &frame.invariants,
                span,
                "recur loop invariant not preserved by recur(...)",
            );
        }

        if let Some(track) = self.recur_sct.get_mut(&frame.loop_span) {
            track.jump_count += 1;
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
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        self.walk_popped_containers(file, expr, &mut seen, &mut out);
        out
    }

    fn walk_popped_containers(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
        seen: &mut HashSet<DefinitionId>,
        out: &mut Vec<DefinitionId>,
    ) {
        let ast = self.ast(file);
        let record_call = |callee: ExprId,
                           first_arg: Option<ExprId>,
                           seen: &mut HashSet<DefinitionId>,
                           out: &mut Vec<DefinitionId>| {
            if let Expr::Path(p) = &ast.expr(callee).value
                && let Some(def_id) = self.resolve(p.span)
                && matches!(
                    self.hir.intrinsic(def_id),
                    Some(
                        Intrinsic::ArrayPop
                            | Intrinsic::ArrayRemove
                            | Intrinsic::MapPopEntry
                            | Intrinsic::MapRemove,
                    )
                )
                && let Some(arg0) = first_arg
                && let Expr::Path(ap) = &ast.expr(arg0).value
                && let Some(root) = self.resolve(ap.span)
                && seen.insert(root)
            {
                out.push(root);
            }
        };
        match &ast.expr(expr).value {
            Expr::Call { callee, args } => {
                record_call(*callee, args.first().map(|a| a.value), seen, out);
                self.walk_popped_containers(file, *callee, seen, out);
                for arg in args {
                    self.walk_popped_containers(file, arg.value, seen, out);
                }
            }
            Expr::Pipeline { value, target, .. } => {
                self.walk_popped_containers(file, *value, seen, out);
                match &ast.expr(*target).value {
                    Expr::Call { callee, args } => {
                        record_call(*callee, Some(*value), seen, out);
                        for arg in args {
                            self.walk_popped_containers(file, arg.value, seen, out);
                        }
                    }
                    _ => {
                        record_call(*target, Some(*value), seen, out);
                    }
                }
            }
            Expr::Block { statements, .. } | Expr::With { statements, .. } => {
                for &stmt_id in statements {
                    match &ast.stmt(stmt_id).value.kind {
                        StmtKind::Binding {
                            value, fallback, ..
                        } => {
                            if let Some(v) = value {
                                self.walk_popped_containers(file, *v, seen, out);
                            }
                            if let Some(f) = fallback {
                                self.walk_popped_containers(file, *f, seen, out);
                            }
                        }
                        StmtKind::Expr(e) | StmtKind::Defer(e) => {
                            self.walk_popped_containers(file, *e, seen, out);
                        }
                        StmtKind::WithExpr { desugared, .. } => {
                            self.walk_popped_containers(file, *desugared, seen, out);
                            break;
                        }
                        _ => {}
                    }
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.walk_popped_cond(file, condition, seen, out);
                self.walk_popped_containers(file, *yes, seen, out);
                if let Some(n) = no {
                    self.walk_popped_containers(file, *n, seen, out);
                }
            }
            Expr::Match { value, arms, .. } => {
                self.walk_popped_containers(file, *value, seen, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.walk_popped_cond(file, g, seen, out);
                    }
                    self.walk_popped_containers(file, arm.body, seen, out);
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        syntax::GuardArm::Wildcard(b) => {
                            self.walk_popped_containers(file, *b, seen, out);
                        }
                        syntax::GuardArm::Cond { condition, body } => {
                            self.walk_popped_cond(file, condition, seen, out);
                            self.walk_popped_containers(file, *body, seen, out);
                        }
                    }
                }
            }
            Expr::Unary { value, .. } | Expr::Cast { value, .. } | Expr::Raw(value) => {
                self.walk_popped_containers(file, *value, seen, out);
            }
            Expr::Binary { left, right, .. } => {
                self.walk_popped_containers(file, *left, seen, out);
                self.walk_popped_containers(file, *right, seen, out);
            }
            Expr::Transfer { value: Some(v), .. } => {
                self.walk_popped_containers(file, *v, seen, out);
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    self.walk_popped_containers(file, init.value, seen, out);
                }
                self.walk_popped_containers(file, *body, seen, out);
                if let Some(ex) = exit {
                    self.walk_popped_containers(file, *ex, seen, out);
                }
            }
            Expr::RecurJump { args } => {
                for a in args {
                    self.walk_popped_containers(file, a.value, seen, out);
                }
            }
            _ => {}
        }
    }

    fn walk_popped_cond(
        &self,
        file: lang_source::span::FileId,
        condition: &Condition,
        seen: &mut HashSet<DefinitionId>,
        out: &mut Vec<DefinitionId>,
    ) {
        for item in &condition.items {
            match item {
                syntax::ConditionItem::Expr(e) | syntax::ConditionItem::Let { value: e, .. } => {
                    self.walk_popped_containers(file, *e, seen, out);
                }
            }
        }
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
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::RecurLoop { .. } | Expr::Closure { .. } => {}
            Expr::RecurJump { args } => out.push(args.as_slice()),
            Expr::Block { statements, .. } => {
                for &s in statements {
                    self.collect_direct_recur_jumps_stmt(file, s, out);
                }
            }
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                for h in handlers {
                    self.collect_direct_recur_jumps(file, h.value, out);
                }
                for &s in statements {
                    self.collect_direct_recur_jumps_stmt(file, s, out);
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    match item {
                        syntax::ConditionItem::Expr(e)
                        | syntax::ConditionItem::Let { value: e, .. } => {
                            self.collect_direct_recur_jumps(file, *e, out);
                        }
                    }
                }
                self.collect_direct_recur_jumps(file, *yes, out);
                if let Some(n) = no {
                    self.collect_direct_recur_jumps(file, *n, out);
                }
            }
            Expr::Match { value, arms, .. } => {
                self.collect_direct_recur_jumps(file, *value, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        for item in &g.items {
                            match item {
                                syntax::ConditionItem::Expr(e)
                                | syntax::ConditionItem::Let { value: e, .. } => {
                                    self.collect_direct_recur_jumps(file, *e, out);
                                }
                            }
                        }
                    }
                    self.collect_direct_recur_jumps(file, arm.body, out);
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        syntax::GuardArm::Wildcard(b) => {
                            self.collect_direct_recur_jumps(file, *b, out);
                        }
                        syntax::GuardArm::Cond { condition, body } => {
                            for item in &condition.items {
                                match item {
                                    syntax::ConditionItem::Expr(e)
                                    | syntax::ConditionItem::Let { value: e, .. } => {
                                        self.collect_direct_recur_jumps(file, *e, out);
                                    }
                                }
                            }
                            self.collect_direct_recur_jumps(file, *body, out);
                        }
                    }
                }
            }
            Expr::Binary { left, right, .. } => {
                self.collect_direct_recur_jumps(file, *left, out);
                self.collect_direct_recur_jumps(file, *right, out);
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Member { base: value, .. } => {
                self.collect_direct_recur_jumps(file, *value, out);
            }
            Expr::Meta(v) => {
                self.collect_direct_recur_jumps(file, *v, out);
            }
            Expr::Index { base, index, .. } => {
                self.collect_direct_recur_jumps(file, *base, out);
                self.collect_direct_recur_jumps(file, *index, out);
            }
            Expr::Call { callee, args } => {
                self.collect_direct_recur_jumps(file, *callee, out);
                for a in args {
                    self.collect_direct_recur_jumps(file, a.value, out);
                }
            }
            Expr::Wrap { args, .. } => {
                for a in args {
                    self.collect_direct_recur_jumps(file, a.value, out);
                }
            }
            Expr::Pipeline { value, target, .. } => {
                self.collect_direct_recur_jumps(file, *value, out);
                self.collect_direct_recur_jumps(file, *target, out);
            }
            Expr::Tuple(xs) | Expr::Array(xs) => {
                for &x in xs {
                    self.collect_direct_recur_jumps(file, x, out);
                }
            }
            Expr::Transfer { value: Some(v), .. } => {
                self.collect_direct_recur_jumps(file, *v, out);
            }
            _ => {}
        }
    }

    fn collect_direct_recur_jumps_stmt<'a>(
        &'a self,
        file: lang_source::span::FileId,
        stmt_id: syntax::StmtId,
        out: &mut Vec<&'a [syntax::RecurArg]>,
    ) {
        match &self.ast(file).stmt(stmt_id).value.kind {
            syntax::StmtKind::Binding {
                value, fallback, ..
            } => {
                if let Some(v) = value {
                    self.collect_direct_recur_jumps(file, *v, out);
                }
                if let Some(e) = fallback {
                    self.collect_direct_recur_jumps(file, *e, out);
                }
            }
            syntax::StmtKind::Expr(value) => {
                self.collect_direct_recur_jumps(file, *value, out);
            }
            syntax::StmtKind::WithExpr { desugared, .. } => {
                self.collect_direct_recur_jumps(file, *desugared, out);
            }
            _ => {}
        }
    }
}
