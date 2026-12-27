use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Expr, ExprId, Mode, StmtId, StmtKind};

use crate::{
    NarrowDrop, NarrowDropCause, Ty,
    check::{Checker, Env},
    solver::{Atom, PathStep, Place},
};

use super::{CowDbm, Fact, Refinements};

/// Classification of open/effectful mutations encountered while scanning an expression or loop body.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum OpenMutation {
    /// No open-state or non-`@io` effect calls were observed.
    #[default]
    None,
    /// Only non-`@io` effect calls (without `^mut` aliasing, `&up`, `&`, or `Ctl::resume`/`unwind`).
    EffectOnly,
    /// Arbitrary open-state, `^mut` aliasing, `&up`, unknown callee, or continuation resume/unwind.
    AnyLive,
}

impl OpenMutation {
    pub(crate) fn merge(&mut self, other: Self) {
        if other > *self {
            *self = other;
        }
    }
}

/// Places mutated or resized inside a scanned expression or loop body.
#[derive(Clone, Debug, Default)]
pub(crate) struct LoopMutations {
    /// Whole slots or fields assigned directly (`x = ...`, `s.n += 1`).
    pub(crate) mutated_places: HashSet<Place>,
    /// Container/buffer places whose indexed elements were written (`xs[i] = ...`, `f(mut xs[i])`).
    /// Preserves container `Len(p)` and nominal inner handle `p._` while wiping `p[...]` elements.
    pub(crate) indexed_places: HashSet<Place>,
    /// Places potentially resized or wholly overwritten (`Array::push(mut s.xs, v)`, `s.xs = []`).
    pub(crate) resized_places: HashSet<Place>,
    /// Coarsest open-state / effect mutation encountered.
    pub(crate) open_mut: OpenMutation,
}

impl LoopMutations {
    pub(crate) fn atom_invalidated(&self, atom: &Atom) -> bool {
        match atom {
            Atom::Val(p) => {
                self.mutated_places
                    .iter()
                    .any(|mp| p.extends(mp) || mp.extends(p))
                    || self
                        .resized_places
                        .iter()
                        .any(|rp| p.extends(rp) || rp.extends(p))
                    || self.indexed_places.iter().any(|ip| {
                        p.extends(ip)
                            && matches!(
                                p.path.get(ip.path.len()),
                                Some(PathStep::Index(_) | PathStep::Key(_))
                            )
                    })
            }
            Atom::Len(p) => {
                self.mutated_places
                    .iter()
                    .any(|mp| p.extends(mp) && p.path.len() > mp.path.len())
                    || self.resized_places.iter().any(|rp| p.extends(rp))
                    || self.indexed_places.iter().any(|ip| {
                        p.extends(ip)
                            && matches!(
                                p.path.get(ip.path.len()),
                                Some(PathStep::Index(_) | PathStep::Key(_))
                            )
                    })
            }
            _ => false,
        }
    }
}

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // Write, Call & Live Invalidation + Branch Merge
    // -------------------------------------------------------------------------

    pub(crate) fn invalidate_loop_mutations(&mut self, env: &mut Env, body: ExprId) {
        env.flow.refinements.dbm =
            CowDbm::from(self.loop_fallback_dbm(env, &env.flow.refinements.dbm, body));
    }

    pub(super) fn collect_call_mutations_detailed_in(
        &self,
        file: lang_source::span::FileId,
        callee: ExprId,
        args: impl Iterator<Item = (Mode, ExprId)>,
        out: &mut LoopMutations,
    ) {
        let ast = self.ast(file);
        let args: Vec<(Mode, ExprId)> = args.collect();
        let callee_id = match &ast.expr(callee).value {
            Expr::Path(path) => self.resolve(path.span),
            _ => None,
        };
        let length_preserving = callee_id.is_some_and(|id| self.is_length_preserving_callee(id));
        let callee_sig = callee_id.and_then(|id| self.callables.get(&id));
        let mut any_shared_arg = false;
        if !length_preserving {
            for (arg_idx, &(mode, value)) in args.iter().enumerate() {
                let param_preserves_len = mode == Mode::Mut
                    && callee_sig
                        .and_then(|sig| sig.parameters.get(arg_idx))
                        .is_some_and(|p| Self::is_exact_array_len_refinement(&p.ty));
                let arg_span = ast.expr(value).span;
                let plain_has_live = mode == Mode::Plain
                    && self.types.get(&arg_span).is_some_and(|t| {
                        let n = self.normalize(t);
                        n.contains_live_member_schema()
                            || matches!(n.erased_base(), Ty::Callable(_))
                    });
                if (matches!(mode, Mode::Mut | Mode::Shared) || plain_has_live)
                    && !param_preserves_len
                {
                    if let Some(p) = self.place_in(file, value) {
                        if self.locals.shared_live.contains(&p.root)
                            || (!p.path.is_empty() && !self.place_spine_is_exclusive(&p))
                        {
                            out.open_mut.merge(OpenMutation::AnyLive);
                        }
                        out.resized_places.insert(p);
                    } else if self.is_indexed_subplace_in(file, value) {
                        if let Some(root) = self.indexed_root_place_in(file, value) {
                            if self.locals.shared_live.contains(&root.root)
                                || (!root.path.is_empty() && !self.place_spine_is_exclusive(&root))
                            {
                                out.open_mut.merge(OpenMutation::AnyLive);
                            }
                            out.indexed_places.insert(root);
                        } else {
                            out.open_mut.merge(OpenMutation::AnyLive);
                        }
                    } else {
                        for (_, ref_id) in self.hir.references_within(arg_span) {
                            out.resized_places.insert(Place::local(ref_id));
                        }
                    }
                    if mode == Mode::Shared {
                        any_shared_arg = true;
                        out.open_mut.merge(OpenMutation::AnyLive);
                    }
                }
            }
        }
        let call_open_kind = match &ast.expr(callee).value {
            Expr::Path(path) => match self.resolve(path.span) {
                Some(id) => {
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::ResumeCtl | Intrinsic::UnwindCtl)
                    ) {
                        OpenMutation::AnyLive
                    } else if matches!(
                        self.hir.definition(id).kind,
                        lang_hir::DefinitionKind::Variant(_) | lang_hir::DefinitionKind::Type
                    ) || (self.hir.operation_effect(id).is_none()
                        && self.hir.intrinsic(id).is_some())
                    {
                        OpenMutation::None
                    } else if let Some(sig) = self.callables.get(&id) {
                        let is_state_open = sig.open_state
                            || sig.has_live_up()
                            || sig.has_open_effect_or_state_param()
                            || sig.state.contains(&crate::StateClause::Share);
                        let has_effects = sig.open_effects
                            || !sig.effect_vars.is_empty()
                            || !sig.effect_infers.is_empty()
                            || sig.effects.iter().any(|e| e != "io")
                            || self.hir.operation_effect(id).is_some();
                        if is_state_open || any_shared_arg {
                            OpenMutation::AnyLive
                        } else if has_effects {
                            OpenMutation::EffectOnly
                        } else if !sig.state.is_empty() {
                            OpenMutation::AnyLive
                        } else {
                            OpenMutation::None
                        }
                    } else {
                        OpenMutation::AnyLive
                    }
                }
                None => OpenMutation::AnyLive,
            },
            _ => OpenMutation::AnyLive,
        };
        if !length_preserving || call_open_kind != OpenMutation::None {
            out.open_mut.merge(call_open_kind);
        }
        self.collect_loop_mutations_detailed_in(file, callee, out);
        for &(_, value) in &args {
            self.collect_loop_mutations_detailed_in(file, value, out);
        }
    }

    pub(crate) fn collect_loop_mutations(
        &self,
        env: &Env,
        expr: ExprId,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        self.collect_loop_mutations_in(env.ctx.file, expr, mutated_vars, resized_colls, has_open);
    }

    pub(crate) fn collect_loop_mutations_in(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let mut out = LoopMutations {
            open_mut: if *has_open {
                OpenMutation::AnyLive
            } else {
                OpenMutation::None
            },
            ..Default::default()
        };
        self.collect_loop_mutations_detailed_in(file, expr, &mut out);
        mutated_vars.extend(out.mutated_places.into_iter().map(|p| p.root));
        mutated_vars.extend(out.indexed_places.into_iter().map(|p| p.root));
        resized_colls.extend(out.resized_places.into_iter().map(|p| p.root));
        if out.open_mut != OpenMutation::None {
            *has_open = true;
        }
    }

    pub(crate) fn collect_loop_mutations_detailed_in(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
        out: &mut LoopMutations,
    ) {
        use lang_syntax::visit::{AstVisitor, WithExprMode, walk_expr, walk_stmt};

        struct LoopMutationCollector<'a> {
            checker: &'a Checker<'a>,
            file: lang_source::span::FileId,
            out: &'a mut LoopMutations,
        }

        impl<'ast> AstVisitor<'ast> for LoopMutationCollector<'_> {
            fn with_expr_mode(&self) -> WithExprMode {
                WithExprMode::Desugared
            }

            fn visit_ty(
                &mut self,
                _ast: &'ast lang_syntax::syntax::Ast,
                _id: lang_syntax::syntax::TypeId,
            ) {
            }

            fn visit_stmt(&mut self, ast: &'ast lang_syntax::syntax::Ast, id: StmtId) {
                match &ast.stmt(id).value.kind {
                    StmtKind::Function(_)
                    | StmtKind::Type(_)
                    | StmtKind::Effect { .. }
                    | StmtKind::EffectAlias { .. }
                    | StmtKind::Sub { .. }
                    | StmtKind::Import(_)
                    | StmtKind::Resource(_)
                    | StmtKind::Error => {}
                    _ => walk_stmt(self, ast, id),
                }
            }

            fn visit_expr(&mut self, ast: &'ast lang_syntax::syntax::Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Binary { op, left, right } => {
                        if matches!(
                            op.value.as_str(),
                            "=" | "+="
                                | "-="
                                | "*="
                                | "/="
                                | "%="
                                | "<<="
                                | ">>="
                                | "&="
                                | "|="
                                | "^="
                        ) {
                            if op.value == "="
                                && let Some((base, _)) =
                                    self.checker.is_map_indexed_write_in(self.file, *left)
                            {
                                if let Some(p) = self.checker.resolve_place_in(self.file, base) {
                                    if self.checker.locals.shared_live.contains(&p.root)
                                        || (!p.path.is_empty()
                                            && !self.checker.place_spine_is_exclusive(&p))
                                    {
                                        self.out.open_mut.merge(OpenMutation::AnyLive);
                                    }
                                    self.out.mutated_places.insert(p.clone());
                                    self.out.resized_places.insert(p);
                                } else {
                                    self.out.open_mut.merge(OpenMutation::AnyLive);
                                }
                            } else if let Some(p) = self.checker.place_in(self.file, *left) {
                                if self.checker.locals.shared_live.contains(&p.root)
                                    || (!p.path.is_empty()
                                        && !self.checker.place_spine_is_exclusive(&p))
                                {
                                    self.out.open_mut.merge(OpenMutation::AnyLive);
                                }
                                if !self.checker.is_indexed_subplace_in(self.file, *left) {
                                    self.out.resized_places.insert(p.clone());
                                }
                                self.out.mutated_places.insert(p);
                            } else if self.checker.is_indexed_subplace_in(self.file, *left) {
                                if let Some(root) =
                                    self.checker.indexed_root_place_in(self.file, *left)
                                {
                                    if self.checker.locals.shared_live.contains(&root.root)
                                        || (!root.path.is_empty()
                                            && !self.checker.place_spine_is_exclusive(&root))
                                    {
                                        self.out.open_mut.merge(OpenMutation::AnyLive);
                                    }
                                    self.out.indexed_places.insert(root);
                                } else {
                                    self.out.open_mut.merge(OpenMutation::AnyLive);
                                }
                            } else {
                                self.out.open_mut.merge(OpenMutation::AnyLive);
                            }
                        }
                        self.visit_expr(ast, *left);
                        self.visit_expr(ast, *right);
                    }
                    Expr::Call { callee, args } => {
                        self.checker.collect_call_mutations_detailed_in(
                            self.file,
                            *callee,
                            args.iter().map(|a| (a.mode, a.value)),
                            self.out,
                        );
                    }
                    Expr::Pipeline {
                        value,
                        mode,
                        target,
                        ..
                    } => match &ast.expr(*target).value {
                        Expr::Call { callee, args } => {
                            let extra = std::iter::once((*mode, *value))
                                .chain(args.iter().map(|a| (a.mode, a.value)));
                            self.checker.collect_call_mutations_detailed_in(
                                self.file, *callee, extra, self.out,
                            );
                        }
                        _ => {
                            self.checker.collect_call_mutations_detailed_in(
                                self.file,
                                *target,
                                std::iter::once((*mode, *value)),
                                self.out,
                            );
                        }
                    },
                    Expr::Closure { .. } | Expr::Meta(_) | Expr::MetaBlock { .. } => {}
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut collector = LoopMutationCollector {
            checker: self,
            file,
            out,
        };
        collector.visit_expr(self.ast(file), expr);
    }

    pub(crate) fn note_array_push(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        val_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        // Exact monotonic +1 length update: preserves all `< len` / `<= len` bounds and advances `len(xs)` by +1!
        // For `Array::push(mut xs, v)` (`val_expr.is_some()`), record McCarthy `Store(xs, old_len, v)` so
        // elements at `< old_len` remain provably unchanged and `xs[old_len] == v`.
        if let Some(coll) = self.resolve_place(env, expr)
            && let Some(ve) = val_expr
        {
            self.invalidate_option_writes(env, expr, cause_span);
            let (dctx, dbm) = env.split_dbm();
            let val_atom = self
                .resolve_place_in(dctx.file, ve)
                .map(Atom::Val)
                .or_else(|| {
                    self.const_int_in_dbm(dctx, dbm, ve).map(|c| {
                        if c == 0 {
                            Atom::Zero
                        } else {
                            Atom::KeyConst(crate::solver::KeyConst::Int(c))
                        }
                    })
                });
            let len_atom = Atom::Len(coll.clone());
            let idx_atom = dbm.exact(&len_atom).map(|c| {
                if c == 0 {
                    Atom::Zero
                } else {
                    Atom::KeyConst(crate::solver::KeyConst::Int(c))
                }
            });
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            if let (Some(ia), Some(va)) = (idx_atom.clone(), val_atom.clone()) {
                dbm.add_store(&coll, ia, va);
            } else {
                dbm.bump_arr_version(&coll);
            }
            let push_val_atom = val_atom.or_else(|| {
                let t = dbm.fresh_temp();
                self.constrain_expr(dctx, dbm, &t, ve);
                Some(t)
            });
            self.invalidate_shared_aliases(env, &coll, false);
            env.flow
                .refinements
                .dbm
                .bump_len_and_update_foralls_on_push(&coll, push_val_atom.as_ref());
            return;
        }
        self.writes_place_preserving_len(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            let len_atom = Atom::Len(coll);
            env.flow
                .refinements
                .dbm
                .assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_eq(t.clone(), len_atom, 1);
                });
        }
    }

    pub(crate) fn note_array_swap(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        i_expr: Option<ExprId>,
        j_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        if let Some(coll) = self.resolve_place(env, coll_expr)
            && let (Some(ie), Some(je)) = (i_expr, j_expr)
        {
            self.invalidate_option_writes(env, coll_expr, cause_span);
            let (dctx, dbm) = env.split_dbm();
            let i_atom = self
                .resolve_place_in(dctx.file, ie)
                .map(Atom::Val)
                .or_else(|| self.key_expr_to_atom(dctx, dbm, ie));
            let j_atom = self
                .resolve_place_in(dctx.file, je)
                .map(Atom::Val)
                .or_else(|| self.key_expr_to_atom(dctx, dbm, je));
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            if let (Some(ia), Some(ja)) = (i_atom, j_atom) {
                dbm.add_swap(&coll, ia, ja);
            } else {
                dbm.bump_arr_version(&coll);
            }
            dbm.on_array_permutation_foralls(&coll);
            self.invalidate_shared_aliases(env, &coll, true);
            return;
        }
        self.writes_place_preserving_len(env, coll_expr, cause_span);
    }

    pub(crate) fn note_array_pop(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) -> bool {
        self.writes_place_preserving_len(env, expr, cause_span);
        let mut proved_nonempty = false;
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            let len_atom = Atom::Len(coll.clone());
            let ge1 = env
                .flow
                .refinements
                .dbm
                .lb(&len_atom)
                .is_some_and(|l| l >= 1);
            proved_nonempty = ge1;
            if !ge1 {
                let (_, pre) = env.flow.refinements.dbm.fresh_pop_pre_len();
                env.flow
                    .refinements
                    .dbm
                    .add_eq(pre.clone(), len_atom.clone(), 0);
                env.flow
                    .refinements
                    .pop_pre_lens
                    .insert(cause_span, (coll, pre));
            }
            env.flow
                .refinements
                .dbm
                .assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_le(Atom::Zero, t.clone(), 0);
                    if ge1 {
                        d.add_eq(t.clone(), len_atom, -1);
                    } else {
                        d.add_le(t.clone(), len_atom, 0);
                    }
                });
        }
        proved_nonempty
    }

    pub(crate) fn note_array_clear(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            env.flow
                .refinements
                .dbm
                .add_eq(Atom::Len(coll), Atom::Zero, 0);
        }
    }

    pub(crate) fn note_map_insert(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        key_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let seed_key = !self.container_key_contains_f64(env, coll_expr);
            let (dctx, dbm) = env.split_dbm();
            let container = Atom::Val(coll.clone());
            let key_atom = key_expr.and_then(|k| self.key_expr_to_atom(dctx, dbm, k));
            let already_in = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_contains(&container, k));
            let already_out = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_not_contains(&container, k));
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll.clone());
            if !already_in {
                dbm.assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_le(Atom::Zero, t.clone(), -1);
                    if already_out {
                        d.add_eq(t.clone(), len_atom, 1);
                    } else {
                        d.add_le(len_atom.clone(), t.clone(), 0);
                        d.add_le(t.clone(), len_atom, 1);
                    }
                });
            }
            dbm.invalidate_container_insert(&container, key_atom.as_ref(), seed_key);
            self.invalidate_shared_aliases(env, &coll, false);
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(crate) fn note_map_remove(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        key_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let seed_absent = !self.container_key_contains_f64(env, coll_expr);
            let (dctx, dbm) = env.split_dbm();
            let container = Atom::Val(coll.clone());
            let key_atom = key_expr.and_then(|k| self.key_expr_to_atom(dctx, dbm, k));
            let already_in = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_contains(&container, k));
            let already_out = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_not_contains(&container, k));
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll.clone());
            if !already_out {
                dbm.assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_le(Atom::Zero, t.clone(), 0);
                    if already_in {
                        d.add_eq(t.clone(), len_atom, -1);
                    } else {
                        d.add_le(t.clone(), len_atom.clone(), 0);
                        d.add_le(len_atom, t.clone(), 1);
                    }
                });
            }
            dbm.invalidate_container_remove(&container, key_atom.as_ref(), seed_absent);
            self.invalidate_shared_aliases(env, &coll, false);
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(crate) fn note_map_pop_entry(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let refs = &mut env.flow.refinements;
            let dbm = &mut refs.dbm;
            let tables = &mut refs.tables;
            let container = Atom::Val(coll.clone());
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll.clone());
            let ge1 = dbm.lb(&len_atom).is_some_and(|l| l >= 1);
            if !ge1 {
                let (_, pre) = dbm.fresh_pop_pre_len();
                dbm.add_eq(pre.clone(), len_atom.clone(), 0);
                std::sync::Arc::make_mut(tables)
                    .pop_pre_lens
                    .insert(cause_span, (coll.clone(), pre));
            }
            dbm.assign_via_temp(len_atom.clone(), |d, t| {
                d.add_le(Atom::Zero, t.clone(), 0);
                if ge1 {
                    d.add_eq(t.clone(), len_atom, -1);
                } else {
                    d.add_le(t.clone(), len_atom, 0);
                }
            });
            dbm.invalidate_container_remove(&container, None, false);
            self.invalidate_shared_aliases(env, &coll, false);
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(crate) fn note_map_clear(&mut self, env: &mut Env, coll_expr: ExprId, cause_span: Span) {
        self.writes_place(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            env.flow
                .refinements
                .dbm
                .invalidate_container_clear(&Atom::Val(coll.clone()));
            env.flow
                .refinements
                .dbm
                .add_eq(Atom::Len(coll), Atom::Zero, 0);
        }
    }

    pub(crate) fn is_length_preserving_callee(&self, id: DefinitionId) -> bool {
        if matches!(
            self.hir.intrinsic(id),
            Some(
                Intrinsic::ArraySwap
                    | Intrinsic::ArrayReverse
                    | Intrinsic::ArraySort
                    | Intrinsic::ArrayWithSplitMut
            )
        ) {
            return true;
        }
        let def = self.hir.definition(id);
        if !self.hir.is_stdlib_file(def.name.span.file) {
            return false;
        }
        match self.hir.primitive_module(id) {
            Some("Array" | "Array::NoGc") => matches!(
                def.name.value.as_str(),
                "sort" | "sort_by" | "reverse" | "pair_mut" | "split_mut"
            ),
            Some("Sys::Buf") => matches!(
                def.name.value.as_str(),
                "set" | "fill" | "copy_from" | "copy_within"
            ),
            Some("Sys::Endian") => def.name.value.starts_with("write_"),
            Some("Sys::Fmt") => def.name.value.starts_with("write_"),
            Some("Sys") => def.name.value == "write_bytes",
            Some("Sys::Io") => def.name.value.starts_with("read_"),
            _ => false,
        }
    }

    pub(crate) fn is_array_clear_callee(&self, id: DefinitionId) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && def.name.value == "clear"
    }

    pub(crate) fn assign_place(
        &mut self,
        env: &mut Env,
        op: &str,
        left: ExprId,
        right: ExprId,
        cause_span: Span,
    ) {
        // 1. Invalidate option narrowings as before.
        self.invalidate_option_writes(env, left, cause_span);
        // 2. Atomic DBM update via `assign_via_temp` (preserving parent `Len` on indexed writes!).
        let (dctx, dbm) = env.split_dbm();
        self.step_assign_in_dbm(dctx, dbm, op, left, right);
        // 3. Re-seed composite lengths, call return proofs & type invariants on `=` assignments!
        if op == "="
            && let Some(place) = self.place(env, left)
        {
            self.seed_place_from_expr(env, &place, right);
            if let Some(rhs_ty) = self
                .types
                .get(&self.ast(env.ctx.file).expr(right).span)
                .cloned()
            {
                self.seed_type_invariants(env, &place, &rhs_ty);
            }
        }
    }

    pub(crate) fn writes_place(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place_inner(env, expr, cause_span, false);
    }

    pub(crate) fn writes_place_preserving_len(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
    ) {
        self.writes_place_inner(env, expr, cause_span, true);
    }

    pub(super) fn is_indexed_subplace_in(
        &self,
        file: lang_source::span::FileId,
        mut expr: ExprId,
    ) -> bool {
        let ast = self.ast(file);
        loop {
            match &ast.expr(expr).value {
                Expr::Index { .. } => return true,
                Expr::Member { base, .. } => expr = *base,
                _ => return false,
            }
        }
    }

    pub(super) fn is_indexed_subplace(&self, env: &Env, expr: ExprId) -> bool {
        self.is_indexed_subplace_in(env.ctx.file, expr)
    }

    pub(super) fn indexed_root_place_in(
        &self,
        file: lang_source::span::FileId,
        mut expr: ExprId,
    ) -> Option<Place> {
        let ast = self.ast(file);
        loop {
            match &ast.expr(expr).value {
                Expr::Index { base, .. } => {
                    if let Some(p) = self.place_in(file, *base) {
                        return Some(p);
                    }
                    expr = *base;
                }
                Expr::Member { base, .. } => expr = *base,
                _ => return self.place_in(file, expr),
            }
        }
    }

    pub(super) fn indexed_root_place(&self, env: &Env, expr: ExprId) -> Option<Place> {
        self.indexed_root_place_in(env.ctx.file, expr)
    }

    pub(super) fn invalidate_place_proofs(&self, env: &mut Env, target: &Place) {
        env.flow.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) | Atom::Len(p) => p.extends(target),
            _ => false,
        });
    }

    pub(super) fn invalidate_option_writes(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
    ) {
        let is_element_write = self.is_indexed_subplace(env, expr);
        if let Some(place) = self.place(env, expr) {
            let mut dropped = Vec::new();
            for (candidate, fact) in &mut env.flow.refinements.options {
                if candidate.root == place.root
                    && candidate.path.iter().zip(&place.path).all(|(a, b)| a == b)
                {
                    if fact.invalidated.is_none() && fact.depth > 0 {
                        dropped.push(self.format_place(candidate));
                    }
                    fact.invalidated = Some((Code::E0310, cause_span));
                }
            }
            for path in dropped {
                self.proofs.narrow_drops.push(NarrowDrop {
                    span: cause_span,
                    path,
                    cause: NarrowDropCause::OverlappingWrite,
                });
            }
        } else if !is_element_write {
            self.invalidate_live(
                env,
                Code::E0310,
                cause_span,
                NarrowDropCause::OverlappingWrite,
            );
        }
    }

    pub(super) fn immutable_value_record_fields(&mut self, env: &Env, ty: &Ty) -> HashSet<String> {
        let mut out = HashSet::new();
        let norm = self.normalize(ty).erased_base();
        let fields = match norm {
            Ty::Record(fields, _) => Some(fields),
            Ty::Adt(adt) if adt.kind == crate::AdtKind::Nominal => self
                .representation(env, &adt)
                .map(|r| self.normalize(&r).erased_base())
                .and_then(|r| match r {
                    Ty::Record(fields, _) => Some(fields),
                    _ => None,
                }),
            _ => None,
        };
        if let Some(fields) = fields {
            for (name, member) in fields {
                if !member.mode.variable
                    && (self.is_value_ty(env, &member.ty) || self.is_let_type_ty(env, &member.ty))
                {
                    out.insert(name);
                }
            }
        }
        out
    }

    pub(super) fn writes_place_inner(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
        preserve_len: bool,
    ) {
        self.invalidate_option_writes(env, expr, cause_span);
        let is_element_write = self.is_indexed_subplace(env, expr);
        if let Some(place) = self.resolve_place(env, expr) {
            let expr_span = self.ast(env.ctx.file).expr(expr).span;
            let preserved_fields = self
                .types
                .get(&expr_span)
                .cloned()
                .map(|ty| self.immutable_value_record_fields(env, &ty))
                .unwrap_or_default();
            let is_preserved_field = |p: &Place| -> bool {
                !preserved_fields.is_empty()
                    && p.root == place.root
                    && p.path.len() == place.path.len() + 1
                    && p.path.starts_with(&place.path)
                    && matches!(p.path.last(), Some(crate::solver::PathStep::Field(name)) if preserved_fields.contains(name.as_str()))
            };
            // Soundness fix: ALWAYS invalidate `Len(place.*)` when `!preserve_len`, even when
            // `place` is an indexed sub-collection `xs.0` (since `p.extends(&place)` preserves
            // parent `xs`'s length while wiping `xs.0` and `xs.0.*`!).
            // Immutable value-typed record fields (`!var` & value type, e.g. `Cursor.data: bytes`)
            // cannot change through in-place `mut` mutation of the enclosing record.
            env.flow.refinements.dbm.forget_matching(|a| match a {
                Atom::Val(p) => p.extends(&place) && !is_preserved_field(p),
                Atom::Len(p) => !preserve_len && p.extends(&place) && !is_preserved_field(p),
                _ => false,
            });
            self.invalidate_shared_aliases(env, &place, preserve_len);
        } else if is_element_write {
            if let Some(root) = self.indexed_root_place(env, expr) {
                env.flow.refinements.dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == root.root
                            && p.path.len() > root.path.len()
                            && p.path.starts_with(&root.path)
                    }
                    _ => false,
                });
                env.flow
                    .refinements
                    .dbm
                    .on_array_store_foralls(&root, None, None);
                env.flow.refinements.dbm.bump_arr_version(&root);
            }
        } else {
            self.invalidate_live_proofs(env);
        }
    }

    pub(super) fn invalidate_shared_aliases(
        &self,
        env: &mut Env,
        target: &Place,
        preserve_len: bool,
    ) {
        if !self.locals.shared_live.contains(&target.root) {
            return;
        }
        let mut protected = Vec::new();
        let via_params = env.fn_ctx.via_param_defs.clone();
        env.flow.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) => {
                p.root != target.root
                    && self.locals.live.contains(&p.root)
                    && !(p.path.is_empty() && self.locals.confined_locals.contains(&p.root))
            }
            Atom::Len(p) => {
                if !preserve_len
                    && p.root != target.root
                    && p.path.is_empty()
                    && via_params.contains(&p.root)
                {
                    protected.push(p.root);
                    return false;
                }
                !preserve_len
                    && p.root != target.root
                    && self.locals.live.contains(&p.root)
                    && !(p.path.is_empty() && self.locals.confined_locals.contains(&p.root))
            }
            _ => false,
        });
        env.flow.refinements.protected_via_lens.extend(protected);
    }

    fn readonly_nominal_rep(&self, adt: &crate::Adt) -> Option<Ty> {
        if !adt.arguments.is_empty() {
            if self.adts.dependent_adts.contains(&adt.definition) {
                let norm_args = self.finalize_generic_values(&adt.arguments);
                if let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
                    && let Some((_, rep)) = entries.iter().find(|(a, _)| *a == norm_args)
                {
                    return Some(rep.clone());
                }
            }
            return None;
        }
        self.adts.nominal_layouts.get(&adt.definition).cloned()
    }

    fn is_readonly_let_type(&self, adt: &crate::Adt) -> bool {
        let def = self.hir.definition(adt.definition);
        if let Some(stmt) = def.stmt
            && let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind
        {
            return decl.is_let;
        }
        false
    }

    /// Walks `place.path` from `place.root`'s declared type and returns the leaf type iff
    /// every traversed edge is exclusively owned (no `ref`, `^mut`, `via`, generic param,
    /// callable, or opaque/sealed nominal crossing). Used to guard `Atom::Len(p)` and
    /// `options` tag preservation across effect calls.
    pub(crate) fn place_spine_exclusive_leaf(&self, place: &Place) -> Option<Ty> {
        let mut cur = self.normalize(self.bindings.get(&place.root)?);
        for step in &place.path {
            cur = cur.erased_base();
            match step {
                PathStep::Field(sym) => {
                    let fields = match &cur {
                        Ty::Record(fields, _) => fields.clone(),
                        Ty::Adt(adt) => {
                            let rep = self.readonly_nominal_rep(adt)?.erased_base();
                            match rep {
                                Ty::Record(fields, _) => fields,
                                _ => return None,
                            }
                        }
                        _ => return None,
                    };
                    let member = fields.get(sym.as_str())?;
                    if matches!(member.mode.mode, Mode::Ref | Mode::Shared | Mode::Via) {
                        return None;
                    }
                    cur = self.normalize(&member.ty);
                }
                PathStep::Tuple(idx) => {
                    let items = match &cur {
                        Ty::Tuple(items) => items.clone(),
                        Ty::Adt(adt) => {
                            let rep = self.readonly_nominal_rep(adt)?.erased_base();
                            match rep {
                                Ty::Tuple(items) => items,
                                _ => return None,
                            }
                        }
                        _ => return None,
                    };
                    let member = items.get(*idx)?;
                    if matches!(member.mode.mode, Mode::Ref | Mode::Shared | Mode::Via) {
                        return None;
                    }
                    cur = self.normalize(&member.ty);
                }
                PathStep::Index(_) => match &cur {
                    Ty::Array(elem) => {
                        if matches!(elem.mode.mode, Mode::Ref | Mode::Shared | Mode::Via) {
                            return None;
                        }
                        cur = self.normalize(&elem.ty);
                    }
                    Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition) => {
                        if let Some(crate::GenericValue::Type(elem_ty)) = adt.arguments.first() {
                            cur = self.normalize(elem_ty);
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                },
                PathStep::Key(_) => match &cur {
                    Ty::Map(_, val) => {
                        if matches!(val.mode.mode, Mode::Ref | Mode::Shared | Mode::Via) {
                            return None;
                        }
                        cur = self.normalize(&val.ty);
                    }
                    _ => return None,
                },
                PathStep::Inner => {
                    if let Some(inner) = cur.as_option(self.hir) {
                        cur = self.normalize(inner);
                    } else if let Some((ok, _)) = cur.as_result(self.hir) {
                        cur = self.normalize(ok);
                    } else if let Ty::Adt(adt) = &cur {
                        cur = self.normalize(&self.readonly_nominal_rep(adt)?);
                    } else {
                        return None;
                    }
                }
                PathStep::TupleCall => return None,
            }
        }
        let leaf = cur.erased_base();
        if matches!(
            leaf,
            Ty::Infer(_) | Ty::Unknown | Ty::Callable(_) | Ty::Projection(..)
        ) {
            return None;
        }
        Some(leaf)
    }

    fn ty_subtree_is_exclusive_rec(&self, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
        let norm = self.normalize(ty).erased_base();
        match norm {
            Ty::Unit | Ty::Bool | Ty::Int | Ty::F32 | Ty::F64 | Ty::Str | Ty::Bytes | Ty::Never => {
                true
            }
            Ty::Tuple(items) => items.iter().all(|m| {
                !matches!(m.mode.mode, Mode::Ref | Mode::Shared | Mode::Via)
                    && self.ty_subtree_is_exclusive_rec(&m.ty, seen)
            }),
            Ty::Record(fields, _) => fields.values().all(|m| {
                !matches!(m.mode.mode, Mode::Ref | Mode::Shared | Mode::Via)
                    && self.ty_subtree_is_exclusive_rec(&m.ty, seen)
            }),
            Ty::Array(item) => {
                !matches!(item.mode.mode, Mode::Ref | Mode::Shared | Mode::Via)
                    && self.ty_subtree_is_exclusive_rec(&item.ty, seen)
            }
            Ty::Map(k, v) => {
                !matches!(v.mode.mode, Mode::Ref | Mode::Shared | Mode::Via)
                    && self.ty_subtree_is_exclusive_rec(&k, seen)
                    && self.ty_subtree_is_exclusive_rec(&v.ty, seen)
            }
            Ty::Adt(adt) => {
                if let Some(inner) = Ty::Adt(adt.clone()).as_option(self.hir) {
                    return self.ty_subtree_is_exclusive_rec(inner, seen);
                }
                if let Some((ok, err)) = Ty::Adt(adt.clone()).as_result(self.hir) {
                    return self.ty_subtree_is_exclusive_rec(ok, seen)
                        && self.ty_subtree_is_exclusive_rec(err, seen);
                }
                if let Some(elem) = Ty::Adt(adt.clone()).as_set(self.hir) {
                    return self.ty_subtree_is_exclusive_rec(elem, seen);
                }
                if self.hir.is_sys_buffer(adt.definition) {
                    return adt.arguments.first().is_some_and(|arg| match arg {
                        crate::GenericValue::Type(t) => self.ty_subtree_is_exclusive_rec(t, seen),
                        _ => false,
                    });
                }
                if self.is_readonly_let_type(&adt) {
                    return true;
                }
                if !seen.insert(adt.definition) {
                    return false;
                }
                let ok = if let Some(rep) = self.readonly_nominal_rep(&adt) {
                    self.ty_subtree_is_exclusive_rec(&rep, seen)
                } else if adt.arguments.is_empty()
                    && let Some(variants) = self.adts.sum_variant_payloads.get(&adt.definition)
                {
                    variants
                        .values()
                        .all(|ps| ps.iter().all(|p| self.ty_subtree_is_exclusive_rec(p, seen)))
                } else {
                    false
                };
                seen.remove(&adt.definition);
                ok
            }
            _ => false,
        }
    }

    pub(crate) fn place_spine_is_exclusive(&self, place: &Place) -> bool {
        self.place_spine_exclusive_leaf(place).is_some()
    }

    pub(crate) fn place_subtree_is_exclusive(&self, place: &Place) -> bool {
        let Some(leaf) = self.place_spine_exclusive_leaf(place) else {
            return false;
        };
        self.ty_subtree_is_exclusive_rec(&leaf, &mut HashSet::new())
    }

    pub(crate) fn is_effect_preserved_root(
        &self,
        root: DefinitionId,
        current_mut_params: &HashSet<DefinitionId>,
        current_ref_params: &HashSet<DefinitionId>,
        allow_exclusive_params: bool,
        excluded_roots: &HashSet<DefinitionId>,
    ) -> bool {
        if excluded_roots.contains(&root)
            || self.locals.shared_escaped_locals.contains(&root)
            || self.locals.shared_live.contains(&root)
        {
            return false;
        }
        self.locals.confined_locals.contains(&root)
            || (allow_exclusive_params
                && (current_mut_params.contains(&root) || current_ref_params.contains(&root)))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn invalidate_live_effect_call(
        &mut self,
        env: &mut Env,
        code: Code,
        cause_span: Span,
        cause: NarrowDropCause,
        allow_exclusive_params: bool,
        excluded_roots: &HashSet<DefinitionId>,
        preserved_len_places: &HashSet<Place>,
    ) {
        let current_mut_params = env.fn_ctx.current_mut_params.clone();
        let current_ref_params = env.fn_ctx.current_ref_params.clone();
        let via_params = env.fn_ctx.via_param_defs.clone();
        let mut dropped = Vec::new();
        for (place, fact) in &mut env.flow.refinements.options {
            if self.locals.live.contains(&place.root) && fact.invalidated.is_none() {
                let preserved = self.is_effect_preserved_root(
                    place.root,
                    &current_mut_params,
                    &current_ref_params,
                    allow_exclusive_params,
                    excluded_roots,
                ) && self.place_spine_is_exclusive(place);
                if !preserved {
                    if fact.depth > 0 {
                        dropped.push(self.format_place(place));
                    }
                    fact.invalidated = Some((code, cause_span));
                }
            }
        }
        for path in dropped {
            self.proofs.narrow_drops.push(NarrowDrop {
                span: cause_span,
                path,
                cause,
            });
        }
        let mut protected = Vec::new();
        env.flow.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) => {
                if !self.locals.live.contains(&p.root) {
                    return false;
                }
                let preserved = self.is_effect_preserved_root(
                    p.root,
                    &current_mut_params,
                    &current_ref_params,
                    allow_exclusive_params,
                    excluded_roots,
                ) && self.place_subtree_is_exclusive(p);
                !preserved
            }
            Atom::Len(p) => {
                if preserved_len_places.contains(p) {
                    return false;
                }
                if p.path.is_empty()
                    && via_params.contains(&p.root)
                    && !excluded_roots.contains(&p.root)
                {
                    protected.push(p.root);
                    return false;
                }
                if !self.locals.live.contains(&p.root) {
                    return false;
                }
                let preserved = self.is_effect_preserved_root(
                    p.root,
                    &current_mut_params,
                    &current_ref_params,
                    allow_exclusive_params,
                    excluded_roots,
                ) && self.place_spine_is_exclusive(p);
                !preserved
            }
            _ => false,
        });
        env.flow.refinements.protected_via_lens.extend(protected);
    }

    pub(crate) fn invalidate_live_proofs(&self, env: &mut Env) {
        let mut protected = Vec::new();
        let via_params = env.fn_ctx.via_param_defs.clone();
        env.flow.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) => {
                self.locals.live.contains(&p.root)
                    && !(p.path.is_empty() && self.locals.confined_locals.contains(&p.root))
            }
            Atom::Len(p) => {
                if p.path.is_empty() && via_params.contains(&p.root) {
                    protected.push(p.root);
                    return false;
                }
                self.locals.live.contains(&p.root)
                    && !(p.path.is_empty() && self.locals.confined_locals.contains(&p.root))
            }
            _ => false,
        });
        env.flow.refinements.protected_via_lens.extend(protected);
    }

    pub(crate) fn invalidate_live(
        &mut self,
        env: &mut Env,
        code: Code,
        cause_span: Span,
        cause: NarrowDropCause,
    ) {
        let mut dropped = Vec::new();
        for (place, fact) in &mut env.flow.refinements.options {
            if self.locals.live.contains(&place.root) && fact.invalidated.is_none() {
                if fact.depth > 0 {
                    dropped.push(self.format_place(place));
                }
                fact.invalidated = Some((code, cause_span));
            }
        }
        for path in dropped {
            self.proofs.narrow_drops.push(NarrowDrop {
                span: cause_span,
                path,
                cause,
            });
        }
        self.invalidate_live_proofs(env);
    }

    pub(super) fn format_place(&self, place: &Place) -> String {
        place.format_with(&self.hir.definition(place.root).name.value)
    }

    pub(crate) fn merge_refinements(&self, a: &Env, b: &Env, a_ty: &Ty, b_ty: &Ty) -> Refinements {
        if a_ty == &Ty::Never {
            return b.flow.refinements.clone();
        }
        if b_ty == &Ty::Never {
            return a.flow.refinements.clone();
        }
        self.merge_refinement_states(&a.flow.refinements, &b.flow.refinements)
    }

    pub(crate) fn merge_refinement_states(&self, a: &Refinements, b: &Refinements) -> Refinements {
        let dbm = CowDbm::join(&a.dbm, &b.dbm);
        if std::sync::Arc::ptr_eq(&a.tables, &b.tables)
            && a.tables.call_proofs.is_empty()
            && a.tables.pop_pre_lens.is_empty()
            && !a.dbm.unsat
            && !b.dbm.unsat
        {
            return Refinements {
                dbm,
                tables: std::sync::Arc::clone(&a.tables),
            };
        }
        let mut options = HashMap::new();
        for (place, first) in &a.options {
            if let Some(second) = b.options.get(place) {
                let depth = first.depth.min(second.depth);
                let is_none = first.is_none && second.is_none;
                let invalidated = first.invalidated.or(second.invalidated);
                options.insert(
                    place.clone(),
                    Fact {
                        depth,
                        is_none,
                        invalidated,
                    },
                );
            }
        }
        let mut unpacked = HashSet::new();
        if !a.dbm.unsat {
            unpacked.extend(a.unpacked.iter().cloned());
        }
        if !b.dbm.unsat {
            unpacked.extend(b.unpacked.iter().cloned());
        }
        let mut protected_via_lens = HashSet::new();
        if !a.dbm.unsat {
            protected_via_lens.extend(a.protected_via_lens.iter().copied());
        }
        if !b.dbm.unsat {
            protected_via_lens.extend(b.protected_via_lens.iter().copied());
        }
        Refinements::from_parts(
            dbm,
            super::RefinementTables {
                options,
                call_proofs: HashMap::new(),
                pop_pre_lens: HashMap::new(),
                unpacked,
                protected_via_lens,
            },
        )
    }
}
