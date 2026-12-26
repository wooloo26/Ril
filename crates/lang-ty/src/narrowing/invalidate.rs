use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Expr, ExprId, Mode, StmtId, StmtKind};

use crate::{
    NarrowDrop, NarrowDropCause, Ty,
    check::{Checker, Env},
    solver::{Atom, Place},
};

use super::{CowDbm, Fact, Refinements};

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // Write, Call & Live Invalidation + Branch Merge
    // -------------------------------------------------------------------------

    pub(crate) fn invalidate_loop_mutations(&mut self, env: &mut Env, body: ExprId) {
        env.flow.refinements.dbm =
            CowDbm::from(self.loop_fallback_dbm(env, &env.flow.refinements.dbm, body));
    }

    pub(super) fn collect_call_mutations_in(
        &self,
        file: lang_source::span::FileId,
        callee: ExprId,
        args: impl Iterator<Item = (Mode, ExprId)>,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(file);
        let args: Vec<(Mode, ExprId)> = args.collect();
        let callee_id = match &ast.expr(callee).value {
            Expr::Path(path) => self.resolve(path.span),
            _ => None,
        };
        let length_preserving = callee_id.is_some_and(|id| self.is_length_preserving_callee(id));
        let callee_sig = callee_id.and_then(|id| self.callables.get(&id));
        if !length_preserving {
            for (arg_idx, &(mode, value)) in args.iter().enumerate() {
                let param_preserves_len = mode == Mode::Mut
                    && callee_sig
                        .and_then(|sig| sig.parameters.get(arg_idx))
                        .is_some_and(|p| Self::is_exact_array_len_refinement(&p.ty));
                if matches!(mode, Mode::Mut | Mode::Shared) && !param_preserves_len {
                    if let Some(id) = self.resolve_local_in(file, value) {
                        resized_colls.insert(id);
                        if self.locals.shared_live.contains(&id) {
                            *has_open = true;
                        }
                    }
                    if mode == Mode::Shared {
                        *has_open = true;
                    }
                }
            }
        }
        let is_known_safe = match &ast.expr(callee).value {
            Expr::Path(path) => self.resolve(path.span).is_some_and(|id| {
                self.hir.operation_effect(id).is_none()
                    && (matches!(
                        self.hir.definition(id).kind,
                        lang_hir::DefinitionKind::Variant(_) | lang_hir::DefinitionKind::Type
                    ) || self.hir.intrinsic(id).is_some()
                        || self.callables.get(&id).is_some_and(|sig| {
                            !sig.open_effects
                                && !sig.direct_open_effects
                                && !sig.has_open_effect_or_state_param()
                                && sig.effect_vars.is_empty()
                                && !sig.open_state
                                && sig.effects.iter().all(|e| e == "io")
                                && sig.state.is_empty()
                        }))
            }),
            _ => false,
        };
        if !is_known_safe && !length_preserving {
            *has_open = true;
        }
        self.collect_loop_mutations_in(file, callee, mutated_vars, resized_colls, has_open);
        for &(_, value) in &args {
            self.collect_loop_mutations_in(file, value, mutated_vars, resized_colls, has_open);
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
        use lang_syntax::visit::{AstVisitor, WithExprMode, walk_expr, walk_stmt};

        struct LoopMutationCollector<'a> {
            checker: &'a Checker<'a>,
            file: lang_source::span::FileId,
            mutated_vars: &'a mut HashSet<DefinitionId>,
            resized_colls: &'a mut HashSet<DefinitionId>,
            has_open: &'a mut bool,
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
                                    self.mutated_vars.insert(p.root);
                                    self.resized_colls.insert(p.root);
                                } else {
                                    *self.has_open = true;
                                }
                            } else if let Some(p) = self.checker.place_in(self.file, *left) {
                                self.mutated_vars.insert(p.root);
                                if !self.checker.is_indexed_subplace_in(self.file, *left) {
                                    self.resized_colls.insert(p.root);
                                }
                            } else if !self.checker.is_indexed_subplace_in(self.file, *left) {
                                *self.has_open = true;
                            }
                        }
                        self.visit_expr(ast, *left);
                        self.visit_expr(ast, *right);
                    }
                    Expr::Call { callee, args } => {
                        self.checker.collect_call_mutations_in(
                            self.file,
                            *callee,
                            args.iter().map(|a| (a.mode, a.value)),
                            self.mutated_vars,
                            self.resized_colls,
                            self.has_open,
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
                            self.checker.collect_call_mutations_in(
                                self.file,
                                *callee,
                                extra,
                                self.mutated_vars,
                                self.resized_colls,
                                self.has_open,
                            );
                        }
                        _ => {
                            self.checker.collect_call_mutations_in(
                                self.file,
                                *target,
                                std::iter::once((*mode, *value)),
                                self.mutated_vars,
                                self.resized_colls,
                                self.has_open,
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
            mutated_vars,
            resized_colls,
            has_open,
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
            Some(Intrinsic::ArraySwap | Intrinsic::ArrayReverse | Intrinsic::ArraySort)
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
                "sort" | "sort_by" | "reverse" | "with_pair_mut"
            ),
            Some("Sys::Buf") => matches!(
                def.name.value.as_str(),
                "set" | "fill" | "copy_from" | "copy_within"
            ),
            Some("Sys::Endian") => def.name.value.starts_with("write_"),
            Some("Sys::Fmt") => def.name.value.starts_with("write_"),
            Some("Sys::Layout") => def.name.value.starts_with("write_"),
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
