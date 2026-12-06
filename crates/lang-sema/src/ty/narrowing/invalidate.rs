use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Condition, Expr, ExprId, Mode, StmtId, StmtKind};

use crate::ty::{
    NarrowDrop, NarrowDropCause, Ty,
    check::{Checker, Env},
    dbm::{Atom, Dbm, Place},
};

use super::{Fact, Refinements};

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // Write, Call & Live Invalidation + Branch Merge
    // -------------------------------------------------------------------------

    pub(in crate::ty) fn invalidate_loop_mutations(&self, env: &mut Env, body: ExprId) {
        env.refinements.dbm = self.loop_fallback_dbm(env, &env.refinements.dbm, body);
    }

    pub(in crate::ty) fn collect_condition_mutations(
        &self,
        env: &Env,
        condition: &Condition,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e)
                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                    self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
                }
            }
        }
    }

    pub(super) fn collect_call_mutations(
        &self,
        env: &Env,
        callee: ExprId,
        args: impl Iterator<Item = (Mode, ExprId)>,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(env.file);
        let args: Vec<(Mode, ExprId)> = args.collect();
        let length_preserving = match &ast.expr(callee).value {
            Expr::Path(path) => self
                .resolve(path.span)
                .is_some_and(|id| self.is_length_preserving_callee(id)),
            _ => false,
        };
        if !length_preserving {
            for &(mode, value) in &args {
                if matches!(mode, Mode::Mut | Mode::Shared) {
                    if let Some(id) = self.resolve_local(env, value) {
                        resized_colls.insert(id);
                        if self.shared_live.contains(&id) {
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
                    ) || self
                        .hir
                        .intrinsic(id)
                        .is_some_and(|intr| !matches!(intr, lang_hir::Intrinsic::Derive))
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
        self.collect_loop_mutations(env, callee, mutated_vars, resized_colls, has_open);
        for &(_, value) in &args {
            self.collect_loop_mutations(env, value, mutated_vars, resized_colls, has_open);
        }
    }

    pub(in crate::ty) fn collect_loop_mutations(
        &self,
        env: &Env,
        expr: ExprId,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Binary { op, left, right } => {
                if matches!(
                    op.value.as_str(),
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                ) {
                    if op.value == "="
                        && let Some((base, _)) = self.is_map_indexed_write(env, *left)
                    {
                        if let Some(p) = self.resolve_place(env, base) {
                            mutated_vars.insert(p.root);
                            resized_colls.insert(p.root);
                        } else {
                            *has_open = true;
                        }
                    } else if let Some(p) = self.place(env, *left) {
                        mutated_vars.insert(p.root);
                        if !self.is_indexed_subplace(env, *left) {
                            resized_colls.insert(p.root);
                        }
                    } else if !self.is_indexed_subplace(env, *left) {
                        *has_open = true;
                    }
                }
                self.collect_loop_mutations(env, *left, mutated_vars, resized_colls, has_open);
                self.collect_loop_mutations(env, *right, mutated_vars, resized_colls, has_open);
            }
            Expr::Call { callee, args } => {
                self.collect_call_mutations(
                    env,
                    *callee,
                    args.iter().map(|a| (a.mode, a.value)),
                    mutated_vars,
                    resized_colls,
                    has_open,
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
                    self.collect_call_mutations(
                        env,
                        *callee,
                        extra,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
                _ => {
                    self.collect_call_mutations(
                        env,
                        *target,
                        std::iter::once((*mode, *value)),
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            },
            Expr::Block { statements, .. } => {
                for &stmt in statements {
                    let is_with_expr =
                        matches!(ast.stmt(stmt).value.kind, StmtKind::WithExpr { .. });
                    self.collect_stmt_mutations(env, stmt, mutated_vars, resized_colls, has_open);
                    if is_with_expr {
                        break;
                    }
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.collect_condition_mutations(
                    env,
                    condition,
                    mutated_vars,
                    resized_colls,
                    has_open,
                );
                self.collect_loop_mutations(env, *yes, mutated_vars, resized_colls, has_open);
                if let Some(no) = no {
                    self.collect_loop_mutations(env, *no, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::RecurLoop {
                inits,
                spec,
                body,
                exit,
            } => {
                for init in inits {
                    self.collect_loop_mutations(
                        env,
                        init.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
                for &h in &spec.helpers {
                    self.collect_stmt_mutations(env, h, mutated_vars, resized_colls, has_open);
                }
                self.collect_loop_mutations(env, *body, mutated_vars, resized_colls, has_open);
                if let Some(exit) = exit {
                    self.collect_loop_mutations(env, *exit, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    self.collect_loop_mutations(
                        env,
                        arg.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            }
            Expr::Match { value, arms, .. } => {
                self.collect_loop_mutations(env, *value, mutated_vars, resized_colls, has_open);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.collect_condition_mutations(
                            env,
                            g,
                            mutated_vars,
                            resized_colls,
                            has_open,
                        );
                    }
                    self.collect_loop_mutations(
                        env,
                        arm.body,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b) => {
                            self.collect_loop_mutations(
                                env,
                                *b,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.collect_condition_mutations(
                                env,
                                condition,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                            self.collect_loop_mutations(
                                env,
                                *body,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                    }
                }
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Member { base: value, .. }
            | Expr::Transfer {
                value: Some(value), ..
            } => {
                self.collect_loop_mutations(env, *value, mutated_vars, resized_colls, has_open);
            }
            Expr::Index { base, index, .. } => {
                self.collect_loop_mutations(env, *base, mutated_vars, resized_colls, has_open);
                self.collect_loop_mutations(env, *index, mutated_vars, resized_colls, has_open);
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.collect_loop_mutations(env, *s, mutated_vars, resized_colls, has_open);
                }
                if let Some(e) = end {
                    self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::In { value, target, .. } => {
                self.collect_loop_mutations(env, *value, mutated_vars, resized_colls, has_open);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.collect_loop_mutations(
                                env,
                                *s,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                        if let Some(e) = end {
                            self.collect_loop_mutations(
                                env,
                                *e,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => {
                        self.collect_loop_mutations(env, *t, mutated_vars, resized_colls, has_open);
                    }
                }
            }
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                for h in handlers {
                    self.collect_loop_mutations(
                        env,
                        h.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
                for &stmt in statements {
                    self.collect_stmt_mutations(env, stmt, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &item in items {
                    self.collect_loop_mutations(env, item, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    self.collect_loop_mutations(
                        env,
                        arg.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            }
            Expr::Record { fields, .. } => {
                for f in fields {
                    if let Some(v) = f.value {
                        self.collect_loop_mutations(env, v, mutated_vars, resized_colls, has_open);
                    }
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.collect_loop_mutations(env, k, mutated_vars, resized_colls, has_open);
                    self.collect_loop_mutations(env, v, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let lang_syntax::syntax::StringPart::Interpolation(e) = part {
                        self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn collect_stmt_mutations(
        &self,
        env: &Env,
        stmt: StmtId,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(env.file);
        match &ast.stmt(stmt).value.kind {
            StmtKind::Expr(e) | StmtKind::Defer(e) => {
                self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
            }
            StmtKind::Binding {
                value, fallback, ..
            } => {
                if let Some(v) = value {
                    self.collect_loop_mutations(env, *v, mutated_vars, resized_colls, has_open);
                }
                if let Some(f) = fallback {
                    self.collect_loop_mutations(env, *f, mutated_vars, resized_colls, has_open);
                }
            }
            StmtKind::With(h) => {
                self.collect_loop_mutations(env, h.value, mutated_vars, resized_colls, has_open);
            }
            StmtKind::WithExpr { desugared, .. } => {
                self.collect_loop_mutations(env, *desugared, mutated_vars, resized_colls, has_open);
            }
            _ => {}
        }
    }

    pub(in crate::ty) fn note_array_push(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        // Exact monotonic +1 length update: preserves all `< len` / `<= len` bounds and advances `len(xs)` by +1!
        self.writes_place_preserving_len(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            let len_atom = Atom::Len(coll);
            env.refinements
                .dbm
                .assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_eq(t.clone(), len_atom, 1);
                });
        }
    }

    pub(in crate::ty) fn note_array_pop(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place_preserving_len(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            let len_atom = Atom::Len(coll.clone());
            let ge1 = env.refinements.dbm.lb(&len_atom).is_some_and(|l| l >= 1);
            if !ge1 {
                let (_, pre) = env.refinements.dbm.fresh_pop_pre_len();
                env.refinements.dbm.add_eq(pre.clone(), len_atom.clone(), 0);
                env.refinements.pop_pre_lens.insert(cause_span, (coll, pre));
            }
            env.refinements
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
    }

    pub(in crate::ty) fn note_array_clear(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
    ) {
        self.writes_place(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            env.refinements.dbm.add_eq(Atom::Len(coll), Atom::Zero, 0);
        }
    }

    pub(in crate::ty) fn note_map_insert(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        key_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let container = Atom::Val(coll.clone());
            let key_atom = key_expr.and_then(|k| self.key_expr_to_atom(env, &mut dbm, k));
            let already_in = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_contains(&container, k));
            let already_out = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_not_contains(&container, k));
            let seed_key = !self.container_key_contains_f64(env, coll_expr);
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll);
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
            env.refinements.dbm = dbm;
            if let Some(coll) = self.resolve_place(env, coll_expr) {
                self.invalidate_shared_aliases(env, &coll, false);
            }
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(in crate::ty) fn note_map_remove(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        key_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let container = Atom::Val(coll.clone());
            let key_atom = key_expr.and_then(|k| self.key_expr_to_atom(env, &mut dbm, k));
            let already_in = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_contains(&container, k));
            let already_out = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_not_contains(&container, k));
            let seed_absent = !self.container_key_contains_f64(env, coll_expr);
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll);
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
            env.refinements.dbm = dbm;
            if let Some(coll) = self.resolve_place(env, coll_expr) {
                self.invalidate_shared_aliases(env, &coll, false);
            }
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(in crate::ty) fn note_map_pop_entry(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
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
                env.refinements.pop_pre_lens.insert(cause_span, (coll, pre));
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
            env.refinements.dbm = dbm;
            if let Some(coll) = self.resolve_place(env, coll_expr) {
                self.invalidate_shared_aliases(env, &coll, false);
            }
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(in crate::ty) fn note_map_clear(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        cause_span: Span,
    ) {
        self.writes_place(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            env.refinements
                .dbm
                .invalidate_container_clear(&Atom::Val(coll.clone()));
            env.refinements.dbm.add_eq(Atom::Len(coll), Atom::Zero, 0);
        }
    }

    pub(in crate::ty) fn is_length_preserving_callee(&self, id: DefinitionId) -> bool {
        if matches!(self.hir.intrinsic(id), Some(Intrinsic::ArraySwap)) {
            return true;
        }
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && matches!(def.name.value.as_str(), "sort" | "sort_by" | "reverse")
    }

    pub(in crate::ty) fn is_array_clear_callee(&self, id: DefinitionId) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && def.name.value == "clear"
    }

    pub(in crate::ty) fn assign_place(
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
        let mut dbm = std::mem::take(&mut env.refinements.dbm);
        self.step_assign_in_dbm(env, &mut dbm, op, left, right);
        env.refinements.dbm = dbm;
        // 3. Re-seed composite lengths, call return proofs & type invariants on `=` assignments!
        if op == "="
            && let Some(place) = self.place(env, left)
        {
            self.seed_place_from_expr(env, &place, right);
            if let Some(rhs_ty) = self
                .types
                .get(&self.ast(env.file).expr(right).span)
                .cloned()
            {
                self.seed_type_invariants(env, &place, &rhs_ty);
            }
        }
    }

    pub(in crate::ty) fn writes_place(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place_inner(env, expr, cause_span, false);
    }

    pub(in crate::ty) fn writes_place_preserving_len(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
    ) {
        self.writes_place_inner(env, expr, cause_span, true);
    }

    pub(super) fn is_indexed_subplace(&self, env: &Env, mut expr: ExprId) -> bool {
        let ast = self.ast(env.file);
        loop {
            match &ast.expr(expr).value {
                Expr::Index { .. } => return true,
                Expr::Member { base, .. } => expr = *base,
                _ => return false,
            }
        }
    }

    pub(super) fn indexed_root_place(&self, env: &Env, mut expr: ExprId) -> Option<Place> {
        let ast = self.ast(env.file);
        loop {
            match &ast.expr(expr).value {
                Expr::Index { base, .. } => {
                    if let Some(p) = self.place(env, *base) {
                        return Some(p);
                    }
                    expr = *base;
                }
                Expr::Member { base, .. } => expr = *base,
                _ => return self.place(env, expr),
            }
        }
    }

    pub(super) fn invalidate_place_proofs(&self, env: &mut Env, target: &Place) {
        env.refinements.dbm.forget_matching(|a| match a {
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
            for (candidate, fact) in &mut env.refinements.options {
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
                self.narrow_drops.push(NarrowDrop {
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
            // Soundness fix: ALWAYS invalidate `Len(place.*)` when `!preserve_len`, even when
            // `place` is an indexed sub-collection `xs.0` (since `p.extends(&place)` preserves
            // parent `xs`'s length while wiping `xs.0` and `xs.0.*`!).
            env.refinements.dbm.forget_matching(|a| match a {
                Atom::Val(p) => p.extends(&place),
                Atom::Len(p) => !preserve_len && p.extends(&place),
                _ => false,
            });
            self.invalidate_shared_aliases(env, &place, preserve_len);
        } else if is_element_write {
            if let Some(root) = self.indexed_root_place(env, expr) {
                env.refinements.dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == root.root
                            && p.path.len() > root.path.len()
                            && p.path.starts_with(&root.path)
                    }
                    _ => false,
                });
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
        if !self.shared_live.contains(&target.root) {
            return;
        }
        env.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) => {
                p.root != target.root
                    && self.live.contains(&p.root)
                    && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
            }
            Atom::Len(p) => {
                !preserve_len
                    && p.root != target.root
                    && self.live.contains(&p.root)
                    && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
            }
            _ => false,
        });
    }

    pub(in crate::ty) fn invalidate_live_proofs(&self, env: &mut Env) {
        env.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) | Atom::Len(p) => {
                self.live.contains(&p.root)
                    && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
            }
            _ => false,
        });
    }

    pub(in crate::ty) fn invalidate_live(
        &mut self,
        env: &mut Env,
        code: Code,
        cause_span: Span,
        cause: NarrowDropCause,
    ) {
        let mut dropped = Vec::new();
        for (place, fact) in &mut env.refinements.options {
            if self.live.contains(&place.root) && fact.invalidated.is_none() {
                if fact.depth > 0 {
                    dropped.push(self.format_place(place));
                }
                fact.invalidated = Some((code, cause_span));
            }
        }
        for path in dropped {
            self.narrow_drops.push(NarrowDrop {
                span: cause_span,
                path,
                cause,
            });
        }
        self.invalidate_live_proofs(env);
    }

    pub(super) fn format_place(&self, place: &Place) -> String {
        let mut out = self.hir.definition(place.root).name.value.clone();
        for seg in &place.path {
            out.push('.');
            out.push_str(seg);
        }
        out
    }

    pub(in crate::ty) fn merge_refinements(
        &self,
        a: &Env,
        b: &Env,
        a_ty: &Ty,
        b_ty: &Ty,
    ) -> Refinements {
        if a_ty == &Ty::Never {
            return b.refinements.clone();
        }
        if b_ty == &Ty::Never {
            return a.refinements.clone();
        }
        self.merge_refinement_states(&a.refinements, &b.refinements)
    }

    pub(in crate::ty) fn merge_refinement_states(
        &self,
        a: &Refinements,
        b: &Refinements,
    ) -> Refinements {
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
        let dbm = Dbm::join(&a.dbm, &b.dbm);
        Refinements {
            options,
            dbm,
            call_proofs: HashMap::new(),
            pop_pre_lens: HashMap::new(),
        }
    }
}
