use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind};

use crate::{Ty, check::Checker};

impl Checker<'_> {
    pub(super) fn is_finite_collection_ty(&self, ty: &Ty) -> bool {
        let norm = self.normalize(ty);
        matches!(norm, Ty::Array(_) | Ty::Map(..)) || norm.as_set(self.hir).is_some()
    }

    pub(super) fn collect_popped_container_roots(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Vec<DefinitionId> {
        use lang_syntax::visit::{AstVisitor, walk_expr};

        struct PoppedCollector<'a> {
            checker: &'a Checker<'a>,
            seen: HashSet<DefinitionId>,
            out: Vec<DefinitionId>,
        }

        impl PoppedCollector<'_> {
            fn record_call(&mut self, ast: &syntax::Ast, callee: ExprId, arg_exprs: &[ExprId]) {
                let Expr::Path(p) = &ast.expr(callee).value else {
                    return;
                };
                let Some(def_id) = self.checker.resolve(p.span) else {
                    return;
                };
                let Some(sig) = self.checker.callables.get(&def_id) else {
                    return;
                };
                for (idx, &arg) in arg_exprs.iter().enumerate() {
                    if Checker::analyze_postcondition_len_effect(sig, idx)
                        .is_some_and(crate::proofs::PostLenEffect::may_decrease)
                        && let Expr::Path(ap) = &ast.expr(arg).value
                        && let Some(root) = self.checker.resolve(ap.span)
                        && self.seen.insert(root)
                    {
                        self.out.push(root);
                    }
                }
            }
        }

        impl<'ast> AstVisitor<'ast> for PoppedCollector<'_> {
            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Call { callee, args } => {
                        let arg_exprs: Vec<ExprId> = args.iter().map(|a| a.value).collect();
                        self.record_call(ast, *callee, &arg_exprs);
                        walk_expr(self, ast, id);
                    }
                    Expr::Pipeline { value, target, .. } => {
                        self.visit_expr(ast, *value);
                        match &ast.expr(*target).value {
                            Expr::Call { callee, args } => {
                                let mut arg_exprs = Vec::with_capacity(1 + args.len());
                                arg_exprs.push(*value);
                                arg_exprs.extend(args.iter().map(|a| a.value));
                                self.record_call(ast, *callee, &arg_exprs);
                                self.visit_expr(ast, *callee);
                                for arg in args {
                                    self.visit_expr(ast, arg.value);
                                }
                            }
                            _ => {
                                self.record_call(ast, *target, &[*value]);
                                self.visit_expr(ast, *target);
                            }
                        }
                    }
                    Expr::Closure { .. } | Expr::Meta(_) => {}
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

    /// Collects outer confined `var` locals and exclusive `mut` integer field places
    /// mutated inside `body` (capped at 8) for SCT termination tracking.
    pub(super) fn collect_mutated_int_places(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Vec<crate::solver::Place> {
        use lang_syntax::visit::{AstVisitor, walk_expr};

        struct IntPlaceCollector<'a> {
            checker: &'a Checker<'a>,
            file: lang_source::span::FileId,
            seen: HashSet<crate::solver::Place>,
            out: Vec<crate::solver::Place>,
        }

        impl<'ast> AstVisitor<'ast> for IntPlaceCollector<'_> {
            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: ExprId) {
                if self.out.len() >= 8 {
                    return;
                }
                match &ast.expr(id).value {
                    Expr::Binary { op, left, right }
                        if matches!(op.value.as_str(), "=" | "+=" | "-=" | "*=" | "/=" | ">>=") =>
                    {
                        if let Some(p) = self.checker.resolve_place_in(self.file, *left)
                            && self.seen.insert(p.clone())
                            && self.out.len() < 8
                        {
                            self.out.push(p);
                        }
                        self.visit_expr(ast, *right);
                    }
                    Expr::Closure { .. } | Expr::Meta(_) => {}
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut collector = IntPlaceCollector {
            checker: self,
            file,
            seen: HashSet::new(),
            out: Vec::new(),
        };
        collector.visit_expr(self.ast(file), expr);
        collector.out
    }

    /// Extracts sorted integer threshold constants from loop body comparisons,
    /// merged with standard integer width boundaries for bounded widening.
    pub(super) fn collect_loop_thresholds(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Vec<i128> {
        use lang_syntax::visit::{AstVisitor, walk_expr};
        use num_traits::ToPrimitive;

        struct ThresholdCollector<'a> {
            checker: &'a Checker<'a>,
            file: lang_source::span::FileId,
            out: Vec<i128>,
        }

        impl<'ast> AstVisitor<'ast> for ThresholdCollector<'_> {
            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: ExprId) {
                if self.out.len() >= 32 {
                    return;
                }
                if let Expr::Binary { op, left, right } = &ast.expr(id).value
                    && matches!(op.value.as_str(), "<" | "<=" | ">" | ">=" | "==" | "!=")
                {
                    for &side in &[left, right] {
                        if let Some(n) = self.checker.literal_integer_in(self.file, *side)
                            && let Some(v) = n.to_i128()
                        {
                            self.out.push(v);
                            if let Some(vp1) = v.checked_add(1) {
                                self.out.push(vp1);
                            }
                            if let Some(vm1) = v.checked_sub(1) {
                                self.out.push(vm1);
                            }
                            if let Some(nv) = v.checked_neg() {
                                self.out.push(nv);
                            }
                        }
                    }
                }
                if !matches!(ast.expr(id).value, Expr::Closure { .. } | Expr::Meta(_)) {
                    walk_expr(self, ast, id);
                }
            }
        }

        let mut collector = ThresholdCollector {
            checker: self,
            file,
            out: vec![
                0,
                1,
                127,
                128,
                255,
                256,
                32_767,
                32_768,
                65_535,
                65_536,
                i32::MAX as i128,
                u32::MAX as i128,
                (1i128 << 62) - 1,
                i64::MAX as i128,
                u64::MAX as i128,
            ],
        };
        collector.visit_expr(self.ast(file), expr);
        collector.out.sort_unstable();
        collector.out.dedup();
        collector.out
    }

    pub(super) fn recur_slot_only_nonneg_steps(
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

    pub(super) fn is_slot_or_slot_plus_nonneg_lit(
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
        use lang_syntax::visit::{AstVisitor, walk_expr};

        struct DirectRecurCollector<'a, 'b> {
            out: &'b mut Vec<&'a [syntax::RecurArg]>,
        }

        impl<'ast> AstVisitor<'ast> for DirectRecurCollector<'ast, '_> {
            fn visit_ty(&mut self, _ast: &'ast syntax::Ast, _id: syntax::TypeId) {}
            fn visit_pattern(&mut self, _ast: &'ast syntax::Ast, _id: syntax::PatternId) {}

            fn visit_stmt(&mut self, ast: &'ast syntax::Ast, id: syntax::StmtId) {
                match &ast.stmt(id).value.kind {
                    StmtKind::Function(_) | StmtKind::Defer { .. } => {}
                    _ => lang_syntax::visit::walk_stmt(self, ast, id),
                }
            }

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Closure { .. } | Expr::Meta(_) => {}
                    Expr::For {
                        source,
                        state,
                        exit,
                        ..
                    } => {
                        self.visit_expr(ast, *source);
                        if let Some(st) = state {
                            self.visit_expr(ast, st.value);
                        }
                        if let Some(exit) = exit {
                            self.visit_expr(ast, *exit);
                        }
                    }
                    Expr::Loop { inits, exit, .. } => {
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
