use std::collections::{BTreeMap, BTreeSet};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};

use lang_syntax::syntax::{Expr, ExprId, GuardArm, MatchArm, Pattern, StmtKind};

use super::{DefinitionId, DefinitionKind, Intrinsic, Program, Resolution};

impl Program {
    /// Returns the continuation parameter `DefinitionId` iff `expr_id` in `file`
    /// is a strictly tail-resumptive `@ctl` handler closure (every control path ends
    /// in a direct `Ctl::resume(k, ...)` with no intervening `defer`/`with`/`let..else`
    /// or other references to `k`).
    pub fn tail_resumptive_ctl_k(&self, file: FileId, expr_id: ExprId) -> Option<DefinitionId> {
        let ast = &self.file(file).ast;
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new")
        {
            cur = *value;
        }
        let Expr::Closure { params, body, .. } = &ast.expr(cur).value else {
            return None;
        };
        let last_param = params.last()?;
        let k_span = if let Some(pat) = last_param.pattern {
            match &ast.pattern(pat).value {
                Pattern::Binding(_, name) if name.value != "_" => name.span,
                _ => return None,
            }
        } else if let Some(name) = &last_param.name
            && name.value != "_"
        {
            name.span
        } else {
            return None;
        };
        let Resolution::Definition(k_id) = self.resolve(k_span)? else {
            return None;
        };
        self.expr_is_strictly_tail_resumptive(file, *body, k_id)
            .then_some(k_id)
    }

    fn span_free_of_def(&self, span: Span, target: DefinitionId) -> bool {
        self.references_within(span).all(|(_, def)| def != target)
    }

    fn expr_is_strictly_tail_resumptive(
        &self,
        file: FileId,
        expr_id: ExprId,
        k_id: DefinitionId,
    ) -> bool {
        let ast = &self.file(file).ast;
        match &ast.expr(expr_id).value {
            Expr::Unary { op, value }
                if matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new") =>
            {
                self.expr_is_strictly_tail_resumptive(file, *value, k_id)
            }
            Expr::Cast { value, .. } => self.expr_is_strictly_tail_resumptive(file, *value, k_id),
            Expr::Call { callee, args } => {
                if let Expr::Path(p) = &ast.expr(*callee).value
                    && let Some(Resolution::Definition(def)) = self.resolve(p.span)
                    && self.intrinsic(def) == Some(Intrinsic::ResumeCtl)
                    && let Some(first_arg) = args.first()
                    && let Expr::Path(ap) = &ast.expr(first_arg.value).value
                    && self.resolve(ap.span) == Some(Resolution::Definition(k_id))
                {
                    return args
                        .iter()
                        .skip(1)
                        .all(|a| self.span_free_of_def(ast.expr(a.value).span, k_id));
                }
                false
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                if helpers
                    .iter()
                    .any(|&h| !self.span_free_of_def(ast.stmt(h).span, k_id))
                {
                    return false;
                }
                let Some((&last, init)) = statements.split_last() else {
                    return false;
                };
                for &stmt_id in init {
                    let stmt = ast.stmt(stmt_id);
                    if matches!(
                        &stmt.value.kind,
                        StmtKind::Defer { .. } | StmtKind::With(_) | StmtKind::WithCall { .. }
                    ) || matches!(&stmt.value.kind, StmtKind::Binding(b) if b.fallback.is_some())
                    {
                        return false;
                    }
                    if !self.span_free_of_def(stmt.span, k_id) {
                        return false;
                    }
                }
                let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive(file, tail, k_id)
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                self.span_free_of_def(condition.span, k_id)
                    && self.expr_is_strictly_tail_resumptive(file, *yes, k_id)
                    && self.expr_is_strictly_tail_resumptive(file, *no, k_id)
            }
            Expr::Match { value, arms, .. } => {
                self.span_free_of_def(ast.expr(*value).span, k_id)
                    && self.match_arms_strictly_tail_resumptive(file, arms, k_id)
            }
            Expr::GuardMatch { arms, .. } => {
                !arms.is_empty()
                    && arms.iter().all(|arm| match arm {
                        GuardArm::Wildcard(body) => {
                            self.expr_is_strictly_tail_resumptive(file, *body, k_id)
                        }
                        GuardArm::Cond { condition, body } => {
                            self.span_free_of_def(condition.span, k_id)
                                && self.expr_is_strictly_tail_resumptive(file, *body, k_id)
                        }
                    })
            }
            _ => false,
        }
    }

    fn match_arms_strictly_tail_resumptive(
        &self,
        file: FileId,
        arms: &[MatchArm],
        k_id: DefinitionId,
    ) -> bool {
        !arms.is_empty()
            && arms.iter().all(|arm| match arm {
                MatchArm::Case { guard, body, .. } => {
                    guard
                        .as_ref()
                        .is_none_or(|g| self.span_free_of_def(g.span, k_id))
                        && self.expr_is_strictly_tail_resumptive(file, *body, k_id)
                }
                MatchArm::MetaRecur { arms, .. } => {
                    self.match_arms_strictly_tail_resumptive(file, arms, k_id)
                }
                MatchArm::MetaIf {
                    condition, yes, no, ..
                } => {
                    self.span_free_of_def(condition.span, k_id)
                        && (yes.is_empty()
                            || self.match_arms_strictly_tail_resumptive(file, yes, k_id))
                        && (no.is_empty()
                            || self.match_arms_strictly_tail_resumptive(file, no, k_id))
                }
            })
    }

    pub(super) fn check_effect_alias_cycles(&self, errors: &mut Vec<Diagnostic>) {
        let mut alias_edges: BTreeMap<DefinitionId, Vec<(DefinitionId, Span)>> = BTreeMap::new();
        for (id, def) in self.definitions() {
            if def.kind != DefinitionKind::EffectAlias {
                continue;
            }
            let file = self.file(def.name.span.file);
            if let Some(stmt) = def.stmt
                && let StmtKind::EffectAlias { items, .. } = &file.ast.stmt(stmt).value.kind
            {
                let mut targets = Vec::new();
                for item in items {
                    if let Some(Resolution::Definition(target)) = self.resolve(item.span)
                        && self.definition(target).kind == DefinitionKind::EffectAlias
                    {
                        targets.push((target, item.span));
                    }
                }
                alias_edges.insert(id, targets);
            }
        }
        fn visit(
            id: DefinitionId,
            edges: &BTreeMap<DefinitionId, Vec<(DefinitionId, Span)>>,
            active: &mut BTreeSet<DefinitionId>,
            done: &mut BTreeSet<DefinitionId>,
            errors: &mut Vec<Diagnostic>,
        ) {
            if done.contains(&id) {
                return;
            }
            active.insert(id);
            for &(next, span) in edges.get(&id).into_iter().flatten() {
                if active.contains(&next) {
                    errors.push(Diagnostic::error(Code::E0313, span, "cyclic effect alias"));
                    continue;
                }
                visit(next, edges, active, done, errors);
            }
            active.remove(&id);
            done.insert(id);
        }
        let mut active = BTreeSet::new();
        let mut done = BTreeSet::new();
        for &id in alias_edges.keys() {
            visit(id, &alias_edges, &mut active, &mut done, errors);
        }
    }
}
