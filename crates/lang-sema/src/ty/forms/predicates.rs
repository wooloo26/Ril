use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, StmtKind, Type, TypeDefinition};

use crate::ty::{
    Ty,
    check::{Checker, Env, Phase},
};

impl Checker<'_> {
    pub(in crate::ty) fn check_where_pred(&mut self, env: &mut Env, pred: &syntax::RefinementPred) {
        match pred {
            syntax::RefinementPred::Named(path) => self.check_where_proof(env, path),
            syntax::RefinementPred::Expr(expr) => {
                let mut pred_env = env.clone();
                pred_env.ctx.phase = Phase::TypeEval;
                pred_env.flags.shadow = true;
                pred_env.clear_effects_seen();
                let _ = self.expect(&mut pred_env, *expr, &Ty::Bool);
                if pred_env.has_effects_seen() {
                    self.error(
                        Code::E0409,
                        self.ast(env.ctx.file).expr(*expr).span,
                        "where predicate expression must be pure",
                    );
                }
            }
            syntax::RefinementPred::Range { span, .. } => {
                self.error(
                    Code::E0306,
                    *span,
                    "range refinement requires a subject value (write 'x |> lo..hi')",
                );
            }
        }
    }

    pub(in crate::ty) fn reject_colon_refinement_or_range(
        &mut self,
        env: &Env,
        ty_id: syntax::TypeId,
    ) {
        if env.flags.shadow {
            return;
        }
        let node = self.ast(env.ctx.file).ty(ty_id);
        match &node.value {
            Type::Range { .. } => {
                self.error(
                    Code::E0306,
                    node.span,
                    "range type belongs after '|>' (e.g. 'x |> 0..n') instead of ':'",
                );
            }
            Type::Named(path) => {
                if let Some(id) = self.resolve(path.span) {
                    let def = self.hir.definition(id);
                    if def.kind == lang_hir::DefinitionKind::Type
                        && let Some(stmt) = def.stmt
                        && let StmtKind::Type(decl) =
                            &self.ast(def.name.span.file).stmt(stmt).value.kind
                        && decl.kind == syntax::TypeKind::Alias
                        && let TypeDefinition::Data(target_ty) = &decl.definition
                        && matches!(
                            self.ast(def.name.span.file).ty(*target_ty).value,
                            Type::Range { .. } | Type::Refined(..)
                        )
                    {
                        self.error(
                            Code::E0306,
                            node.span,
                            "range or refinement alias belongs after '|>' (e.g. 'x |> Nat') instead of ':'",
                        );
                    }
                }
            }
            _ => {}
        }
    }

    pub(in crate::ty) fn validate_implicit_indices(
        &mut self,
        file: lang_source::span::FileId,
        sig: &syntax::Signature,
    ) {
        let indices = self.hir.signature_implicit_indices(sig.arrow_span).to_vec();
        if indices.is_empty() {
            return;
        }
        let mut counts: std::collections::HashMap<DefinitionId, usize> =
            std::collections::HashMap::new();
        let mut count_span = |span: Span| {
            for (_, def_id) in self.hir.references_within(span) {
                if indices.contains(&def_id) {
                    *counts.entry(def_id).or_insert(0) += 1;
                }
            }
        };
        for p in &sig.params {
            if let Some(ty) = p.ty {
                count_span(self.ast(file).ty(ty).span);
            }
            for g in &p.guards {
                count_span(g.span);
            }
        }
        if let Some(ret) = sig.result {
            count_span(self.ast(file).ty(ret).span);
        }
        for g in &sig.guards {
            count_span(g.span);
        }
        for wp in &sig.where_proofs {
            count_span(wp.span);
        }

        let mut determined: HashSet<DefinitionId> = HashSet::new();
        for p in &sig.params {
            if let Some(ty) = p.ty {
                self.collect_determined_indices(file, ty, &indices, &mut determined);
            }
        }

        for id in indices {
            let uses = counts.get(&id).copied().unwrap_or(0);
            let is_det = determined.contains(&id);
            if uses < 2 || !is_det {
                let def = self.hir.definition(id);
                let name = def.name.value.clone();
                let span = def.name.span;
                self.error(
                    Code::E0344,
                    span,
                    if !is_det {
                        format!(
                            "implicit erased index '{name}' is not determined by any parameter (use '[n]T', '[n + c]T', or 'x: n')"
                        )
                    } else {
                        format!(
                            "implicit erased index '{name}' must be referenced at least twice in the signature"
                        )
                    },
                );
            }
        }
    }

    fn collect_determined_indices(
        &self,
        file: lang_source::span::FileId,
        ty_id: syntax::TypeId,
        indices: &[DefinitionId],
        out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.ty(ty_id).value {
            Type::SizedArray { len, elem, .. } => {
                if let syntax::ArrayLen::Expr(e) = len {
                    self.collect_linear_index_var(file, *e, indices, out);
                }
                self.collect_determined_indices(file, *elem, indices, out);
            }
            Type::Named(path) => {
                if let Some(id) = self.resolve(path.span)
                    && indices.contains(&id)
                {
                    out.insert(id);
                }
            }
            Type::Refined(Some(base), _) | Type::Option(base) | Type::Array(_, base) => {
                self.collect_determined_indices(file, *base, indices, out);
            }
            Type::Tuple(items) => {
                for (_, item) in items {
                    self.collect_determined_indices(file, *item, indices, out);
                }
            }
            Type::Record { fields, .. } => {
                for f in fields {
                    self.collect_determined_indices(file, f.ty, indices, out);
                }
            }
            _ => {}
        }
    }

    fn collect_linear_index_var(
        &self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        indices: &[DefinitionId],
        out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            syntax::Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span)
                    && indices.contains(&id)
                {
                    out.insert(id);
                }
            }
            syntax::Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let left_const = matches!(ast.expr(*left).value, syntax::Expr::Literal(_));
                let right_const = matches!(ast.expr(*right).value, syntax::Expr::Literal(_));
                if left_const {
                    self.collect_linear_index_var(file, *right, indices, out);
                } else if right_const {
                    self.collect_linear_index_var(file, *left, indices, out);
                }
            }
            _ => {}
        }
    }
}
