use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, StmtKind, Type, TypeDefinition};

use crate::{
    Ty,
    check::{Checker, Env, Phase},
};

impl Checker<'_> {
    pub(crate) fn check_where_proof_item(&mut self, env: &mut Env, wp: &syntax::WhereProof) {
        match &wp.kind {
            syntax::WhereProofKind::Entry(pred) | syntax::WhereProofKind::Exit(pred) => {
                self.check_where_pred(env, pred);
            }
            syntax::WhereProofKind::Recur(measures) => {
                self.check_where_recur(env, measures);
            }
        }
    }

    pub(crate) fn check_where_pred(&mut self, env: &mut Env, pred: &syntax::RefinementPred) {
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
                    Code::E0365,
                    *span,
                    "range refinement requires a subject value (write 'x |> lo..hi')",
                );
            }
            syntax::RefinementPred::Lambda { span, .. } => {
                self.error(
                    Code::E0365,
                    *span,
                    "refinement lambda requires a subject type (write 'T |> \\x -> ...')",
                );
            }
            syntax::RefinementPred::In { span, .. } => {
                self.error(
                    Code::E0365,
                    *span,
                    "'in(target)' requires a subject value (write 'in(x, target)' or 'x |> in(target)')",
                );
            }
        }
    }

    pub(crate) fn reject_colon_refinement(&mut self, env: &Env, ty_id: syntax::TypeId) {
        if env.flags.shadow {
            return;
        }
        let node = self.ast(env.ctx.file).ty(ty_id);
        let Type::Named(path) = &node.value else {
            return;
        };
        let Some(mut id) = self.resolve(path.span) else {
            return;
        };
        let mut seen = HashSet::new();
        while seen.insert(id) {
            let def = self.hir.definition(id);
            if def.kind != lang_hir::DefinitionKind::Type {
                return;
            }
            let Some(stmt) = def.stmt else {
                return;
            };
            let def_file = def.name.span.file;
            let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
                return;
            };
            if decl.kind != syntax::TypeKind::Alias {
                return;
            }
            let TypeDefinition::Data(target_ty) = &decl.definition else {
                return;
            };
            match &self.ast(def_file).ty(*target_ty).value {
                Type::Range { .. } => return,
                Type::Refined(..) => {
                    self.error(
                        Code::E0365,
                        node.span,
                        "refinement alias belongs after '|>' instead of ':'",
                    );
                    return;
                }
                Type::Named(next_path) => {
                    let Some(next_id) = self.resolve(next_path.span) else {
                        return;
                    };
                    id = next_id;
                }
                _ => return,
            }
        }
    }

    pub(crate) fn validate_implicit_indices(
        &mut self,
        env: &Env,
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
        }
        if let Some(ret) = sig.result {
            count_span(self.ast(file).ty(ret).span);
        }
        for wp in &sig.where_proofs {
            count_span(wp.span);
        }

        let mut determined: HashSet<DefinitionId> = HashSet::new();
        let mut sized_array_determined: HashSet<DefinitionId> = HashSet::new();
        for p in &sig.params {
            if let Some(ty) = p.ty {
                self.collect_determined_indices(
                    file,
                    ty,
                    &indices,
                    &mut determined,
                    &mut sized_array_determined,
                );
            }
            if let Some(name) = &p.name
                && let Some(pid) = self.resolve(name.span)
                && let Some(resolved_ty) = self.bindings.get(&pid).cloned()
            {
                self.collect_determined_indices_ty(
                    env,
                    &resolved_ty,
                    &indices,
                    &mut determined,
                    &mut sized_array_determined,
                );
            }
        }

        for id in indices {
            let uses = counts.get(&id).copied().unwrap_or(0);
            let is_det = determined.contains(&id);
            let min_uses = if sized_array_determined.contains(&id) {
                1
            } else {
                2
            };
            if uses < min_uses || !is_det {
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
        sized_array_out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.ty(ty_id).value {
            Type::SizedArray { len, elem, .. } => {
                if let syntax::ArrayLen::Expr(e) = len {
                    self.collect_linear_index_var(file, *e, indices, out);
                    self.collect_linear_index_var(file, *e, indices, sized_array_out);
                }
                self.collect_determined_indices(file, *elem, indices, out, sized_array_out);
            }
            Type::Named(path) => {
                if let Some(id) = self.resolve(path.span)
                    && indices.contains(&id)
                {
                    out.insert(id);
                }
            }
            Type::Refined(Some(base), _) | Type::Option(base) | Type::Array(_, base) => {
                self.collect_determined_indices(file, *base, indices, out, sized_array_out);
            }
            Type::Tuple(items) => {
                for (_, item) in items {
                    self.collect_determined_indices(file, *item, indices, out, sized_array_out);
                }
            }
            Type::Record { fields, .. } => {
                for f in fields {
                    self.collect_determined_indices(file, f.ty, indices, out, sized_array_out);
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

    fn collect_determined_indices_ty(
        &mut self,
        env: &Env,
        ty: &Ty,
        indices: &[DefinitionId],
        out: &mut HashSet<DefinitionId>,
        sized_array_out: &mut HashSet<DefinitionId>,
    ) {
        let norm = self.normalize(ty);
        match norm {
            Ty::Refined(base, refs) => {
                for r in &refs {
                    match r {
                        crate::TypeRefinement::ArrayLen {
                            lo: Some(crate::BoundExpr::Place(p1, _)),
                            hi: Some(crate::BoundExpr::Place(p2, _)),
                            inclusive: true,
                        } if p1 == p2 && p1.path.is_empty() && indices.contains(&p1.root) => {
                            out.insert(p1.root);
                            sized_array_out.insert(p1.root);
                        }
                        crate::TypeRefinement::SingletonExpr(crate::BoundExpr::Place(p, _))
                            if p.path.is_empty() && indices.contains(&p.root) =>
                        {
                            out.insert(p.root);
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            for (_, path, idx_id, _) in Self::collect_pred_self_eq_witnesses(pred) {
                                if indices.contains(&idx_id)
                                    && self.is_immutable_path_on_ty(env, &base, &path)
                                {
                                    out.insert(idx_id);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                self.collect_determined_indices_ty(env, &base, indices, out, sized_array_out);
            }
            Ty::Array(m) => {
                self.collect_determined_indices_ty(env, &m.ty, indices, out, sized_array_out);
            }
            Ty::Tuple(items) => {
                for m in items {
                    self.collect_determined_indices_ty(env, &m.ty, indices, out, sized_array_out);
                }
            }
            Ty::Record(fields, _) => {
                for m in fields.values() {
                    self.collect_determined_indices_ty(env, &m.ty, indices, out, sized_array_out);
                }
            }
            _ => {}
        }
    }

    fn is_immutable_path_on_ty(
        &mut self,
        env: &Env,
        base: &Ty,
        path: &[crate::solver::PathStep],
    ) -> bool {
        let mut cur = self.normalize(base).erased_base();
        for step in path {
            match (step, &cur) {
                (crate::solver::PathStep::Inner, Ty::Adt(adt))
                    if adt.kind == crate::AdtKind::Nominal =>
                {
                    let Some(rep) = self.representation(env, adt) else {
                        return false;
                    };
                    cur = self.normalize(&rep).erased_base();
                }
                (crate::solver::PathStep::Field(name), Ty::Record(fields, _)) => {
                    let Some(m) = fields.get(name.as_str()) else {
                        return false;
                    };
                    if m.mode.variable || m.mode.mode != lang_syntax::syntax::Mode::Plain {
                        return false;
                    }
                    cur = self.normalize(&m.ty).erased_base();
                }
                (crate::solver::PathStep::Tuple(idx), Ty::Tuple(items)) => {
                    let Some(m) = items.get(*idx) else {
                        return false;
                    };
                    if m.mode.variable || m.mode.mode != lang_syntax::syntax::Mode::Plain {
                        return false;
                    }
                    cur = self.normalize(&m.ty).erased_base();
                }
                _ => return false,
            }
        }
        true
    }
}
