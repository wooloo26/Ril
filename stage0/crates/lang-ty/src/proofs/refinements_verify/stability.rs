use crate::{
    ProofAstArg, Ty,
    check::{Checker, Env},
    solver::{Atom, ProofPred},
};
use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind};

use crate::proofs::LinExpr;

impl Checker<'_> {
    pub(crate) fn is_exact_array_len_refinement(ty: &Ty) -> bool {
        matches!(
            ty,
            Ty::Refined(base, refs)
                if matches!(base.as_ref(), Ty::Array(_))
                    && refs.iter().any(|r| matches!(
                        r,
                        crate::TypeRefinement::ArrayLen {
                            lo: Some(lo),
                            hi: Some(hi),
                            inclusive: true,
                        } if lo == hi
                    ))
        )
    }

    pub(crate) fn strip_top_flow_guards(ty: &Ty) -> Ty {
        match ty {
            Ty::Refined(base, refs) => {
                let kept: Vec<_> = refs
                    .iter()
                    .filter(|r| {
                        !matches!(
                            r,
                            crate::TypeRefinement::NamedGuard { .. }
                                | crate::TypeRefinement::ExprGuard { .. }
                                | crate::TypeRefinement::Pred(_)
                        )
                    })
                    .cloned()
                    .collect();
                Ty::with_refinements(Self::strip_top_flow_guards(base), kept)
            }
            other => other.clone(),
        }
    }

    fn strip_top_non_len_named_guards(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Refined(base, refs) => {
                let kept: Vec<_> = refs
                    .iter()
                    .filter(|r| match r {
                        crate::TypeRefinement::NamedGuard { tf_id, .. } => {
                            let def = self.hir.definition(*tf_id);
                            def.name.value == "LenEquals"
                                && self.hir.is_stdlib_file(def.name.span.file)
                        }
                        _ => true,
                    })
                    .cloned()
                    .collect();
                Ty::with_refinements(self.strip_top_non_len_named_guards(base), kept)
            }
            other => other.clone(),
        }
    }

    pub(crate) fn violates_mutable_refinement_invariance(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
        mode: lang_syntax::syntax::Mode,
    ) -> bool {
        let a = self.strip_top_non_len_named_guards(&self.normalize(actual));
        let b = self.strip_top_non_len_named_guards(&self.normalize(expected));
        let a_has = Self::ty_contains_refinement(&a);
        let b_has = Self::ty_contains_refinement(&b);
        if !a_has && !b_has {
            return false;
        }
        // Strictly for exclusive `Mode::Mut` (NEVER `^mut`): passing `mut u: []T` or `mut u: [m]T`
        // to fixed-length `mut out: [n]T` is sound because `[n]T` forbids length-changing operations
        // and the call site verifies `Len(u) == n`. Element types remain strictly invariant.
        if mode == lang_syntax::syntax::Mode::Mut
            && let Ty::Refined(b_base, b_refs) = &b
            && let Ty::Array(b_elem) = b_base.as_ref()
            && b_refs.len() == 1
            && matches!(
                b_refs.first(),
                Some(crate::TypeRefinement::ArrayLen {
                    lo: Some(lo),
                    hi: Some(hi),
                    inclusive: true,
                }) if lo == hi
            )
        {
            let a_elem = match &a {
                Ty::Array(elem) => Some(elem),
                Ty::Refined(a_base, a_refs)
                    if a_refs.iter().all(|r| match r {
                        crate::TypeRefinement::ArrayLen { .. } => true,
                        crate::TypeRefinement::NamedGuard { tf_id, .. } => {
                            let def = self.hir.definition(*tf_id);
                            def.name.value == "LenEquals"
                                && self.hir.is_stdlib_file(def.name.span.file)
                        }
                        _ => false,
                    }) =>
                {
                    match a_base.as_ref() {
                        Ty::Array(elem) => Some(elem),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(a_elem) = a_elem {
                return !self.equiv(env, &a_elem.ty, &b_elem.ty)
                    || self.violates_mutable_refinement_invariance(
                        env,
                        &a_elem.ty,
                        &b_elem.ty,
                        lang_syntax::syntax::Mode::Shared,
                    );
            }
        }
        // Recursively enforce strict invariance on nested container/composite refinements.
        match (&a, &b) {
            (Ty::Array(ae), Ty::Array(be)) => {
                return self.violates_mutable_refinement_invariance(
                    env,
                    &ae.ty,
                    &be.ty,
                    lang_syntax::syntax::Mode::Shared,
                );
            }
            (Ty::Map(ak, av), Ty::Map(bk, bv)) => {
                return self.violates_mutable_refinement_invariance(
                    env,
                    ak,
                    bk,
                    lang_syntax::syntax::Mode::Shared,
                ) || self.violates_mutable_refinement_invariance(
                    env,
                    &av.ty,
                    &bv.ty,
                    lang_syntax::syntax::Mode::Shared,
                );
            }
            (Ty::Set(ae), Ty::Set(be)) => {
                return self.violates_mutable_refinement_invariance(
                    env,
                    ae,
                    be,
                    lang_syntax::syntax::Mode::Shared,
                );
            }
            (Ty::Tuple(ats), Ty::Tuple(bts)) if ats.len() == bts.len() => {
                return ats.iter().zip(bts).any(|(x, y)| {
                    self.violates_mutable_refinement_invariance(
                        env,
                        &x.ty,
                        &y.ty,
                        lang_syntax::syntax::Mode::Shared,
                    )
                });
            }
            (Ty::Record(af, _), Ty::Record(bf, _)) => {
                return af.iter().any(|(k, am)| {
                    bf.get(k).is_some_and(|bm| {
                        self.violates_mutable_refinement_invariance(
                            env,
                            &am.ty,
                            &bm.ty,
                            lang_syntax::syntax::Mode::Shared,
                        )
                    })
                });
            }
            _ => {}
        }
        !self.equiv(env, &a, &b)
    }

    pub(in crate::proofs) fn is_unstable_live_binding(&self, id: DefinitionId) -> bool {
        if !self.locals.live.contains(&id) {
            return false;
        }
        if self.locals.shared_live.contains(&id) {
            return true;
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return true;
        };
        match &self.ast(def.name.span.file).stmt(stmt).value.kind {
            StmtKind::Binding(binding) => {
                binding.storage.variable
                    || matches!(
                        binding.storage.mode,
                        syntax::Mode::Mut | syntax::Mode::Shared
                    )
            }
            StmtKind::Function(fun) => fun.signature.params.iter().any(|p| {
                p.name.as_ref().is_some_and(|n| n.span == def.name.span)
                    && matches!(p.mode, syntax::Mode::Mut | syntax::Mode::Shared)
            }),
            _ => false,
        }
    }

    pub(crate) fn check_stable_refinements(&mut self, ty: &Ty, span: Span) {
        let mut unstable = None;
        let check_bound = |b: &crate::BoundExpr| -> Option<DefinitionId> {
            match b {
                crate::BoundExpr::Place(p, _) | crate::BoundExpr::Len(p, _)
                    if self.is_unstable_live_binding(p.root) =>
                {
                    Some(p.root)
                }
                _ => None,
            }
        };
        let norm = self.normalize_cow(ty);
        crate::check::visit_ty(&norm, &mut |part| {
            if unstable.is_some() {
                return false;
            }
            if let Ty::Refined(_, refs) = part {
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, .. }
                        | crate::TypeRefinement::ArrayLen { lo, hi, .. } => {
                            if let Some(b) = lo {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                            if let Some(b) = hi {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, .. } => {
                            for b in [lo, hi].into_iter().flatten() {
                                if let crate::FloatBound::Place(p) = b
                                    && self.is_unstable_live_binding(p.root)
                                {
                                    unstable = unstable.or(Some(p.root));
                                }
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            unstable = unstable.or_else(|| check_bound(b));
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            for m in members {
                                if let crate::ValueUnionMember::IntRange { lo, hi, .. } = m {
                                    if let Some(b) = lo {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                    if let Some(b) = hi {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                }
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => match pred {
                            crate::BoolSingletonPred::Has { container, key } => {
                                if self.is_unstable_live_binding(container.root) {
                                    unstable = unstable.or(Some(container.root));
                                }
                                let key_span = self.ast(*file).expr(*key).span;
                                for (_, def_id) in self.hir.references_within(key_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            crate::BoolSingletonPred::Expr(expr_id) => {
                                let expr_span = self.ast(*file).expr(*expr_id).span;
                                for (_, def_id) in self.hir.references_within(expr_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            crate::BoolSingletonPred::Named { value_args, .. } => {
                                for opt in value_args {
                                    if let Some(ProofAstArg::Expr(e)) = opt {
                                        let expr_span = self.ast(*file).expr(*e).span;
                                        for (_, def_id) in self.hir.references_within(expr_span) {
                                            if self.is_unstable_live_binding(def_id) {
                                                unstable = unstable.or(Some(def_id));
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        crate::TypeRefinement::NamedGuard {
                            file, value_args, ..
                        } => {
                            for opt in value_args {
                                if let Some(ProofAstArg::Expr(e)) = opt {
                                    let expr_span = self.ast(*file).expr(*e).span;
                                    for (_, def_id) in self.hir.references_within(expr_span) {
                                        if self.is_unstable_live_binding(def_id) {
                                            unstable = unstable.or(Some(def_id));
                                        }
                                    }
                                }
                            }
                        }
                        crate::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let expr_span = self.ast(*file).expr(*expr).span;
                            for (_, def_id) in self.hir.references_within(expr_span) {
                                if self.is_unstable_live_binding(def_id) {
                                    unstable = unstable.or(Some(def_id));
                                }
                            }
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            pred.any_atom(&mut |a| {
                                if let crate::RefinementAtom::Bound(b) = a {
                                    unstable = unstable.or_else(|| check_bound(b));
                                }
                                false
                            });
                        }
                    }
                }
            }
            true
        });
        if let Some(id) = unstable {
            let name = &self.hir.definition(id).name.value;
            self.error(
                Code::E0363,
                span,
                format!(
                    "dependent type cannot reference non-stable live/mutable binding '{name}'; snapshot into an immutable 'let' binding first"
                ),
            );
        }
    }

    pub(crate) fn verify_refinement_pred_on_expr(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        pred: &ProofPred<crate::RefinementAtom>,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        let goal = if let Some(p) = self.resolve_place(env, expr) {
            self.instantiate_refinement_pred_on_place(env.dbm_ctx(), &mut scratch, &p, pred)
        } else if matches!(pred, ProofPred::Contains { .. })
            && let Some(key_atom) = self.key_expr_to_atom(env.dbm_ctx(), &mut scratch, expr)
        {
            let synth = crate::solver::Place::local(DefinitionId::SYNTHETIC);
            self.seed_synthetic_subject(env, &mut scratch, &synth, expr);
            pred.map_atoms(&mut |a| match a {
                crate::RefinementAtom::SelfVal(steps) if steps.is_empty() => Some(key_atom.clone()),
                other => {
                    self.refinement_atom_to_dbm_atom(env.dbm_ctx(), &mut scratch, &synth, other)
                }
            })
        } else {
            let synth = crate::solver::Place::local(DefinitionId::SYNTHETIC);
            self.seed_synthetic_subject(env, &mut scratch, &synth, expr);
            self.instantiate_refinement_pred_on_place(env.dbm_ctx(), &mut scratch, &synth, pred)
        };
        if let Some(goal) = goal
            && !scratch.entails(&goal)
        {
            let mut diag = Diagnostic::error(failure_code, report_span, msg_prefix.to_owned());
            self.attach_proof_failure_notes(Some(&env.frame), &mut diag, &scratch, &goal);
            self.diagnostics.push(diag);
        }
    }

    pub(super) fn seed_synthetic_subject(
        &self,
        env: &Env,
        scratch: &mut crate::solver::Dbm,
        synth: &crate::solver::Place,
        expr: ExprId,
    ) {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        // 1. Seed any `TypeRefinement::Pred` / `ArrayLen` / `IntRange` already known on `expr`'s actual type.
        if let Some(actual_ty) = self.types.get(&node.span).map(|t| self.normalize(t)) {
            self.seed_ty_preds_into_scratch(env.dbm_ctx(), scratch, synth, &actual_ty);
        }
        // 2. Unwrap `Expr::Wrap { args: [payload], .. }` and seed record fields on `synth._`.
        let (inner, target) = match &node.value {
            Expr::Wrap { args, .. } if args.len() == 1 => {
                let mut inner_place = synth.clone();
                inner_place.path.push(crate::solver::PathStep::Inner);
                (args.first().map_or(expr, |a| a.value), inner_place)
            }
            _ => (expr, synth.clone()),
        };
        let inner_node = ast.expr(inner);
        match &inner_node.value {
            Expr::Record { fields, spread, .. } => {
                if let Some(sp) = spread
                    && let Some(sp_place) = self.resolve_place(env, *sp)
                    && let Some(sp_ty) = self
                        .types
                        .get(&ast.expr(*sp).span)
                        .map(|t| self.normalize(t).erased_base())
                    && let Ty::Record(sp_fields, _) = sp_ty
                {
                    let explicit: std::collections::HashSet<&str> =
                        fields.iter().map(|f| f.name.value.as_str()).collect();
                    for fname in sp_fields.keys() {
                        if !explicit.contains(fname.as_str()) {
                            let mut dst = target.clone();
                            dst.path.push(crate::solver::PathStep::field(fname));
                            let mut src = sp_place.clone();
                            src.path.push(crate::solver::PathStep::field(fname));
                            scratch.add_eq(Atom::Val(dst.clone()), Atom::Val(src.clone()), 0);
                            scratch.add_eq(Atom::Len(dst), Atom::Len(src), 0);
                        }
                    }
                }
                for field in fields {
                    let mut dst = target.clone();
                    dst.path
                        .push(crate::solver::PathStep::field(&field.name.value));
                    if let Some(val_expr) = field.explicit_value() {
                        self.seed_field_expr_into_scratch(env, scratch, &dst, val_expr);
                    }
                }
            }
            _ => {
                self.seed_field_expr_into_scratch(env, scratch, &target, inner);
            }
        }
    }

    pub(super) fn seed_ty_preds_into_scratch(
        &self,
        dctx: crate::env::DbmCtx<'_>,
        scratch: &mut crate::solver::Dbm,
        place: &crate::solver::Place,
        ty: &Ty,
    ) {
        if let Ty::Refined(base, refs) = ty {
            self.seed_ty_preds_into_scratch(dctx, scratch, place, base);
            for r in refs {
                match r {
                    crate::TypeRefinement::Pred(pred) => {
                        if let Some(inst) =
                            self.instantiate_refinement_pred_on_place(dctx, scratch, place, pred)
                        {
                            scratch.assume(&inst);
                        }
                    }
                    crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                        let subj = LinExpr::Pos {
                            atom: Atom::Len(place.clone()),
                            offset: 0,
                        };
                        if let Some(lo_b) = lo
                            && let Some(lo_lin) = self.bound_expr_to_lin(dctx, scratch, lo_b)
                            && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                        {
                            scratch.assume(&p);
                        }
                        if let Some(hi_b) = hi
                            && let Some(hi_lin) = self.bound_expr_to_lin(dctx, scratch, hi_b)
                            && let Some(p) =
                                LinExpr::compare(if *inclusive { "<=" } else { "<" }, subj, hi_lin)
                        {
                            scratch.assume(&p);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    pub(super) fn seed_field_expr_into_scratch(
        &self,
        env: &Env,
        scratch: &mut crate::solver::Dbm,
        dst: &crate::solver::Place,
        value_expr: ExprId,
    ) {
        let dctx = env.dbm_ctx();
        let val_atom = Atom::Val(dst.clone());
        let len_atom = Atom::Len(dst.clone());
        if let Some(src_place) = self.resolve_place(env, value_expr) {
            scratch.add_eq(val_atom, Atom::Val(src_place.clone()), 0);
            scratch.add_eq(len_atom.clone(), Atom::Len(src_place.clone()), 0);
            if let Some((a, b)) = scratch.find_prod_eq(&Atom::Len(src_place)) {
                scratch.add_prod_eq(len_atom, a, b);
            }
            return;
        }
        self.constrain_expr(dctx, scratch, &val_atom, value_expr);
        if let Some(n) = self.literal_collection_len(env, value_expr) {
            scratch.add_eq(len_atom, Atom::Zero, n as i128);
            return;
        }
        // Check `Array::repeat(v, count)` / `Array::build(count, f)` / any call with `LenEquals` or `[count]T` return!
        let ast = self.ast(env.ctx.file);
        if let Expr::Call { callee, args } = &ast.expr(value_expr).value
            && let Expr::Path(path) = &ast.expr(*callee).value
            && let Some(cid) = self.resolve(path.span)
        {
            let name = self.hir.definition(cid).name.value.as_str();
            let count_expr = match name {
                "repeat" => args.get(1).map(|a| a.value),
                "build" => args.first().map(|a| a.value),
                _ => None,
            };
            if let Some(cnt) = count_expr {
                self.constrain_expr(dctx, scratch, &len_atom, cnt);
                return;
            }
        }
        if let Some(actual_ty) = self
            .types
            .get(&ast.expr(value_expr).span)
            .map(|t| self.normalize(t))
        {
            self.seed_ty_preds_into_scratch(dctx, scratch, dst, &actual_ty);
        }
    }
}
