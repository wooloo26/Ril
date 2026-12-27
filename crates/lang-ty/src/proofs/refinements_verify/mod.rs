mod atom;
mod stability;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    solver::{Atom, ProofPred},
};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{Expr, ExprId};

use super::{LinExpr, ProofArgVal};

impl Checker<'_> {
    pub(crate) fn verify_expr_predicate(
        &mut self,
        env: &mut Env,
        pred_expr: ExprId,
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) {
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        if let Some(pred) = self.lower_expr_to_pred(env, &mut scratch, pred_expr)
            && !scratch.entails(&pred)
        {
            let mut diag = Diagnostic::error(Code::E0323, report_span, msg_prefix.to_owned());
            if !self.hir.is_stdlib_file(guard_span.file) {
                diag = diag.with_label(guard_span, "required by this refinement predicate");
            }
            self.attach_proof_failure_notes(&mut diag, &scratch, &pred);
            self.diagnostics.push(diag);
        }
    }

    pub(crate) fn verify_ty_refinements(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
    ) {
        self.verify_ty_refinements_with_code(
            env,
            expr,
            expected_ty,
            report_span,
            msg_prefix,
            Code::E0323,
        );
    }

    pub(crate) fn verify_ty_refinements_with_code(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        use num_traits::ToPrimitive;
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let norm = self.normalize(expected_ty);
        match &norm {
            Ty::Literal(expected_val) => {
                let expr_span = self.ast(env.ctx.file).expr(expr).span;
                if let Some(actual_val) = self.staging.static_values.get(&expr_span) {
                    if actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                crate::render_preview(expected_val),
                                crate::render_preview(actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(expr).value
                    && let Ok(actual_val) = crate::literal(lit)
                {
                    if &actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                crate::render_preview(expected_val),
                                crate::render_preview(&actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Value::Int(n) = expected_val
                    && let Some(c) = n.to_i128()
                {
                    let mut scratch = env.flow.refinements.dbm.clone();
                    let a = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                    let goal = ProofPred::diff_eq(Some(a), None, c);
                    if !scratch.entails(&goal) {
                        let mut diag = Diagnostic::error(
                            failure_code,
                            report_span,
                            format!("{msg_prefix}: value is not proved equal to {c}"),
                        );
                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                        self.diagnostics.push(diag);
                    }
                    return;
                }
                if let Some(actual_ty) = self.types.get(&expr_span)
                    && matches!(self.normalize(actual_ty), Ty::Literal(v) if &v == expected_val)
                {
                    return;
                }
                self.error(
                    failure_code,
                    report_span,
                    format!(
                        "{msg_prefix}: value is not statically proved equal to {}",
                        crate::render_preview(expected_val)
                    ),
                );
            }
            Ty::Refined(base, refs) => {
                self.verify_ty_refinements_with_code(
                    env,
                    expr,
                    base,
                    report_span,
                    msg_prefix,
                    failure_code,
                );
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(rhs) =
                                    self.float_bound_to_atom(env.dbm_ctx(), &mut scratch, lo_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom.clone(),
                                    constraint: crate::solver::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) =
                                    self.float_bound_to_atom(env.dbm_ctx(), &mut scratch, hi_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom,
                                    constraint: if *inclusive {
                                        crate::solver::FloatConstraint::Le
                                    } else {
                                        crate::solver::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let len_atom = scratch.fresh_temp();
                            self.constrain_len_expr(env.dbm_ctx(), &mut scratch, &len_atom, expr);
                            let subj = LinExpr::Pos {
                                atom: len_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails_mut(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: array length does not satisfy '{}'",
                                            norm.display(self.hir)
                                        ),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                } else {
                                    self.record_via_len_reliance_for_pred(env, &mut scratch, &goal);
                                }
                            }
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let expr_span = self.ast(env.ctx.file).expr(expr).span;
                            // Fast path: literal value directly in the union.
                            let lit_val = self
                                .staging
                                .static_values
                                .get(&expr_span)
                                .cloned()
                                .or_else(|| {
                                    if let Expr::Literal(lit) =
                                        &self.ast(env.ctx.file).expr(expr).value
                                    {
                                        crate::literal(lit).ok()
                                    } else {
                                        None
                                    }
                                });
                            if let Some(val) = lit_val {
                                let matched = members.iter().any(|m| match m {
                                    crate::ValueUnionMember::Literal(lv) => lv == &val,
                                    crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let Value::Int(n) = &val else { return false };
                                        let Some(v) = n.to_i128() else { return false };
                                        let lo_ok = match lo {
                                            Some(crate::BoundExpr::Const(l)) => v >= *l,
                                            None => true,
                                            _ => false,
                                        };
                                        let hi_ok = match hi {
                                            Some(crate::BoundExpr::Const(h)) => {
                                                if *inclusive {
                                                    v <= *h
                                                } else {
                                                    v < *h
                                                }
                                            }
                                            None => true,
                                            _ => false,
                                        };
                                        lo_ok && hi_ok
                                    }
                                });
                                if !matched {
                                    self.error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: literal {} is not in '{}'",
                                            crate::render(&val),
                                            norm.display(self.hir)
                                        ),
                                    );
                                }
                                continue;
                            }
                            if let Some(actual_ty) = self.types.get(&expr_span)
                                && self.normalize(actual_ty) == norm
                            {
                                continue;
                            }
                            // Integer range/literal union via DBM.
                            if **base == Ty::Int {
                                let mut scratch = env.flow.refinements.dbm.clone();
                                let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                                let subj = LinExpr::Pos {
                                    atom: val_atom,
                                    offset: 0,
                                };
                                let mut disj = Vec::new();
                                for m in members {
                                    match m {
                                        crate::ValueUnionMember::Literal(Value::Int(n)) => {
                                            if let Some(c) = n.to_i128()
                                                && let Some(p) = LinExpr::compare(
                                                    "==",
                                                    subj.clone(),
                                                    LinExpr::Const(c),
                                                )
                                            {
                                                disj.push(p);
                                            }
                                        }
                                        crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                            let mut parts = Vec::new();
                                            if let Some(lo_b) = lo
                                                && let Some(lo_lin) = self.bound_expr_to_lin(
                                                    env.dbm_ctx(),
                                                    &mut scratch,
                                                    lo_b,
                                                )
                                                && let Some(p) =
                                                    LinExpr::compare("<=", lo_lin, subj.clone())
                                            {
                                                parts.push(p);
                                            }
                                            if let Some(hi_b) = hi
                                                && let Some(hi_lin) = self.bound_expr_to_lin(
                                                    env.dbm_ctx(),
                                                    &mut scratch,
                                                    hi_b,
                                                )
                                                && let Some(p) = LinExpr::compare(
                                                    if *inclusive { "<=" } else { "<" },
                                                    subj.clone(),
                                                    hi_lin,
                                                )
                                            {
                                                parts.push(p);
                                            }
                                            if !parts.is_empty() {
                                                disj.push(ProofPred::and(parts));
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                if !disj.is_empty() {
                                    let goal = ProofPred::or(disj);
                                    if !scratch.entails(&goal) {
                                        let mut diag = Diagnostic::error(
                                            failure_code,
                                            report_span,
                                            format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                        );
                                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                        self.diagnostics.push(diag);
                                    }
                                    continue;
                                }
                            }
                            self.error(
                                failure_code,
                                report_span,
                                format!(
                                    "{msg_prefix}: value is not statically proved in '{}'",
                                    norm.display(self.hir)
                                ),
                            );
                        }
                        crate::TypeRefinement::SingletonExpr(bound) => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            if let Some(rhs) =
                                self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, bound)
                                && let Some(goal) = LinExpr::compare("==", subj, rhs)
                                && !scratch.entails(&goal)
                            {
                                let mut diag = Diagnostic::error(
                                    failure_code,
                                    report_span,
                                    format!(
                                        "{msg_prefix}: value is not proved equal to '{}'",
                                        norm.display(self.hir)
                                    ),
                                );
                                self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                self.diagnostics.push(diag);
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let expected_pred = match pred {
                                crate::BoolSingletonPred::Has { container, key } => {
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    self.key_expr_to_atom(eval_env.dbm_ctx(), &mut scratch, *key)
                                        .map(|ka| ProofPred::Contains {
                                            container: Atom::Val(container.clone()),
                                            key: ka,
                                            negated: false,
                                        })
                                }
                                crate::BoolSingletonPred::Expr(expr_id) => {
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    self.lower_expr_to_pred(&eval_env, &mut scratch, *expr_id)
                                }
                                crate::BoolSingletonPred::Named { tf_id, value_args } => {
                                    let mut arg_vals = Vec::with_capacity(value_args.len());
                                    let mut ok = true;
                                    for opt in value_args {
                                        if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                            arg_vals.push(v);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok {
                                        self.lower_and_instantiate_proof(
                                            env,
                                            &mut scratch,
                                            *tf_id,
                                            &arg_vals,
                                        )
                                        .ok()
                                        .flatten()
                                    } else {
                                        None
                                    }
                                }
                            };
                            if let Some(p) = expected_pred
                                && let Some(actual_pred) =
                                    self.lower_expr_to_pred(env, &mut scratch, expr)
                            {
                                let not_p = p.negate();
                                let not_actual = actual_pred.negate();
                                let goal = ProofPred::or(vec![
                                    ProofPred::and(vec![actual_pred, p]),
                                    ProofPred::and(vec![not_actual, not_p]),
                                ]);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            span,
                            ..
                        } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let subject_val = if let Some(call_proofs) =
                                env.flow.refinements.call_proofs.get(&expr).cloned()
                            {
                                let ret_place =
                                    crate::solver::Place::local(lang_hir::DefinitionId::SYNTHETIC);
                                scratch.project_out(|a| match a {
                                    Atom::Val(p)
                                    | Atom::Len(p)
                                    | Atom::EntryVal(p)
                                    | Atom::EntryLen(p) => {
                                        p.root == lang_hir::DefinitionId::SYNTHETIC
                                    }
                                    _ => false,
                                });
                                let mut seeded = false;
                                for cp in &call_proofs {
                                    if cp.is_payload {
                                        continue;
                                    }
                                    if let Some(pred) =
                                        super::instantiate_call_return_pred(&cp.pred, &ret_place)
                                    {
                                        scratch.assume(&pred);
                                        seeded = true;
                                    }
                                }
                                if seeded {
                                    ProofArgVal::Place(ret_place)
                                } else {
                                    ProofArgVal::Expr(expr)
                                }
                            } else {
                                ProofArgVal::Expr(expr)
                            };
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(subject_val);
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                self.verify_proof_obligation_with_scratch_code(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                    super::ProofReport {
                                        report_span,
                                        guard_span: *span,
                                        msg_prefix,
                                        failure_code,
                                    },
                                );
                            }
                        }
                        crate::TypeRefinement::ExprGuard {
                            file,
                            expr: pred_expr,
                            span,
                        } => {
                            let prev_file = std::mem::replace(&mut env.ctx.file, *file);
                            self.verify_expr_predicate(
                                env,
                                *pred_expr,
                                report_span,
                                *span,
                                msg_prefix,
                            );
                            env.ctx.file = prev_file;
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            self.verify_refinement_pred_on_expr(
                                env,
                                expr,
                                pred,
                                report_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            Ty::Tuple(expected_items) => {
                if let Expr::Tuple(expr_items) = self.ast(env.ctx.file).expr(expr).value.clone() {
                    for (item_expr, expected_member) in expr_items.iter().zip(expected_items) {
                        if Self::ty_contains_refinement(&expected_member.ty) {
                            let item_span = self.ast(env.ctx.file).expr(*item_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                *item_expr,
                                &expected_member.ty,
                                item_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                } else {
                    let expr_span = self.ast(env.ctx.file).expr(expr).span;
                    let actual_items = self.types.get(&expr_span).cloned().and_then(|t| {
                        if let Ty::Tuple(items) = self.normalize(&t) {
                            Some(items)
                        } else {
                            None
                        }
                    });
                    let base_place = self.resolve_place(env, expr);
                    for (idx, expected_member) in expected_items.iter().enumerate() {
                        if !Self::ty_contains_refinement(&expected_member.ty) {
                            continue;
                        }
                        if let Some(ref p) = base_place {
                            let mut sub = p.clone();
                            sub.path.push(crate::solver::PathStep::Tuple(idx));
                            self.verify_ty_refinements_on_atom(
                                env,
                                &env.flow.refinements.dbm.clone(),
                                Atom::Val(sub),
                                actual_items.as_ref().and_then(|v| v.get(idx)).map(|m| &m.ty),
                                &expected_member.ty,
                                super::ProofReport {
                                    report_span,
                                    guard_span: report_span,
                                    msg_prefix,
                                    failure_code,
                                },
                            );
                        } else if let Some(actual_m) =
                            actual_items.as_ref().and_then(|v| v.get(idx))
                        {
                            self.verify_ty_refinement_subsumption(
                                env,
                                &actual_m.ty,
                                &expected_member.ty,
                                report_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            Ty::Record(expected_fields, _) => {
                if let Expr::Record { fields, .. } = self.ast(env.ctx.file).expr(expr).value.clone()
                {
                    for field in &fields {
                        if let Some(expected_member) = expected_fields.get(&field.name.value)
                            && Self::ty_contains_refinement(&expected_member.ty)
                        {
                            if let Some(val_expr) = field.value {
                                let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                                self.verify_ty_refinements_with_code(
                                    env,
                                    val_expr,
                                    &expected_member.ty,
                                    val_span,
                                    msg_prefix,
                                    failure_code,
                                );
                            } else if let Some(def_id) = self.resolve(field.name.span) {
                                let actual_ty = self.types.get(&field.name.span).cloned();
                                let dbm = env.flow.refinements.dbm.clone();
                                self.verify_ty_refinements_on_atom(
                                    env,
                                    &dbm,
                                    Atom::Val(crate::solver::Place::local(def_id)),
                                    actual_ty.as_ref(),
                                    &expected_member.ty,
                                    super::ProofReport {
                                        report_span: field.name.span,
                                        guard_span: field.name.span,
                                        msg_prefix,
                                        failure_code,
                                    },
                                );
                            }
                        }
                    }
                } else {
                    let expr_span = self.ast(env.ctx.file).expr(expr).span;
                    let actual_fields = self.types.get(&expr_span).cloned().and_then(|t| {
                        if let Ty::Record(fields, _) = self.normalize(&t) {
                            Some(fields)
                        } else {
                            None
                        }
                    });
                    let base_place = self.resolve_place(env, expr);
                    for (fname, expected_member) in expected_fields {
                        if !Self::ty_contains_refinement(&expected_member.ty) {
                            continue;
                        }
                        if let Some(ref p) = base_place {
                            let mut sub = p.clone();
                            sub.path.push(crate::solver::PathStep::field(fname));
                            let dbm = env.flow.refinements.dbm.clone();
                            self.verify_ty_refinements_on_atom(
                                env,
                                &dbm,
                                Atom::Val(sub),
                                actual_fields.as_ref().and_then(|m| m.get(fname)).map(|m| &m.ty),
                                &expected_member.ty,
                                super::ProofReport {
                                    report_span,
                                    guard_span: report_span,
                                    msg_prefix,
                                    failure_code,
                                },
                            );
                        } else if let Some(actual_m) =
                            actual_fields.as_ref().and_then(|m| m.get(fname))
                        {
                            self.verify_ty_refinement_subsumption(
                                env,
                                &actual_m.ty,
                                &expected_member.ty,
                                report_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            Ty::Adt(expected_adt)
                if expected_adt.arguments.iter().any(|a| {
                    matches!(a, crate::GenericValue::Type(t) if Self::ty_contains_refinement(t))
                }) =>
            {
                let expr_span = self.ast(env.ctx.file).expr(expr).span;
                // Direct `Some(e)` / `Ok(e)` / `Err(e)` constructor calls: verify payload expr directly.
                if let Expr::Call { callee, args } = self.ast(env.ctx.file).expr(expr).value.clone()
                    && let Expr::Path(path) = &self.ast(env.ctx.file).expr(callee).value
                    && let Some(vid) = self.resolve(path.span)
                    && let lang_hir::DefinitionKind::Variant(_) = self.hir.definition(vid).kind
                    && let Some(arg) = args.first()
                {
                    let vname = self.hir.definition(vid).name.value.as_str();
                    let expected_payload = if norm.is_option(self.hir) && vname == "Some" {
                        expected_adt.arguments.first().and_then(|a| match a {
                            crate::GenericValue::Type(t) => Some(t),
                            _ => None,
                        })
                    } else if norm.is_result(self.hir) && vname == "Ok" {
                        expected_adt.arguments.first().and_then(|a| match a {
                            crate::GenericValue::Type(t) => Some(t),
                            _ => None,
                        })
                    } else if norm.is_result(self.hir) && vname == "Err" {
                        expected_adt.arguments.get(1).and_then(|a| match a {
                            crate::GenericValue::Type(t) => Some(t),
                            _ => None,
                        })
                    } else {
                        None
                    };
                    if let Some(ep) = expected_payload
                        && Self::ty_contains_refinement(ep)
                    {
                        let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                        self.verify_ty_refinements_with_code(
                            env,
                            arg.value,
                            ep,
                            arg_span,
                            msg_prefix,
                            failure_code,
                        );
                    }
                } else if let Some(actual_ty) = self.types.get(&expr_span).cloned()
                    && let Ty::Adt(actual_adt) = self.normalize(&actual_ty)
                    && actual_adt.definition == expected_adt.definition
                {
                    for (a_arg, e_arg) in actual_adt
                        .arguments
                        .iter()
                        .zip(&expected_adt.arguments)
                    {
                        if let (
                            crate::GenericValue::Type(at),
                            crate::GenericValue::Type(et),
                        ) = (a_arg, e_arg)
                            && Self::ty_contains_refinement(et)
                        {
                            self.verify_ty_refinement_subsumption(
                                env,
                                at,
                                et,
                                report_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
