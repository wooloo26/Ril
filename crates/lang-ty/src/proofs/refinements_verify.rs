use crate::{
    ProofAstArg, Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, ProofPred},
};
use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind};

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
                                    constraint: crate::dbm::FloatConstraint::Ge,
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
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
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
                                if !scratch.entails(&goal) {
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
                                    self.record_via_len_reliance_for_pred(env, &scratch, &goal);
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
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Expr(expr));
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
                                let mut scratch = env.flow.refinements.dbm.clone();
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
                            sub.path.push(crate::dbm::PathStep::Tuple(idx));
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
                                    Atom::Val(crate::dbm::Place::local(def_id)),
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
                            sub.path.push(crate::dbm::PathStep::Field(fname.clone()));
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

    pub(crate) fn verify_ty_refinements_on_atom(
        &mut self,
        env: &mut Env,
        base_dbm: &crate::dbm::Dbm,
        atom: Atom,
        actual_ty: Option<&Ty>,
        expected_ty: &Ty,
        report: super::ProofReport<'_>,
    ) {
        use num_traits::ToPrimitive;
        let super::ProofReport {
            report_span,
            msg_prefix,
            failure_code,
            ..
        } = report;
        if env.flags.shadow || base_dbm.unsat {
            return;
        }
        let norm = self.normalize(expected_ty);
        if let Some(at) = actual_ty
            && self.equiv(env, at, &norm)
        {
            return;
        }
        match &norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    let goal = ProofPred::diff_eq(Some(atom), None, c);
                    if !base_dbm.entails(&goal) {
                        let mut diag = Diagnostic::error(
                            failure_code,
                            report_span,
                            format!("{msg_prefix}: value is not proved equal to {c}"),
                        );
                        self.attach_proof_failure_notes(&mut diag, base_dbm, &goal);
                        self.diagnostics.push(diag);
                    }
                }
            }
            Ty::Refined(base, refs) => {
                self.verify_ty_refinements_on_atom(
                    env,
                    base_dbm,
                    atom.clone(),
                    actual_ty,
                    base,
                    report,
                );
                let mut scratch = base_dbm.clone();
                let subj = LinExpr::Pos {
                    atom: atom.clone(),
                    offset: 0,
                };
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj.clone(),
                                    lin,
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
                        crate::TypeRefinement::SingletonExpr(b) => {
                            if let Some(lin) =
                                self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, b)
                                && let Some(goal) = LinExpr::compare("==", subj.clone(), lin)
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
                        crate::TypeRefinement::ValueUnion(elems) => {
                            let mut disjuncts = Vec::new();
                            for elem in elems {
                                match elem {
                                    crate::ValueUnionMember::Literal(Value::Int(n)) => {
                                        if let Some(c) = n.to_i128()
                                            && let Some(p) = LinExpr::compare(
                                                "==",
                                                subj.clone(),
                                                LinExpr::Const(c),
                                            )
                                        {
                                            disjuncts.push(p);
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
                                            disjuncts.push(ProofPred::and(parts));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !disjuncts.is_empty() {
                                let goal = ProofPred::or(disjuncts);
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
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Atom(atom.clone()));
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(val) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(val);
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
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn verify_ty_refinement_subsumption(
        &mut self,
        env: &mut Env,
        actual_ty: &Ty,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        let norm_actual = self.normalize(actual_ty);
        let norm_expected = self.normalize(expected_ty);
        if self.equiv(env, &norm_actual, &norm_expected) || norm_actual == Ty::Never {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        let sym = scratch.fresh_temp();
        self.constrain_atom_from_ty(env.dbm_ctx(), &mut scratch, &sym, &norm_actual);
        self.verify_ty_refinements_on_atom(
            env,
            &scratch,
            sym,
            Some(&norm_actual),
            &norm_expected,
            super::ProofReport {
                report_span,
                guard_span: report_span,
                msg_prefix,
                failure_code,
            },
        );
    }

    pub(crate) fn verify_compound_assign_refinements(
        &mut self,
        env: &mut Env,
        op: &str,
        left: ExprId,
        right: ExprId,
        expected_ty: &Ty,
        report_span: Span,
    ) {
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        let old_atom = if let Some(place) = self.resolve_place(env, left) {
            Atom::Val(place)
        } else {
            let t = scratch.fresh_temp();
            self.constrain_atom_from_ty(env.dbm_ctx(), &mut scratch, &t, expected_ty);
            t
        };
        let r_atom = self
            .resolve_place(env, right)
            .map(Atom::Val)
            .unwrap_or_else(|| self.expr_to_atom(env.dbm_ctx(), &mut scratch, right));
        let new_atom = scratch.fresh_temp();
        match op {
            "+=" | "-=" => {
                let sign_add = op == "+=";
                if let Some(c) = scratch.exact(&r_atom) {
                    if let Some(delta) = if sign_add { Some(c) } else { c.checked_neg() } {
                        scratch.add_eq(new_atom.clone(), old_atom, delta);
                    }
                } else if sign_add {
                    if let Some(lb) = scratch.lb(&r_atom)
                        && let Some(neg) = lb.checked_neg()
                    {
                        scratch.add_le(old_atom.clone(), new_atom.clone(), neg);
                    }
                    if let Some(ub) = scratch.ub(&r_atom) {
                        scratch.add_le(new_atom.clone(), old_atom, ub);
                    }
                } else {
                    if let Some(lb) = scratch.lb(&r_atom)
                        && let Some(neg) = lb.checked_neg()
                    {
                        scratch.add_le(new_atom.clone(), old_atom.clone(), neg);
                    }
                    if let Some(ub) = scratch.ub(&r_atom) {
                        scratch.add_le(old_atom, new_atom.clone(), ub);
                    }
                }
            }
            _ => {
                // Other compound assignments (*=, /=, %=, bitwise): `new_atom` is unconstrained
                // unless constant-folded, safely rejecting unproved updates.
                if let (Some(lv), Some(rv)) = (scratch.exact(&old_atom), scratch.exact(&r_atom)) {
                    let res = match op {
                        "*=" => lv.checked_mul(rv),
                        "/=" if rv != 0 => lv.checked_div(rv),
                        "%=" if rv != 0 => lv.checked_rem(rv),
                        "&=" => Some(lv & rv),
                        "|=" => Some(lv | rv),
                        "^=" => Some(lv ^ rv),
                        _ => None,
                    };
                    if let Some(v) = res {
                        scratch.add_eq(new_atom.clone(), Atom::Zero, v);
                    }
                }
            }
        }
        self.verify_ty_refinements_on_atom(
            env,
            &scratch,
            new_atom,
            None,
            expected_ty,
            super::ProofReport {
                report_span,
                guard_span: report_span,
                msg_prefix: "assigned value does not satisfy refined type",
                failure_code: Code::E0323,
            },
        );
    }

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

    pub(crate) fn violates_mutable_refinement_invariance(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
        mode: lang_syntax::syntax::Mode,
    ) -> bool {
        let a = self.normalize(actual);
        let b = self.normalize(expected);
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
                    if a_refs
                        .iter()
                        .all(|r| matches!(r, crate::TypeRefinement::ArrayLen { .. })) =>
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

    pub(super) fn is_unstable_live_binding(&self, id: DefinitionId) -> bool {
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
        let subject_place = if let Some(p) = self.resolve_place(env, expr) {
            p
        } else {
            let synth = crate::dbm::Place::local(DefinitionId::SYNTHETIC);
            self.seed_synthetic_subject(env, &mut scratch, &synth, expr);
            synth
        };
        if let Some(goal) = self.instantiate_refinement_pred_on_place(
            env.dbm_ctx(),
            &mut scratch,
            &subject_place,
            pred,
        ) && !scratch.entails(&goal)
        {
            let mut diag = Diagnostic::error(failure_code, report_span, msg_prefix.to_owned());
            self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
            self.diagnostics.push(diag);
        }
    }

    fn seed_synthetic_subject(
        &self,
        env: &Env,
        scratch: &mut crate::dbm::Dbm,
        synth: &crate::dbm::Place,
        expr: ExprId,
    ) {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        // 1. Seed any `TypeRefinement::Pred` / `ArrayLen` / `IntRange` already known on `expr`'s actual type.
        if let Some(actual_ty) = self.types.get(&node.span).map(|t| self.normalize(t)) {
            self.seed_ty_preds_into_scratch(env.dbm_ctx(), scratch, synth, &actual_ty);
        }
        // 2. Unwrap `Expr::Wrap { args: [payload], .. }` and seed record fields directly.
        let inner = match &node.value {
            Expr::Wrap { args, .. } if args.len() == 1 => args.first().map_or(expr, |a| a.value),
            _ => expr,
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
                            let mut dst = synth.clone();
                            dst.path.push(crate::dbm::PathStep::Field(fname.clone()));
                            let mut src = sp_place.clone();
                            src.path.push(crate::dbm::PathStep::Field(fname.clone()));
                            scratch.add_eq(Atom::Val(dst.clone()), Atom::Val(src.clone()), 0);
                            scratch.add_eq(Atom::Len(dst), Atom::Len(src), 0);
                        }
                    }
                }
                for field in fields {
                    let mut dst = synth.clone();
                    dst.path
                        .push(crate::dbm::PathStep::Field(field.name.value.clone()));
                    if let Some(val_expr) = field.value {
                        self.seed_field_expr_into_scratch(env, scratch, &dst, val_expr);
                    }
                }
            }
            _ => {
                self.seed_field_expr_into_scratch(env, scratch, synth, inner);
            }
        }
    }

    fn seed_ty_preds_into_scratch(
        &self,
        dctx: crate::env::DbmCtx<'_>,
        scratch: &mut crate::dbm::Dbm,
        place: &crate::dbm::Place,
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

    fn seed_field_expr_into_scratch(
        &self,
        env: &Env,
        scratch: &mut crate::dbm::Dbm,
        dst: &crate::dbm::Place,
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
        // Check `Array::repeat(v, count)` / `Array::build(count, f)` / any call with `LenEq` or `[count]T` return!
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
