use std::collections::HashMap;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::FileId;
use lang_syntax::syntax::{self, Expr, ExprId};
use num_traits::ToPrimitive;

use crate::{
    Value,
    check::{Checker, Env},
    env::DbmCtx,
    solver::{Atom, Dbm, FloatConstraint, KeyConst, Place, ProofPred},
};

use super::{LinExpr, ReturnAtom, ReturnPredExt};

impl Checker<'_> {
    pub(crate) fn lower_expr_to_pred(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<ProofPred<Atom>> {
        let dctx = env.dbm_ctx();
        let node_val = self.ast(dctx.file).expr(expr).value.clone();
        match &node_val {
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::Bool(true) => Some(ProofPred::True),
                Value::Bool(false) => Some(ProofPred::False),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "!" => {
                Some(self.lower_expr_to_pred(env, dbm, *value)?.negate())
            }
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Some(ProofPred::and(vec![
                    self.lower_expr_to_pred(env, dbm, *left)?,
                    self.lower_expr_to_pred(env, dbm, *right)?,
                ])),
                "||" => Some(ProofPred::or(vec![
                    self.lower_expr_to_pred(env, dbm, *left)?,
                    self.lower_expr_to_pred(env, dbm, *right)?,
                ])),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    if let (Some(l), Some(r)) = (
                        self.lower_proof_expr_to_lin(dctx, dbm, *left),
                        self.lower_proof_expr_to_lin(dctx, dbm, *right),
                    ) {
                        return LinExpr::compare(&op.value, l, r);
                    }
                    if op.value == "=="
                        && self.is_int_expr_in(dctx.file, *left)
                        && self.is_int_expr_in(dctx.file, *right)
                        && let Some(predicate) =
                            super::product_equality(self.ast(dctx.file), *left, *right, |factor| {
                                Some(self.expr_to_atom(dctx, dbm, factor))
                            })
                    {
                        return Some(predicate);
                    }
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let ast = self.ast(dctx.file);
                        let align_pair = |e: ExprId| -> Option<(Atom, u64)> {
                            let Expr::Binary {
                                op: bop,
                                left: bl,
                                right: br,
                            } = &ast.expr(e).value
                            else {
                                return None;
                            };
                            if bop.value == "&" {
                                let (place, c) = if let (Some(p), Some(c)) = (
                                    self.resolve_place_in(dctx.file, *bl),
                                    self.const_int_in_dbm(dctx, dbm, *br),
                                ) {
                                    (p, c)
                                } else if let (Some(c), Some(p)) = (
                                    self.const_int_in_dbm(dctx, dbm, *bl),
                                    self.resolve_place_in(dctx.file, *br),
                                ) {
                                    (p, c)
                                } else {
                                    return None;
                                };
                                let mask = u64::try_from(c).ok()?;
                                if mask > 0 && mask.checked_add(1).is_some_and(u64::is_power_of_two)
                                {
                                    return Some((Atom::Val(place), mask));
                                }
                            } else if bop.value == "%"
                                && let (Some(p), Some(k)) = (
                                    self.resolve_place_in(dctx.file, *bl),
                                    self.const_int_in_dbm(dctx, dbm, *br),
                                )
                            {
                                let pow2 = u64::try_from(k).ok()?;
                                if pow2 >= 2 && pow2.is_power_of_two() {
                                    return Some((Atom::Val(p), pow2 - 1));
                                }
                            }
                            None
                        };
                        let matched = if self.const_int_in_dbm(dctx, dbm, *right) == Some(0) {
                            align_pair(*left)
                        } else if self.const_int_in_dbm(dctx, dbm, *left) == Some(0) {
                            align_pair(*right)
                        } else {
                            None
                        };
                        if let Some((atom, mask)) = matched {
                            return Some(ProofPred::Aligned {
                                atom,
                                mask,
                                negated: op.value == "!=",
                            });
                        }
                    }
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let is_float_zero = |e: ExprId, dbm: &mut Dbm| -> bool {
                            matches!(
                                self.key_expr_to_atom(dctx, dbm, e),
                                Some(Atom::KeyConst(KeyConst::F64(bits))) if f64::from_bits(bits) == 0.0
                            ) || matches!(
                                self.key_expr_to_atom(dctx, dbm, e),
                                Some(Atom::KeyConst(KeyConst::F32(bits))) if f32::from_bits(bits) == 0.0
                            )
                        };
                        let ast = self.ast(dctx.file);
                        let self_sub_place = |e: ExprId| -> Option<Place> {
                            if let Expr::Binary {
                                op: sub_op,
                                left: sl,
                                right: sr,
                            } = &ast.expr(e).value
                                && sub_op.value == "-"
                                && let (Some(lp), Some(rp)) = (
                                    self.resolve_place_in(dctx.file, *sl),
                                    self.resolve_place_in(dctx.file, *sr),
                                )
                                && lp == rp
                            {
                                return Some(lp);
                            }
                            None
                        };
                        let finite_place = if is_float_zero(*right, dbm) {
                            self_sub_place(*left)
                        } else if is_float_zero(*left, dbm) {
                            self_sub_place(*right)
                        } else {
                            None
                        };
                        if let Some(fp) = finite_place {
                            return Some(ProofPred::FloatBound {
                                atom: Atom::Val(fp),
                                constraint: FloatConstraint::Finite,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                        if let (Some(lp), Some(rp)) = (
                            self.resolve_place_in(dctx.file, *left),
                            self.resolve_place_in(dctx.file, *right),
                        ) && lp == rp
                            && self
                                .types
                                .get(&ast.expr(*left).span)
                                .is_some_and(|t| self.is_float_scalar_in(dctx.generics, t))
                        {
                            return Some(ProofPred::FloatBound {
                                atom: Atom::Val(lp),
                                constraint: FloatConstraint::NonNaN,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                    }
                    if matches!(op.value.as_str(), "==" | "!=")
                        && let (Some(l), Some(r)) = (
                            self.lower_expr_to_pred(env, dbm, *left),
                            self.lower_expr_to_pred(env, dbm, *right),
                        )
                    {
                        return Some(if op.value == "==" {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.negate(), r.clone()]),
                                ProofPred::or(vec![l, r.negate()]),
                            ])
                        } else {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.clone(), r.clone()]),
                                ProofPred::or(vec![l.negate(), r.negate()]),
                            ])
                        });
                    }
                    None
                }
                _ => None,
            },
            Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    if let Some(v_lin) = self.lower_proof_expr_to_lin(dctx, dbm, *value) {
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_lin = self.lower_proof_expr_to_lin(dctx, dbm, *lo)?;
                            parts.push(LinExpr::compare(">=", v_lin.clone(), lo_lin)?);
                        }
                        if let Some(hi) = end {
                            let hi_lin = self.lower_proof_expr_to_lin(dctx, dbm, *hi)?;
                            let op = if *inclusive { "<=" } else { "<" };
                            parts.push(LinExpr::compare(op, v_lin, hi_lin)?);
                        }
                        return Some(ProofPred::and(parts));
                    }
                    if let Some(v_place) = self.resolve_place_in(dctx.file, *value) {
                        let atom = Atom::Val(v_place);
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_atom = self.key_expr_to_atom(dctx, dbm, *lo)?;
                            parts.push(ProofPred::FloatBound {
                                atom: atom.clone(),
                                constraint: FloatConstraint::Ge,
                                rhs: Some(lo_atom),
                                negated: false,
                            });
                        }
                        if let Some(hi) = end {
                            let hi_atom = self.key_expr_to_atom(dctx, dbm, *hi)?;
                            parts.push(ProofPred::FloatBound {
                                atom,
                                constraint: if *inclusive {
                                    FloatConstraint::Le
                                } else {
                                    FloatConstraint::Lt
                                },
                                rhs: Some(hi_atom),
                                negated: false,
                            });
                        }
                        if !parts.is_empty() {
                            return Some(ProofPred::and(parts));
                        }
                    }
                    None
                }
                syntax::InTarget::Expr(target_expr) => {
                    if let Expr::Path(tpath) = &self.ast(dctx.file).expr(*target_expr).value
                        && let Some(pred_tf_id) = self.hir.resolve_static_proof_guard(tpath)
                    {
                        let arg_vals = vec![super::ProofArgVal::Expr(*value)];
                        if let Ok(Some(pred)) =
                            self.lower_and_instantiate_proof(env, dbm, pred_tf_id, &arg_vals)
                        {
                            return Some(pred);
                        }
                    }
                    let c_place = self.resolve_place_in(dctx.file, *target_expr)?;
                    let k_atom = self.key_expr_to_atom(dctx, dbm, *value)?;
                    Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    })
                }
            },
            Expr::Call { callee, args } => {
                if let Some(proofs) = dctx.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload || !cp.pred.mentions_subject_as_bool() {
                            continue;
                        }
                        let p_true = cp.pred.subst_subject_bool(true);
                        let p_false = cp.pred.subst_subject_bool(false);
                        if p_true != ProofPred::True
                            && p_false == p_true.negate()
                            && let Some(pred) = p_true.map_atoms(&mut |ra| match ra {
                                ReturnAtom::Caller(a) => Some(a.clone()),
                                _ => None,
                            })
                        {
                            return Some(pred);
                        }
                    }
                }
                if let Expr::Path(path) = &self.ast(dctx.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::IsTag)
                    && let [x_arg, tag_arg] = args.as_slice()
                    && let Some(x_place) = self.resolve_place_in(dctx.file, x_arg.value)
                    && let Some(Atom::KeyConst(KeyConst::Str(tag))) =
                        self.key_expr_to_atom(dctx, dbm, tag_arg.value)
                {
                    return Some(ProofPred::IsTag {
                        target: Atom::Val(x_place),
                        tag,
                        negated: false,
                    });
                }
                None
            }
            Expr::Path(path) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(dctx.file, expr)
                    && intr == Intrinsic::IsTag
                    && let [x_arg, tag_arg] = val_args.as_slice()
                    && let Some(x_place) = self.resolve_place_in(dctx.file, *x_arg)
                    && let Some(Atom::KeyConst(KeyConst::Str(tag))) =
                        self.key_expr_to_atom(dctx, dbm, *tag_arg)
                {
                    return Some(ProofPred::IsTag {
                        target: Atom::Val(x_place),
                        tag,
                        negated: false,
                    });
                }
                if let Some((tf_id, args)) = self.extract_where_proof(path) {
                    let arg_vals: Vec<super::ProofArgVal> =
                        args.into_iter().map(super::ast_arg_to_proof_val).collect();
                    if let Ok(Some(pred)) =
                        self.lower_and_instantiate_proof(env, dbm, tf_id, &arg_vals)
                    {
                        return Some(pred);
                    }
                }
                if let Some(id) = self.resolve(path.span)
                    && let Some(Value::Bool(b)) = self.static_constant_value(id)
                {
                    return Some(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    });
                }
                self.resolve_place_in(dctx.file, expr)
                    .map(|p| ProofPred::Bool {
                        atom: Atom::Val(p),
                        negated: false,
                    })
            }
            Expr::Member { safe: false, .. } | Expr::Raw { safe: false, .. } => self
                .resolve_place_in(dctx.file, expr)
                .map(|p| ProofPred::Bool {
                    atom: Atom::Val(p),
                    negated: false,
                }),
            _ => None,
        }
    }

    pub(super) fn lower_proof_expr_to_lin(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<LinExpr<Atom>> {
        let ast = self.ast(dctx.file);
        let span = ast.expr(expr).span;
        if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Some(LinExpr::Const(c));
        }
        match &ast.expr(expr).value {
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::Int(n) => n.to_i128().map(LinExpr::Const),
                _ => None,
            },
            Expr::Path(path) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(dctx.file, expr)
                    && let Some(p) = self.resolve_place_in(dctx.file, inner_arg)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(LinExpr::Pos {
                        atom: Atom::EntryLen(p),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(dctx.file, expr) {
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.resolve_place_in(dctx.file, *arg)
                    {
                        dbm.ensure_atom(Atom::EntryVal(p.clone()));
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        if let Some((_, Intrinsic::Pre, inner_args)) =
                            self.erased_type_fn_call(dctx.file, *arg)
                            && let [inner_arg] = inner_args.as_slice()
                            && let Some(p) = self.resolve_place_in(dctx.file, *inner_arg)
                        {
                            dbm.ensure_atom(Atom::EntryLen(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::EntryLen(p),
                                offset: 0,
                            });
                        }
                        if let Some(p) = self.resolve_place_in(dctx.file, *arg) {
                            dbm.ensure_atom(Atom::Len(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(dctx, dbm, &t, *arg);
                        return Some(LinExpr::Pos { atom: t, offset: 0 });
                    }
                }
                if let Some(id) = self.resolve(path.span)
                    && let Some(Value::Int(n)) = self.static_constant_value(id)
                    && let Some(c) = n.to_i128()
                {
                    return Some(LinExpr::Const(c));
                }
                if !self.is_int_expr_in(dctx.file, expr) {
                    return None;
                }
                let p = self.resolve_place_in(dctx.file, expr)?;
                dbm.ensure_atom(Atom::Val(p.clone()));
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Member { safe: false, .. } => {
                if !self.is_int_expr_in(dctx.file, expr) {
                    return None;
                }
                let p = self.resolve_place_in(dctx.file, expr)?;
                dbm.ensure_atom(Atom::Val(p.clone()));
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Call { callee, args } => {
                let call_span = ast.expr(expr).span;
                if let Some(Value::Int(n)) = self.staging.static_values.get(&call_span)
                    && let Some(c) = n.to_i128()
                {
                    return Some(LinExpr::Const(c));
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                        && let [arg] = args.as_slice()
                        && let Some(p) = self.resolve_place_in(dctx.file, arg.value)
                    {
                        dbm.ensure_atom(Atom::EntryVal(p.clone()));
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    ) && let [arg] = args.as_slice()
                    {
                        if let Expr::Call {
                            callee: inner_callee,
                            args: inner_args,
                        } = &ast.expr(arg.value).value
                            && let Expr::Path(inner_path) = &ast.expr(*inner_callee).value
                            && let Some(inner_id) = self.resolve(inner_path.span)
                            && self.hir.intrinsic(inner_id) == Some(Intrinsic::Pre)
                            && let [inner_arg] = inner_args.as_slice()
                            && let Some(p) = self.resolve_place_in(dctx.file, inner_arg.value)
                        {
                            dbm.ensure_atom(Atom::EntryLen(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::EntryLen(p),
                                offset: 0,
                            });
                        }
                        if let Some(p) = self.resolve_place_in(dctx.file, arg.value) {
                            dbm.ensure_atom(Atom::Len(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(dctx, dbm, &t, arg.value);
                        return Some(LinExpr::Pos { atom: t, offset: 0 });
                    }
                }
                None
            }
            Expr::Raw { safe: false, .. } => {
                if self.is_int_expr_in(dctx.file, expr)
                    && let Some(p) = self.resolve_place_in(dctx.file, expr)
                {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(LinExpr::Pos {
                        atom: Atom::Val(p),
                        offset: 0,
                    });
                }
                None
            }
            Expr::Unary { op, value } if op.value == "-" => {
                self.lower_proof_expr_to_lin(dctx, dbm, *value)?.neg()
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_proof_expr_to_lin(dctx, dbm, *left)?;
                let r = self.lower_proof_expr_to_lin(dctx, dbm, *right)?;
                if op.value == "+" { l.add(r) } else { l.sub(r) }
            }
            Expr::Binary { op, .. }
                if matches!(op.value.as_str(), "/" | "%")
                    && self.is_int_expr_in(dctx.file, expr) =>
            {
                Some(LinExpr::Pos {
                    atom: self.expr_to_atom(dctx, dbm, expr),
                    offset: 0,
                })
            }
            Expr::Binary { op, left, right } if op.value == "*" => {
                if self
                    .hir
                    .references_within(span)
                    .any(|(_, id)| self.staging.meta_parameters.contains(&id))
                {
                    let atom = self.expr_to_atom(dctx, dbm, expr);
                    return Some(LinExpr::Pos { atom, offset: 0 });
                }
                let left = self.lower_proof_expr_to_lin(dctx, dbm, *left)?;
                let right = self.lower_proof_expr_to_lin(dctx, dbm, *right)?;
                match (left, right) {
                    (LinExpr::Const(factor), other) | (other, LinExpr::Const(factor)) => {
                        other.scale(factor)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn lower_callee_expr_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        def_file: FileId,
        expr: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, crate::BoundExpr>,
    ) -> Option<ProofPred<Atom>> {
        let ast = self.ast(def_file);
        match &ast.expr(expr).value {
            Expr::Literal(literal) => match crate::literal(literal).ok()? {
                Value::Bool(true) => Some(ProofPred::True),
                Value::Bool(false) => Some(ProofPred::False),
                _ => None,
            },
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => {
                    let l = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *left,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    let r = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *right,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    Some(ProofPred::and(vec![l, r]))
                }
                "||" => {
                    let l = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *left,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    let r = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *right,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    Some(ProofPred::or(vec![l, r]))
                }
                "<" | "<=" | ">" | ">=" | "==" | "!=" => {
                    let mut lower = |operand| {
                        self.lower_callee_lin(
                            env,
                            dbm,
                            def_file,
                            operand,
                            formal_to_caller,
                            bound_subst,
                        )
                    };
                    if let (Some(left), Some(right)) = (lower(*left), lower(*right)) {
                        return LinExpr::compare(&op.value, left, right);
                    }
                    if op.value != "==" {
                        return None;
                    }
                    super::product_equality(ast, *left, *right, |factor| {
                        match self.lower_callee_lin(
                            env,
                            dbm,
                            def_file,
                            factor,
                            formal_to_caller,
                            bound_subst,
                        )? {
                            LinExpr::Pos { atom, offset: 0 } => Some(atom),
                            LinExpr::Const(value) => {
                                let atom = dbm.fresh_temp();
                                dbm.add_eq(atom.clone(), Atom::Zero, value);
                                Some(atom)
                            }
                            _ => None,
                        }
                    })
                }
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "!" => {
                let inner = self.lower_callee_expr_pred(
                    env,
                    dbm,
                    def_file,
                    *value,
                    formal_to_caller,
                    bound_subst,
                )?;
                Some(inner.negate())
            }
            Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let v_lin = self.lower_callee_lin(
                        env,
                        dbm,
                        def_file,
                        *value,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    let mut parts = Vec::new();
                    if let Some(lo) = start {
                        let lo_lin = self.lower_callee_lin(
                            env,
                            dbm,
                            def_file,
                            *lo,
                            formal_to_caller,
                            bound_subst,
                        )?;
                        parts.push(LinExpr::compare(">=", v_lin.clone(), lo_lin)?);
                    }
                    if let Some(hi) = end {
                        let hi_lin = self.lower_callee_lin(
                            env,
                            dbm,
                            def_file,
                            *hi,
                            formal_to_caller,
                            bound_subst,
                        )?;
                        let op = if *inclusive { "<=" } else { "<" };
                        parts.push(LinExpr::compare(op, v_lin, hi_lin)?);
                    }
                    if parts.is_empty() {
                        None
                    } else {
                        Some(ProofPred::and(parts))
                    }
                }
                syntax::InTarget::Expr(target_expr) => {
                    let c_place =
                        self.callee_place_to_caller(env, def_file, *target_expr, formal_to_caller)?;
                    let k_atom = match &ast.expr(*value).value {
                        Expr::Path(path) => {
                            let id = self.resolve(path.span)?;
                            if let Some(&caller_e) = formal_to_caller.get(&id) {
                                self.key_expr_to_atom(env.dbm_ctx(), dbm, caller_e)?
                            } else {
                                self.key_expr_to_atom(
                                    crate::env::DbmCtx {
                                        file: def_file,
                                        ..env.dbm_ctx()
                                    },
                                    dbm,
                                    *value,
                                )?
                            }
                        }
                        Expr::Literal(_) => self.key_expr_to_atom(
                            crate::env::DbmCtx {
                                file: def_file,
                                ..env.dbm_ctx()
                            },
                            dbm,
                            *value,
                        )?,
                        _ => Atom::Val(self.callee_place_to_caller(
                            env,
                            def_file,
                            *value,
                            formal_to_caller,
                        )?),
                    };
                    Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    })
                }
            },
            _ => None,
        }
    }

    pub(super) fn lower_callee_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        def_file: FileId,
        expr: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, crate::BoundExpr>,
    ) -> Option<LinExpr<Atom>> {
        let ast = self.ast(def_file);
        if let Some(Value::Int(value)) = self.staging.static_values.get(&ast.expr(expr).span) {
            return value.to_i128().map(LinExpr::Const);
        }
        match &ast.expr(expr).value {
            Expr::Literal(lit) => {
                if let Ok(Value::Int(n)) = crate::literal(lit) {
                    return n.to_i128().map(LinExpr::Const);
                }
                None
            }
            Expr::Path(path) => {
                if let Some((_, Intrinsic::ProofLen, val_args)) =
                    self.erased_type_fn_call(def_file, expr)
                    && let [arg] = val_args.as_slice()
                {
                    if let Some((_, Intrinsic::Pre, pre_args)) =
                        self.erased_type_fn_call(def_file, *arg)
                        && let [pre_arg] = pre_args.as_slice()
                        && let Some(place) =
                            self.callee_place_to_caller(env, def_file, *pre_arg, formal_to_caller)
                    {
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryLen(place),
                            offset: 0,
                        });
                    }
                    if let Expr::Path(arg_path) = &ast.expr(*arg).value
                        && let Some(arg_id) = self.resolve(arg_path.span)
                        && let Some(&caller_e) = formal_to_caller.get(&arg_id)
                    {
                        let len_atom = dbm.fresh_temp();
                        self.constrain_len_expr(env.dbm_ctx(), dbm, &len_atom, caller_e);
                        return Some(LinExpr::Pos {
                            atom: len_atom,
                            offset: 0,
                        });
                    }
                    let place =
                        self.callee_place_to_caller(env, def_file, *arg, formal_to_caller)?;
                    return Some(LinExpr::Pos {
                        atom: Atom::Len(place),
                        offset: 0,
                    });
                }
                if let Some((_, Intrinsic::Pre, pre_args)) =
                    self.erased_type_fn_call(def_file, expr)
                    && let [pre_arg] = pre_args.as_slice()
                    && let Some(place) =
                        self.callee_place_to_caller(env, def_file, *pre_arg, formal_to_caller)
                {
                    return Some(LinExpr::Pos {
                        atom: Atom::EntryVal(place),
                        offset: 0,
                    });
                }
                let id = self.resolve(path.span)?;
                if let Some(b) = bound_subst.get(&id) {
                    return self.bound_expr_to_lin(env.dbm_ctx(), dbm, b);
                }
                if let Some(Value::Int(value)) = self.static_constant_value(id) {
                    return value.to_i128().map(LinExpr::Const);
                }
                if let Some(&caller_e) = formal_to_caller.get(&id) {
                    let a = self.expr_to_atom(env.dbm_ctx(), dbm, caller_e);
                    return Some(LinExpr::Pos { atom: a, offset: 0 });
                }
                None
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-" | "*") => {
                let l = self.lower_callee_lin(
                    env,
                    dbm,
                    def_file,
                    *left,
                    formal_to_caller,
                    bound_subst,
                )?;
                let r = self.lower_callee_lin(
                    env,
                    dbm,
                    def_file,
                    *right,
                    formal_to_caller,
                    bound_subst,
                )?;
                match op.value.as_str() {
                    "+" => LinExpr::add(l, r),
                    "-" => LinExpr::sub(l, r),
                    _ => match (l, r) {
                        (LinExpr::Const(factor), other) | (other, LinExpr::Const(factor)) => {
                            other.scale(factor)
                        }
                        _ => None,
                    },
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let v = self.lower_callee_lin(
                    env,
                    dbm,
                    def_file,
                    *value,
                    formal_to_caller,
                    bound_subst,
                )?;
                v.neg()
            }
            _ => None,
        }
    }

    fn callee_place_to_caller(
        &self,
        env: &Env,
        def_file: FileId,
        expr: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<crate::solver::Place> {
        let ast = self.ast(def_file);
        match &ast.expr(expr).value {
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                let &caller_e = formal_to_caller.get(&id)?;
                if let Some(p) = self.resolve_place(env, caller_e) {
                    return Some(p);
                }
                if let Expr::Call { callee, args } = &self.ast(env.ctx.file).expr(caller_e).value
                    && let Expr::Path(cpath) = &self.ast(env.ctx.file).expr(*callee).value
                    && let Some(cid) = self.resolve(cpath.span)
                    && self.hir.intrinsic(cid) == Some(Intrinsic::Clone)
                    && let [arg] = args.as_slice()
                {
                    return self.resolve_place(env, arg.value);
                }
                None
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut p = self.callee_place_to_caller(env, def_file, *base, formal_to_caller)?;
                match member {
                    syntax::Member::Name(name) => {
                        p.path.push(crate::solver::PathStep::field(&name.value));
                    }
                    syntax::Member::Index(idx) => {
                        p.path.push(crate::solver::PathStep::Tuple(
                            idx.value.parse::<usize>().ok()?,
                        ));
                    }
                    syntax::Member::Computed(_) => return None,
                }
                Some(p)
            }
            Expr::Raw {
                base: inner,
                safe: false,
            } => {
                let mut p = self.callee_place_to_caller(env, def_file, *inner, formal_to_caller)?;
                p.path.push(crate::solver::PathStep::Inner);
                Some(p)
            }
            _ => None,
        }
    }
}
