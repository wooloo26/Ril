use std::collections::HashSet;

use lang_hir::Intrinsic;
use lang_syntax::syntax::{Expr, ExprId};

use crate::{
    Ty, Value,
    check::{Checker, Env},
    env::DbmCtx,
    proofs::{LinExpr, ReturnAtom, ReturnPredExt},
    solver::{Atom, Dbm, FloatConstraint, KeyConst, Place},
};

#[derive(Clone, Copy)]
pub(crate) struct RangeBounds {
    pub(crate) start: Option<ExprId>,
    pub(crate) end: Option<ExprId>,
    pub(crate) inclusive: bool,
}

impl Checker<'_> {
    pub(crate) fn lower_expr_to_lin(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &Dbm,
        expr: ExprId,
    ) -> Option<LinExpr<Atom>> {
        if !self.is_int_expr_in(dctx.file, expr) {
            return None;
        }
        if let Some(c) = self.const_int_in_dbm(dctx, dbm, expr) {
            return Some(LinExpr::Const(c));
        }
        let ast = self.ast(dctx.file);
        match &ast.expr(expr).value {
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    )
                    && let [arg] = args.as_slice()
                {
                    if let Some(p) = self.resolve_place_in(dctx.file, arg.value) {
                        return Some(LinExpr::Pos {
                            atom: Atom::Len(p),
                            offset: 0,
                        });
                    }
                    if let Some(n) = self.literal_collection_len_in(dctx.file, arg.value) {
                        return Some(LinExpr::Const(n as i128));
                    }
                }
                if let Some(p) = self.resolve_place_in(dctx.file, expr) {
                    return Some(LinExpr::Pos {
                        atom: Atom::Val(p),
                        offset: 0,
                    });
                }
                None
            }
            Expr::Path(_) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(dctx.file, expr)
                    && let Some(place) = self.resolve_place_in(dctx.file, inner_arg)
                {
                    return Some(LinExpr::Pos {
                        atom: Atom::EntryLen(place),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(dctx.file, expr) {
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        if let Some(p) = self.resolve_place_in(dctx.file, *arg) {
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        if let Some(n) = self.literal_collection_len_in(dctx.file, *arg) {
                            return Some(LinExpr::Const(n as i128));
                        }
                    }
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.resolve_place_in(dctx.file, *arg)
                    {
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                }
                let p = self.resolve_place_in(dctx.file, expr)?;
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Member { safe: false, .. } => {
                let p = self.resolve_place_in(dctx.file, expr)?;
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Unary { op, value } if op.value == "-" => {
                self.lower_expr_to_lin(dctx, dbm, *value)?.neg()
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_expr_to_lin(dctx, dbm, *left)?;
                let r = self.lower_expr_to_lin(dctx, dbm, *right)?;
                if op.value == "+" {
                    if let (
                        LinExpr::Pos {
                            atom: a,
                            offset: oa,
                        },
                        LinExpr::Pos {
                            atom: b,
                            offset: ob,
                        },
                    ) = (&l, &r)
                        && let Some((hi, bonus)) = dbm.find_diff_eq_sum(a, b)
                        && let Some(offset) = oa.checked_add(*ob).and_then(|s| s.checked_add(bonus))
                    {
                        return Some(LinExpr::Pos { atom: hi, offset });
                    }
                    l.add(r)
                } else {
                    l.sub(r)
                }
            }
            Expr::Binary { op, left, right } if op.value == "*" => {
                let l = self.lower_expr_to_lin(dctx, dbm, *left)?;
                let r = self.lower_expr_to_lin(dctx, dbm, *right)?;
                match (l, r) {
                    (LinExpr::Const(c), other) | (other, LinExpr::Const(c)) => other.scale(c),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn relate_range_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        val_expr: ExprId,
        bounds: RangeBounds,
        truth: bool,
    ) {
        let RangeBounds {
            start,
            end,
            inclusive,
        } = bounds;
        let ast = self.ast(dctx.file);
        let is_f64 = |e: ExprId| -> bool {
            let span = ast.expr(e).span;
            self.types
                .get(&span)
                .is_some_and(|t| self.is_float_scalar_in(dctx.generics, t))
                || matches!(
                    &ast.expr(e).value,
                    Expr::Literal(lit) if matches!(crate::literal(lit), Ok(Value::F64(_)))
                )
        };
        if is_f64(val_expr) || start.is_some_and(&is_f64) || end.is_some_and(&is_f64) {
            if !truth {
                return;
            }
            if let Some(vp) = self.resolve_place_in(dctx.file, val_expr) {
                dbm.add_float_bound(Atom::Val(vp), FloatConstraint::NonNaN, None, false);
            }
            if let Some(lo) = start {
                self.relate_f64_comparison(dctx, dbm, ">=", true, val_expr, lo);
            }
            if let Some(hi) = end {
                let op = if inclusive { "<=" } else { "<" };
                self.relate_f64_comparison(dctx, dbm, op, true, val_expr, hi);
            }
            return;
        }
        let Some(x_lin) = self.lower_expr_to_lin(dctx, dbm, val_expr).or_else(|| {
            self.resolve_place_in(dctx.file, val_expr)
                .map(|p| LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
        }) else {
            return;
        };
        if truth {
            if let Some(lo) = start {
                if let Some(lo_lin) = self.lower_expr_to_lin(dctx, dbm, lo)
                    && let Some(pred) = LinExpr::compare(">=", x_lin.clone(), lo_lin)
                {
                    dbm.assume(&pred);
                }
                self.relate_non_diff_comparison(dctx, dbm, ">=", val_expr, lo);
            }
            if let Some(hi) = end {
                let op = if inclusive { "<=" } else { "<" };
                if let Some(hi_lin) = self.lower_expr_to_lin(dctx, dbm, hi)
                    && let Some(pred) = LinExpr::compare(op, x_lin, hi_lin)
                {
                    dbm.assume(&pred);
                }
                self.relate_non_diff_comparison(dctx, dbm, op, val_expr, hi);
            }
        } else {
            let lo_pair = start.and_then(|lo| {
                let lo_lin = self.lower_expr_to_lin(dctx, dbm, lo)?;
                let pos = LinExpr::compare(">=", x_lin.clone(), lo_lin.clone())?;
                let neg = LinExpr::compare("<", x_lin.clone(), lo_lin)?;
                Some((pos, neg))
            });
            let hi_pair = end.and_then(|hi| {
                let hi_lin = self.lower_expr_to_lin(dctx, dbm, hi)?;
                let pos = LinExpr::compare(
                    if inclusive { "<=" } else { "<" },
                    x_lin.clone(),
                    hi_lin.clone(),
                )?;
                let neg = LinExpr::compare(if inclusive { ">" } else { ">=" }, x_lin, hi_lin)?;
                Some((pos, neg))
            });
            match (lo_pair, hi_pair) {
                (Some((lo_pos, lo_neg)), Some((hi_pos, hi_neg))) => {
                    let lo_holds = dbm.entails(&lo_pos);
                    let hi_holds = dbm.entails(&hi_pos);
                    match (lo_holds, hi_holds) {
                        (true, true) => dbm.unsat = true,
                        (true, false) => dbm.assume(&hi_neg),
                        (false, true) => dbm.assume(&lo_neg),
                        (false, false) => {
                            dbm.assume(&crate::solver::ProofPred::or(vec![lo_neg, hi_neg]));
                        }
                    }
                }
                (Some((_, lo_neg)), None) => dbm.assume(&lo_neg),
                (None, Some((_, hi_neg))) => dbm.assume(&hi_neg),
                (None, None) => {}
            }
        }
    }

    pub(crate) fn relate_proofs(&self, env: &mut Env, test: ExprId, truth: bool) {
        let (dctx, dbm) = env.split_dbm();
        self.relate_proofs_in_dbm(dctx, dbm, test, truth);
    }

    pub(super) fn relate_proofs_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        test: ExprId,
        truth: bool,
    ) {
        let ast = self.ast(dctx.file);
        match &ast.expr(test).value {
            Expr::In { value, target, .. } => match target {
                lang_syntax::syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let mut mv = HashSet::new();
                    let mut rc = HashSet::new();
                    let mut ho = false;
                    for &b in start.iter().chain(end) {
                        self.collect_loop_mutations_in(dctx.file, b, &mut mv, &mut rc, &mut ho);
                    }
                    if mv.is_empty() && rc.is_empty() && !ho {
                        self.relate_range_in_dbm(
                            dctx,
                            dbm,
                            *value,
                            RangeBounds {
                                start: *start,
                                end: *end,
                                inclusive: *inclusive,
                            },
                            truth,
                        );
                    }
                }
                lang_syntax::syntax::InTarget::Expr(target_expr) => {
                    if let Some(c_place) = self.resolve_place_in(dctx.file, *target_expr)
                        && let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, *value)
                    {
                        if truth {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        } else {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                    }
                }
            },
            Expr::Literal(lit) => {
                if let Ok(Value::Bool(b)) = crate::literal(lit)
                    && b != truth
                {
                    dbm.unsat = true;
                }
            }
            Expr::Path(_) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(dctx.file, test) {
                    if intr == Intrinsic::KeyIn
                        && let [k_arg, c_arg] = val_args.as_slice()
                        && let Some(c_place) = self.resolve_place_in(dctx.file, *c_arg)
                        && let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, *k_arg)
                    {
                        if truth {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        } else {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                        return;
                    }
                    if intr == Intrinsic::IsTag
                        && let [x_arg, tag_arg] = val_args.as_slice()
                        && let Some(x_place) = self.resolve_place_in(dctx.file, *x_arg)
                        && let Some(Atom::KeyConst(KeyConst::Str(tag))) =
                            self.key_expr_to_atom(dctx, dbm, *tag_arg)
                    {
                        if truth {
                            dbm.add_is_tag(Atom::Val(x_place), tag);
                        } else {
                            dbm.add_not_tag(Atom::Val(x_place), tag);
                        }
                        return;
                    }
                }
                let span = ast.expr(test).span;
                let is_bool = self
                    .types
                    .get(&span)
                    .is_some_and(|t| matches!(self.normalize(t), Ty::Bool));
                if is_bool && let Some(p) = self.resolve_place_in(dctx.file, test) {
                    dbm.add_bool(p, truth);
                }
            }
            Expr::Member { safe: false, .. } => {
                let span = ast.expr(test).span;
                let is_bool = self
                    .types
                    .get(&span)
                    .is_some_and(|t| matches!(self.normalize(t), Ty::Bool));
                if is_bool && let Some(p) = self.resolve_place_in(dctx.file, test) {
                    dbm.add_bool(p, truth);
                }
            }
            Expr::Unary { op, value } if op.value == "!" => {
                self.relate_proofs_in_dbm(dctx, dbm, *value, !truth);
            }
            Expr::Binary { op, left, right }
                if (op.value == "&&" && truth) || (op.value == "||" && !truth) =>
            {
                self.relate_proofs_in_dbm(dctx, dbm, *left, truth);
                // Soundness: if `right` mutates any variable/collection, drop invalidated `left` facts before `right`.
                let mut mutated_vars = HashSet::new();
                let mut resized_colls = HashSet::new();
                let mut open_mut = super::invalidate::OpenMutation::None;
                self.collect_loop_mutations_detailed_in(
                    dctx.file,
                    *right,
                    &mut mutated_vars,
                    &mut resized_colls,
                    &mut open_mut,
                );
                for var in mutated_vars {
                    dbm.forget_matching(|a| matches!(a, Atom::Val(p) if p.root == var));
                }
                for coll in resized_colls {
                    dbm.forget_matching(
                        |a| matches!(a, Atom::Len(p) | Atom::Val(p) if p.root == coll),
                    );
                }
                match open_mut {
                    super::invalidate::OpenMutation::None => {}
                    super::invalidate::OpenMutation::EffectOnly => {
                        let empty = HashSet::new();
                        dbm.forget_matching(|a| match a {
                            Atom::Val(p) => {
                                self.locals.live.contains(&p.root)
                                    && !(self.is_effect_preserved_root(
                                        p.root, &empty, &empty, false, &empty,
                                    ) && self.place_subtree_is_exclusive(p))
                            }
                            Atom::Len(p) => {
                                self.locals.live.contains(&p.root)
                                    && !(self.is_effect_preserved_root(
                                        p.root, &empty, &empty, false, &empty,
                                    ) && self.place_spine_is_exclusive(p))
                            }
                            _ => false,
                        });
                    }
                    super::invalidate::OpenMutation::AnyLive => {
                        dbm.forget_matching(|a| match a {
                            Atom::Val(p) | Atom::Len(p) => {
                                self.locals.live.contains(&p.root)
                                    && !(p.path.is_empty()
                                        && self.locals.confined_locals.contains(&p.root))
                            }
                            _ => false,
                        });
                    }
                }
                self.relate_proofs_in_dbm(dctx, dbm, *right, truth);
            }
            Expr::Binary { op, left, right }
                if (op.value == "||" && truth) || (op.value == "&&" && !truth) =>
            {
                let mut left_dbm = dbm.clone();
                let mut right_dbm = dbm.clone();
                self.relate_proofs_in_dbm(dctx, &mut left_dbm, *left, truth);
                self.relate_proofs_in_dbm(dctx, &mut right_dbm, *right, truth);
                *dbm = Dbm::join(&left_dbm, &right_dbm);
                if let (Some(lp), Some(rp)) = (
                    self.expr_to_disj_pred(dctx, dbm, *left, truth),
                    self.expr_to_disj_pred(dctx, dbm, *right, truth),
                ) {
                    dbm.assume(&crate::solver::ProofPred::or(vec![lp, rp]));
                }
            }
            Expr::Call { callee, args } => {
                // Proof-carrying boolean return (`Iff<P>` / `Implies<P>` / custom bool proofs).
                if let Some(proofs) = dctx.call_proofs.get(&test) {
                    for cp in proofs {
                        if cp.is_payload {
                            continue;
                        }
                        let specialized = cp.pred.subst_subject_bool(truth);
                        if let Some(pred) = specialized.map_atoms(&mut |ra| match ra {
                            ReturnAtom::Caller(a) => Some(a.clone()),
                            _ => None,
                        }) {
                            dbm.assume(&pred);
                        }
                    }
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if self.hir.intrinsic(id) == Some(Intrinsic::KeyIn)
                        && let [k_arg, c_arg] = args.as_slice()
                        && let Some(c_place) = self.resolve_place_in(dctx.file, c_arg.value)
                        && let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, k_arg.value)
                    {
                        if truth {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        } else {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                    }
                    if self.hir.intrinsic(id) == Some(Intrinsic::IsTag)
                        && let [x_arg, tag_arg] = args.as_slice()
                        && let Some(x_place) = self.resolve_place_in(dctx.file, x_arg.value)
                        && let Some(Atom::KeyConst(KeyConst::Str(tag))) =
                            self.key_expr_to_atom(dctx, dbm, tag_arg.value)
                    {
                        if truth {
                            dbm.add_is_tag(Atom::Val(x_place), tag);
                        } else {
                            dbm.add_not_tag(Atom::Val(x_place), tag);
                        }
                    }
                }
            }
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") =>
            {
                // Handle `m?[k] != None` / `m?[k] == None` membership tests.
                if matches!(op.value.as_str(), "==" | "!=") {
                    let compared = if self.is_none_in(dctx.file, *left) {
                        Some(*right)
                    } else if self.is_none_in(dctx.file, *right) {
                        Some(*left)
                    } else {
                        None
                    };
                    if let Some(cmp_expr) = compared {
                        let non_none =
                            matches!((op.value.as_str(), truth), ("==", false) | ("!=", true));
                        if let Some((base, index)) = self.is_map_safe_index_in(dctx.file, cmp_expr)
                            && let Some(c_place) = self.resolve_place_in(dctx.file, base)
                            && let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index)
                        {
                            if non_none {
                                dbm.add_contains(Atom::Val(c_place), k_atom);
                            } else {
                                dbm.add_not_contains(Atom::Val(c_place), k_atom);
                            }
                            return;
                        }
                        if let Some(p) = self.resolve_place_in(dctx.file, cmp_expr) {
                            if non_none {
                                dbm.add_not_tag(Atom::Val(p.clone()), "None".to_owned());
                                dbm.add_is_tag(Atom::Val(p), "Some".to_owned());
                            } else {
                                dbm.add_is_tag(Atom::Val(p), "None".to_owned());
                            }
                            return;
                        }
                    }
                    // Handle `x == UnitVariant` / `x != UnitVariant` for arbitrary sum types.
                    let unit_variant_cmp = |v_expr: ExprId, other_expr: ExprId| {
                        let Expr::Path(vpath) = &ast.expr(v_expr).value else {
                            return None;
                        };
                        let vid = self.resolve(vpath.span)?;
                        let lang_hir::DefinitionKind::Variant(sum_id) =
                            self.hir.definition(vid).kind
                        else {
                            return None;
                        };
                        let tag = self.hir.definition(vid).name.value.clone();
                        let p = self.resolve_place_in(dctx.file, other_expr)?;
                        Some((p, sum_id, tag))
                    };
                    if let Some((p, sum_id, tag)) =
                        unit_variant_cmp(*left, *right).or_else(|| unit_variant_cmp(*right, *left))
                    {
                        let is_eq =
                            matches!((op.value.as_str(), truth), ("==", true) | ("!=", false));
                        if is_eq {
                            dbm.add_is_tag(Atom::Val(p), tag);
                        } else {
                            dbm.add_not_tag(Atom::Val(p.clone()), tag.clone());
                            if let Some(other) = self.other_tag_of_two_variant_sum(sum_id, &tag) {
                                dbm.add_is_tag(Atom::Val(p), other);
                            }
                        }
                        return;
                    }
                    // Handle `cond == true` / `cond == false` / `cond != true` / `cond != false`.
                    let bool_lit = |e: ExprId| -> Option<bool> {
                        if let Expr::Literal(lit) = &ast.expr(e).value
                            && let Ok(Value::Bool(b)) = crate::literal(lit)
                        {
                            Some(b)
                        } else {
                            None
                        }
                    };
                    if let Some(b) = bool_lit(*right) {
                        let eff = (op.value == "==") == truth;
                        self.relate_proofs_in_dbm(dctx, dbm, *left, if eff { b } else { !b });
                        return;
                    }
                    if let Some(b) = bool_lit(*left) {
                        let eff = (op.value == "==") == truth;
                        self.relate_proofs_in_dbm(dctx, dbm, *right, if eff { b } else { !b });
                        return;
                    }
                }
                if !self.is_int_expr_in(dctx.file, *left) || !self.is_int_expr_in(dctx.file, *right)
                {
                    // Isolated IEEE-754 `f64` narrowing (`x > 0.0`, `x >= 0.0`, `x <= 1.0`, `x != 0.0`, `x == x`).
                    self.relate_f64_comparison(dctx, dbm, op.value.as_str(), truth, *left, *right);
                    return;
                }
                let effective = match (op.value.as_str(), truth) {
                    (s, true) => s,
                    ("==", false) => "!=",
                    ("!=", false) => "==",
                    ("<", false) => ">=",
                    ("<=", false) => ">",
                    (">", false) => "<=",
                    (">=", false) => "<",
                    _ => return,
                };
                // Narrow bitwise / modulo power-of-two alignment guards:
                // `(x & (2^k - 1)) == 0` / `(x % 2^k) == 0` (and `!= 0`).
                if matches!(effective, "==" | "!=") {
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
                            if mask > 0 && mask.checked_add(1).is_some_and(u64::is_power_of_two) {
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
                        dbm.assume(&crate::solver::ProofPred::Aligned {
                            atom,
                            mask,
                            negated: effective == "!=",
                        });
                    }
                }
                if let (Some(l), Some(r)) = (
                    self.lower_expr_to_lin(dctx, dbm, *left),
                    self.lower_expr_to_lin(dctx, dbm, *right),
                ) && let Some(pred) = LinExpr::compare(effective, l, r)
                {
                    dbm.assume(&pred);
                } else {
                    let la = self.expr_to_atom(dctx, dbm, *left);
                    let ra = self.expr_to_atom(dctx, dbm, *right);
                    if let Some(pred) = LinExpr::compare(
                        effective,
                        LinExpr::Pos {
                            atom: la,
                            offset: 0,
                        },
                        LinExpr::Pos {
                            atom: ra,
                            offset: 0,
                        },
                    ) {
                        dbm.assume(&pred);
                    }
                    dbm.forget_temps();
                }
                // Targeted ND stride / product bound `f0 * ... * fk <= rhs` or `== rhs` (`2 <= k <= 4`).
                if matches!(effective, "<=" | ">=" | "==") {
                    let collect_mul_exprs = |root: ExprId| -> Option<Vec<ExprId>> {
                        fn rec(ast: &lang_syntax::syntax::Ast, e: ExprId, out: &mut Vec<ExprId>) {
                            if out.len() >= 4 {
                                out.push(e);
                                return;
                            }
                            if let Expr::Binary { op, left, right } = &ast.expr(e).value
                                && op.value == "*"
                            {
                                rec(ast, *left, out);
                                rec(ast, *right, out);
                            } else {
                                out.push(e);
                            }
                        }
                        let mut out = Vec::new();
                        rec(ast, root, &mut out);
                        (2..=4).contains(&out.len()).then_some(out)
                    };
                    let pairs: Vec<(ExprId, ExprId)> = match effective {
                        "<=" => vec![(*left, *right)],
                        ">=" => vec![(*right, *left)],
                        "==" => vec![(*left, *right), (*right, *left)],
                        _ => Vec::new(),
                    };
                    for (mul_side, rhs_side) in pairs {
                        if let Some(fac_exprs) = collect_mul_exprs(mul_side) {
                            let fac_atoms: Vec<Atom> = fac_exprs
                                .into_iter()
                                .map(|e| self.expr_to_atom(dctx, dbm, e))
                                .collect();
                            let rhs_at = self.expr_to_atom(dctx, dbm, rhs_side);
                            if effective == "==" {
                                dbm.add_mul_eq(&fac_atoms, rhs_at);
                            } else {
                                dbm.add_mul_le_n(&fac_atoms, rhs_at);
                            }
                        }
                    }
                }
                // Known-bits narrowing for `(x & mask) == c` / `(x & 1) != c` (e.g. `(n & 1) == 1`).
                if matches!(effective, "==" | "!=") {
                    self.relate_bitmask_cmp(dctx, dbm, effective, *left, *right);
                }
                // Always also check non-difference `a + b <= c` comparisons so `sum_le` is recorded
                // even when one operand happens to equal `0` on the first loop iteration!
                self.relate_non_diff_comparison(dctx, dbm, effective, *left, *right);
            }
            _ => {}
        }
    }

    pub(super) fn relate_f64_comparison(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        op: &str,
        truth: bool,
        left: ExprId,
        right: ExprId,
    ) {
        let ast = self.ast(dctx.file);
        let is_f64 = |e: ExprId| -> bool {
            let span = ast.expr(e).span;
            self.types
                .get(&span)
                .is_some_and(|t| self.is_float_scalar_in(dctx.generics, t))
                || matches!(
                    &ast.expr(e).value,
                    Expr::Literal(lit) if matches!(crate::literal(lit), Ok(Value::F64(_)))
                )
        };
        if !is_f64(left) && !is_f64(right) {
            return;
        }
        // `(x - x) == 0.0` (or `0.0 == (x - x)`) proves `Finite(x)` (IEEE-754 identity).
        if matches!(op, "==" | "!=") {
            let is_zero = |e: ExprId, dbm: &mut Dbm| -> bool {
                matches!(
                    self.key_expr_to_atom(dctx, dbm, e),
                    Some(Atom::KeyConst(KeyConst::F64(bits))) if f64::from_bits(bits) == 0.0
                ) || matches!(
                    self.key_expr_to_atom(dctx, dbm, e),
                    Some(Atom::KeyConst(KeyConst::F32(bits))) if f32::from_bits(bits) == 0.0
                )
            };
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
            let finite_place = if is_zero(right, dbm) {
                self_sub_place(left)
            } else if is_zero(left, dbm) {
                self_sub_place(right)
            } else {
                None
            };
            if let Some(fp) = finite_place {
                let holds = if op == "==" { truth } else { !truth };
                dbm.add_float_bound(Atom::Val(fp), FloatConstraint::Finite, None, !holds);
                return;
            }
        }
        // `x == x` / `x != x` proves `NonNaN(x)` (or its negation).
        if matches!(op, "==" | "!=")
            && let (Some(lp), Some(rp)) = (
                self.resolve_place_in(dctx.file, left),
                self.resolve_place_in(dctx.file, right),
            )
            && lp == rp
        {
            let holds = if op == "==" { truth } else { !truth };
            dbm.add_float_bound(Atom::Val(lp), FloatConstraint::NonNaN, None, !holds);
            return;
        }
        // On `truth == false`, IEEE-754 `<`/`<=`/`>`/`>=` can be false either because
        // one operand is NaN OR because the flipped ordering holds:
        // emit the 100%-sound clause `(!NonNaN(a) || !NonNaN(b) || flipped_cmp(a, b))`.
        let extract_float_const = |atom: Option<Atom>| -> Option<(f64, Atom)> {
            match atom? {
                Atom::KeyConst(KeyConst::F64(bits)) => {
                    Some((f64::from_bits(bits), Atom::KeyConst(KeyConst::F64(bits))))
                }
                Atom::KeyConst(KeyConst::F32(bits)) => Some((
                    f32::from_bits(bits) as f64,
                    Atom::KeyConst(KeyConst::F32(bits)),
                )),
                _ => None,
            }
        };
        if !truth {
            if op == "==" {
                // `!(x == 0.0)` when `x` is already known `NonNaN` proves `NonZero`.
                if let Some(lp) = self.resolve_place_in(dctx.file, left)
                    && let Some((v, _)) =
                        extract_float_const(self.key_expr_to_atom(dctx, dbm, right))
                    && v == 0.0
                    && dbm.entails_float_bound(
                        &Atom::Val(lp.clone()),
                        FloatConstraint::NonNaN,
                        None,
                        false,
                    )
                {
                    dbm.add_float_bound(Atom::Val(lp), FloatConstraint::NonZero, None, false);
                }
            } else if let Some(flipped) = match op {
                "<" => Some(FloatConstraint::Ge),
                "<=" => Some(FloatConstraint::Gt),
                ">" => Some(FloatConstraint::Le),
                ">=" => Some(FloatConstraint::Lt),
                _ => None,
            } {
                let to_float_atom = |e: ExprId, dbm: &mut Dbm| -> Option<Atom> {
                    if let Some(p) = self.resolve_place_in(dctx.file, e) {
                        return Some(Atom::Val(p));
                    }
                    if let Some((v, atom)) =
                        extract_float_const(self.key_expr_to_atom(dctx, dbm, e))
                        && !v.is_nan()
                    {
                        return Some(atom);
                    }
                    None
                };
                if let (Some(la), Some(ra)) = (to_float_atom(left, dbm), to_float_atom(right, dbm))
                {
                    let mut disj = Vec::with_capacity(3);
                    if matches!(la, Atom::Val(_)) {
                        disj.push(crate::solver::ProofPred::FloatBound {
                            atom: la.clone(),
                            constraint: FloatConstraint::NonNaN,
                            rhs: None,
                            negated: true,
                        });
                    }
                    if matches!(ra, Atom::Val(_)) {
                        disj.push(crate::solver::ProofPred::FloatBound {
                            atom: ra.clone(),
                            constraint: FloatConstraint::NonNaN,
                            rhs: None,
                            negated: true,
                        });
                    }
                    disj.push(crate::solver::ProofPred::FloatBound {
                        atom: la,
                        constraint: flipped,
                        rhs: Some(ra),
                        negated: false,
                    });
                    dbm.assume(&crate::solver::ProofPred::or(disj));
                }
            }
            return;
        }
        let apply_place_const = |dbm: &mut Dbm, place: Place, cmp: &str, v: f64, rhs: Atom| {
            let at = Atom::Val(place);
            match cmp {
                "!=" if v == 0.0 => {
                    if dbm.entails_float_bound(&at, FloatConstraint::NonNaN, None, false) {
                        dbm.add_float_bound(at, FloatConstraint::NonZero, None, false);
                    }
                }
                "==" if !v.is_nan() => {
                    if v.is_finite() {
                        dbm.add_float_bound(at.clone(), FloatConstraint::Finite, None, false);
                    } else {
                        dbm.add_float_bound(at.clone(), FloatConstraint::NonNaN, None, false);
                    }
                    dbm.add_float_bound(at.clone(), FloatConstraint::Ge, Some(&rhs), false);
                    dbm.add_float_bound(at, FloatConstraint::Le, Some(&rhs), false);
                }
                ">=" => dbm.add_float_bound(at, FloatConstraint::Ge, Some(&rhs), false),
                ">" => dbm.add_float_bound(at, FloatConstraint::Gt, Some(&rhs), false),
                "<=" => dbm.add_float_bound(at, FloatConstraint::Le, Some(&rhs), false),
                "<" => dbm.add_float_bound(at, FloatConstraint::Lt, Some(&rhs), false),
                _ => {}
            }
        };
        if let Some(lp) = self.resolve_place_in(dctx.file, left)
            && let Some((v, rhs)) = extract_float_const(self.key_expr_to_atom(dctx, dbm, right))
        {
            apply_place_const(dbm, lp, op, v, rhs);
        } else if let Some(rp) = self.resolve_place_in(dctx.file, right)
            && let Some((v, rhs)) = extract_float_const(self.key_expr_to_atom(dctx, dbm, left))
        {
            let flipped = match op {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                other => other,
            };
            apply_place_const(dbm, rp, flipped, v, rhs);
        } else if let (Some(lp), Some(rp)) = (
            self.resolve_place_in(dctx.file, left),
            self.resolve_place_in(dctx.file, right),
        ) {
            let la = Atom::Val(lp);
            let ra = Atom::Val(rp);
            match op {
                "<=" => dbm.add_float_bound(la, FloatConstraint::Le, Some(&ra), false),
                "<" => dbm.add_float_bound(la, FloatConstraint::Lt, Some(&ra), false),
                ">=" => dbm.add_float_bound(la, FloatConstraint::Ge, Some(&ra), false),
                ">" => dbm.add_float_bound(la, FloatConstraint::Gt, Some(&ra), false),
                "==" => {
                    dbm.add_float_bound(la.clone(), FloatConstraint::Le, Some(&ra), false);
                    dbm.add_float_bound(la, FloatConstraint::Ge, Some(&ra), false);
                }
                _ => {}
            }
        }
    }

    pub(super) fn expr_to_disj_pred(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        expr: ExprId,
        truth: bool,
    ) -> Option<crate::solver::ProofPred<Atom>> {
        let ast = self.ast(dctx.file);
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if op.value == "!" => {
                self.expr_to_disj_pred(dctx, dbm, *value, !truth)
            }
            Expr::Binary { op, left, right }
                if (op.value == "||" && truth) || (op.value == "&&" && !truth) =>
            {
                let l = self.expr_to_disj_pred(dctx, dbm, *left, truth)?;
                let r = self.expr_to_disj_pred(dctx, dbm, *right, truth)?;
                Some(crate::solver::ProofPred::or(vec![l, r]))
            }
            Expr::Binary { op, left, right }
                if (op.value == "&&" && truth) || (op.value == "||" && !truth) =>
            {
                let l = self.expr_to_disj_pred(dctx, dbm, *left, truth)?;
                let r = self.expr_to_disj_pred(dctx, dbm, *right, truth)?;
                Some(crate::solver::ProofPred::and(vec![l, r]))
            }
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") =>
            {
                let effective = if truth {
                    op.value.as_str()
                } else {
                    match op.value.as_str() {
                        "==" => "!=",
                        "!=" => "==",
                        "<" => ">=",
                        "<=" => ">",
                        ">" => "<=",
                        ">=" => "<",
                        _ => return None,
                    }
                };
                let l = self.lower_expr_to_lin(dctx, dbm, *left)?;
                let r = self.lower_expr_to_lin(dctx, dbm, *right)?;
                LinExpr::compare(effective, l, r)
            }
            Expr::Path(_) | Expr::Member { .. } => {
                let span = ast.expr(expr).span;
                let is_bool = self
                    .types
                    .get(&span)
                    .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::Bool));
                if is_bool && let Some(p) = self.resolve_place_in(dctx.file, expr) {
                    Some(crate::solver::ProofPred::Bool {
                        atom: Atom::Val(p),
                        negated: !truth,
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn relate_non_diff_comparison(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        op: &str,
        left: ExprId,
        right: ExprId,
    ) {
        let ast = self.ast(dctx.file);
        // Handle `a + b <= rhs` / `a + b < rhs` when `b` has a known lower bound (e.g., `i + m <= n` in String::split!).
        if let Expr::Binary {
            op: bop,
            left: a,
            right: b,
        } = &ast.expr(left).value
            && bop.value == "+"
            && matches!(op, "<=" | "<" | "==")
            && let Some(rhs_lin) = self.lower_expr_to_lin(dctx, dbm, right)
        {
            let a_at = self
                .resolve_place_in(dctx.file, *a)
                .map(Atom::Val)
                .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *a));
            let b_at = self
                .resolve_place_in(dctx.file, *b)
                .map(Atom::Val)
                .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *b));
            let c_at = self
                .resolve_place_in(dctx.file, right)
                .map(Atom::Val)
                .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, right));
            if !matches!(a_at, Atom::Temp(_) | Atom::Zero)
                && !matches!(b_at, Atom::Temp(_) | Atom::Zero)
                && !matches!(c_at, Atom::Temp(_) | Atom::Zero)
            {
                dbm.add_sum_le(a_at, b_at, c_at, if op == "<" { -1 } else { 0 });
            }
            for &(x, y) in &[(*a, *b), (*b, *a)] {
                if let Some(x_lin) = self.lower_expr_to_lin(dctx, dbm, x) {
                    let y_t = dbm.fresh_temp();
                    self.constrain_expr(dctx, dbm, &y_t, y);
                    let y_lb = dbm.lb(&y_t);
                    dbm.project_out(|at| *at == y_t);
                    if let Some(lb) = y_lb
                        && let Some(shifted) = x_lin.add(LinExpr::Const(lb))
                    {
                        let cmp_op = if op == "==" { "<=" } else { op };
                        if let Some(pred) = LinExpr::compare(cmp_op, shifted, rhs_lin.clone()) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
        }
        // Symmetric: `lhs >= a + b` / `lhs > a + b`.
        if matches!(op, ">=" | ">" | "==") {
            let flipped = match op {
                ">=" => "<=",
                ">" => "<",
                _ => "==",
            };
            if let Expr::Binary { op: bop, .. } = &ast.expr(right).value
                && bop.value == "+"
            {
                self.relate_non_diff_comparison(dctx, dbm, flipped, right, left);
            }
        }
    }

    pub(super) fn relate_bitmask_cmp(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        op: &str,
        left: ExprId,
        right: ExprId,
    ) {
        let ast = self.ast(dctx.file);
        let extract = |expr: ExprId, const_expr: ExprId| -> Option<(Atom, u128, i128)> {
            let c = self.const_int_in_dbm(dctx, dbm, const_expr)?;
            let Expr::Binary {
                op: bop,
                left: ba,
                right: bb,
            } = &ast.expr(expr).value
            else {
                return None;
            };
            match bop.value.as_str() {
                "&" => {
                    if let Some(m) = self.const_int_in_dbm(dctx, dbm, *bb)
                        && m >= 0
                        && let Some(p) = self.resolve_place_in(dctx.file, *ba)
                    {
                        return Some((Atom::Val(p), m as u128, c));
                    }
                    if let Some(m) = self.const_int_in_dbm(dctx, dbm, *ba)
                        && m >= 0
                        && let Some(p) = self.resolve_place_in(dctx.file, *bb)
                    {
                        return Some((Atom::Val(p), m as u128, c));
                    }
                    None
                }
                "%" => {
                    if let Some(d) = self.const_int_in_dbm(dctx, dbm, *bb)
                        && d > 0
                        && (d as u128).is_power_of_two()
                        && let Some(p) = self.resolve_place_in(dctx.file, *ba)
                    {
                        let x_atom = Atom::Val(p);
                        if dbm.is_nonneg(&x_atom) {
                            return Some((x_atom, (d as u128) - 1, c));
                        }
                    }
                    None
                }
                _ => None,
            }
        };
        let Some((x_atom, m, c)) = extract(left, right).or_else(|| extract(right, left)) else {
            return;
        };
        if op == "==" {
            if c < 0 {
                dbm.unsat = true;
                return;
            }
            let cv = c as u128;
            if (cv & !m) != 0 {
                dbm.unsat = true;
                return;
            }
            let t = lang_solver::Tnum {
                val: cv,
                mask: !m,
                tail: lang_solver::TailBits::Any,
                known_pow2: false,
            };
            dbm.add_tnum(x_atom, t);
        } else if op == "!=" && m == 1 && (c == 0 || c == 1) {
            let flipped = if c == 0 { 1u128 } else { 0u128 };
            let t = lang_solver::Tnum {
                val: flipped,
                mask: !1u128,
                tail: lang_solver::TailBits::Any,
                known_pow2: false,
            };
            dbm.add_tnum(x_atom, t);
        }
    }

    // -------------------------------------------------------------------------
    // O(1) Expression Transfer Lemmas into DBM
    // -------------------------------------------------------------------------
}
