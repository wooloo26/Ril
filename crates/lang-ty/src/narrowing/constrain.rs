use lang_hir::Intrinsic;
use lang_source::span::FileId;
use lang_syntax::syntax::{Expr, ExprId, StmtKind};
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, Dbm, KeyConst},
    env::DbmCtx,
    narrowing::relate::RangeBounds,
    proofs::{LinExpr, ReturnAtom},
};

impl Checker<'_> {
    pub(crate) fn constrain_expr(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        expr: ExprId,
    ) {
        if dbm.unsat {
            return;
        }
        // 1. Exact constant.
        if let Some(c) = self.const_int_in_dbm(dctx, dbm, expr) {
            dbm.add_eq(target.clone(), Atom::Zero, c);
            return;
        }
        // 1b. Strict IEEE-754 `f64` interval transfer functions for `f64`-typed expressions.
        if self
            .types
            .get(&self.ast(dctx.file).expr(expr).span)
            .is_some_and(|t| self.normalize(t).erased_base() == Ty::F64)
        {
            let facts = self.eval_f64_facts(dctx, dbm, expr);
            dbm.add_float_facts(target.clone(), facts);
        }
        // 2. Direct Place.
        if let Some(place) = self.resolve_place_in(dctx.file, expr) {
            dbm.add_eq(target.clone(), Atom::Val(place), 0);
            if let Expr::Index {
                base,
                index,
                safe: false,
            } = &self.ast(dctx.file).expr(expr).value
            {
                let base_ty = self
                    .types
                    .get(&self.ast(dctx.file).expr(*base).span)
                    .cloned()
                    .or_else(|| {
                        self.resolve_local_in(dctx.file, *base)
                            .and_then(|id| self.bindings.get(&id).cloned())
                    });
                if base_ty.is_some_and(|t| self.normalize(&t) == Ty::Bytes) {
                    dbm.add_le(Atom::Zero, target.clone(), 0);
                    dbm.add_le(target.clone(), Atom::Zero, 255);
                }
                if let Some(base_place) = self.resolve_place_in(dctx.file, *base)
                    && !self.container_key_contains_f64_in(dctx, *base)
                {
                    let idx_atom = self
                        .key_expr_to_atom(dctx, dbm, *index)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *index));
                    dbm.add_select(&base_place, idx_atom.clone(), target.clone());
                    dbm.instantiate_foralls_at(&base_place, &idx_atom, target);
                }
            }
            if let Some(expr_ty) = self
                .types
                .get(&self.ast(dctx.file).expr(expr).span)
                .cloned()
            {
                self.constrain_atom_from_ty(dctx, dbm, target, &expr_ty);
            }
            return;
        }
        // Seed first-class refinement bounds from the expression's static type (e.g., `idxs[i]` where `idxs: [](0..Len<verts>)`).
        if let Some(expr_ty) = self
            .types
            .get(&self.ast(dctx.file).expr(expr).span)
            .cloned()
            && matches!(self.normalize(&expr_ty), Ty::Refined(..) | Ty::Literal(_))
        {
            self.constrain_atom_from_ty(dctx, dbm, target, &expr_ty);
        }
        let ast = self.ast(dctx.file);
        match &ast.expr(expr).value {
            Expr::Path(_) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(dctx.file, expr)
                    && let Some(place) = self.resolve_place_in(dctx.file, inner_arg)
                {
                    dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                    return;
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(dctx.file, expr) {
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(place) = self.resolve_place_in(dctx.file, *arg)
                    {
                        dbm.add_eq(target.clone(), Atom::EntryVal(place), 0);
                        return;
                    }
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        self.constrain_len_expr(dctx, dbm, target, *arg);
                    }
                }
            }
            Expr::Call { callee, args } => {
                // `pre(x)`
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(place) = self.resolve_place_in(dctx.file, arg.value)
                {
                    dbm.add_eq(target.clone(), Atom::EntryVal(place), 0);
                    return;
                }
                // `len(x)`
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    )
                    && let [arg] = args.as_slice()
                {
                    self.constrain_len_expr(dctx, dbm, target, arg.value);
                    return;
                }
                // Inline call return proofs (e.g., `xs[lower_bound(xs, t)]`, `10 / abs_pos()`).
                if let Some(proofs) = dctx.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload {
                            continue;
                        }
                        if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                            ReturnAtom::SubjectVal(p) if p.is_empty() => Some(target.clone()),
                            ReturnAtom::Caller(a) => Some(a.clone()),
                            _ => None,
                        }) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let is_f64 = self
                    .types
                    .get(&ast.expr(expr).span)
                    .is_some_and(|t| self.normalize(t).erased_base() == Ty::F64);
                if is_f64 {
                    if let Some(vp) = self.resolve_place_in(dctx.file, *value) {
                        let va = Atom::Val(vp);
                        dbm.assume(&crate::dbm::ProofPred::or(vec![
                            crate::dbm::ProofPred::FloatBound {
                                atom: va.clone(),
                                constraint: crate::dbm::FloatConstraint::Finite,
                                rhs: None,
                                negated: true,
                            },
                            crate::dbm::ProofPred::FloatBound {
                                atom: target.clone(),
                                constraint: crate::dbm::FloatConstraint::Finite,
                                rhs: None,
                                negated: false,
                            },
                        ]));
                        dbm.assume(&crate::dbm::ProofPred::or(vec![
                            crate::dbm::ProofPred::FloatBound {
                                atom: va,
                                constraint: crate::dbm::FloatConstraint::NonNaN,
                                rhs: None,
                                negated: true,
                            },
                            crate::dbm::ProofPred::FloatBound {
                                atom: target.clone(),
                                constraint: crate::dbm::FloatConstraint::NonNaN,
                                rhs: None,
                                negated: false,
                            },
                        ]));
                    }
                    return;
                }
                let a = self.expr_to_atom(dctx, dbm, *value);
                if let Some(lo) = dbm.lb(&a)
                    && let Some(neg_lo) = lo.checked_neg()
                {
                    dbm.add_le(target.clone(), Atom::Zero, neg_lo);
                }
                if let Some(hi) = dbm.ub(&a)
                    && let Some(neg_hi) = hi.checked_neg()
                {
                    dbm.add_le(Atom::Zero, target.clone(), hi);
                    let _ = neg_hi;
                }
                if dbm.is_nonzero(&a) {
                    dbm.add_ne(target.clone(), Atom::Zero, 0);
                }
                dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), 1)], 0);
                dbm.add_lin_le(&[(target.clone(), -1), (a, -1)], 0);
            }
            Expr::Unary { op, value } if op.value == "~" => {
                let a = self.expr_to_atom(dctx, dbm, *value);
                let t = dbm.tnum_of(&a).bitnot();
                dbm.add_tnum(target.clone(), t);
                // Exact two's-complement identity: `~a == -a - 1` <=> `target + a == -1`.
                dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), 1)], -1);
                dbm.add_lin_le(&[(target.clone(), -1), (a, -1)], 1);
            }
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "+" => {
                    // Check Convex Midpoint Lemma A: `lo + (hi - lo) / k` or `(hi - lo) / k + lo` (k >= 2).
                    if self.try_convex_midpoint_add(dctx, dbm, target, *left, *right)
                        || self.try_convex_midpoint_add(dctx, dbm, target, *right, *left)
                    {
                        return;
                    }
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if let Some(cb) = dbm.exact(&b) {
                        dbm.add_eq(target.clone(), a.clone(), cb);
                    } else if let Some(ca) = dbm.exact(&a) {
                        dbm.add_eq(target.clone(), b.clone(), ca);
                    } else {
                        if let Some(lb_b) = dbm.lb(&b)
                            && let Some(neg) = lb_b.checked_neg()
                        {
                            // target >= a + lb(b)  <=>  a - target <= -lb(b)
                            dbm.add_le(a.clone(), target.clone(), neg);
                        }
                        if let Some(ub_b) = dbm.ub(&b) {
                            // target <= a + ub(b)  <=>  target - a <= ub(b)
                            dbm.add_le(target.clone(), a.clone(), ub_b);
                        }
                        if let Some(lb_a) = dbm.lb(&a)
                            && let Some(neg) = lb_a.checked_neg()
                        {
                            dbm.add_le(b.clone(), target.clone(), neg);
                        }
                        if let Some(ub_a) = dbm.ub(&a) {
                            dbm.add_le(target.clone(), b.clone(), ub_a);
                        }
                        if let (Some(la), Some(lb)) = (dbm.lb(&a), dbm.lb(&b))
                            && let Some(sum) = la.checked_add(lb)
                            && let Some(neg) = sum.checked_neg()
                        {
                            dbm.add_le(Atom::Zero, target.clone(), neg);
                        }
                        if let (Some(ua), Some(ub)) = (dbm.ub(&a), dbm.ub(&b))
                            && let Some(sum) = ua.checked_add(ub)
                        {
                            dbm.add_le(target.clone(), Atom::Zero, sum);
                        }
                        for (rhs_atom, k) in dbm.sum_upper_bounds(&a, &b) {
                            dbm.add_le(target.clone(), rhs_atom, k);
                        }
                        if let Some((hi_atom, bonus)) = dbm.find_diff_eq_sum(&a, &b) {
                            dbm.add_eq(target.clone(), hi_atom, bonus);
                        }
                        // Record exact Layer 2 linear relation `target == a + b`.
                        dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), -1), (b.clone(), -1)], 0);
                        dbm.add_lin_le(&[(target.clone(), -1), (a.clone(), 1), (b.clone(), 1)], 0);
                        let ta = dbm.tnum_of(&a);
                        let tb = dbm.tnum_of(&b);
                        if !ta.is_top() || !tb.is_top() {
                            let tsum = ta.add(tb);
                            if !tsum.is_top() {
                                dbm.add_tnum(target.clone(), tsum);
                            }
                        }
                        // Targeted 2D stride lemma: `y * stride + x < cap` when `0 <= y < h`, `0 <= x < stride`, `h * stride <= cap`.
                        let try_stride = |dbm: &mut Dbm, prod: &Atom, off: &Atom| {
                            if let Some((f1, f2)) = dbm.find_prod_eq(prod)
                                && dbm.is_nonneg(off)
                            {
                                // Case 1: `f1` is `y`, `f2` is `stride`.
                                if dbm.is_nonneg(&f1) && dbm.entails_le(off, &f2, -1) {
                                    for cap in dbm.find_mul_le_for_stride(&f1, &f2) {
                                        dbm.add_le(target.clone(), cap, -1);
                                    }
                                    dbm.apply_nd_stride_step(target, &f1, &f2);
                                }
                                // Case 2: `f2` is `y`, `f1` is `stride`.
                                if dbm.is_nonneg(&f2) && dbm.entails_le(off, &f1, -1) {
                                    for cap in dbm.find_mul_le_for_stride(&f2, &f1) {
                                        dbm.add_le(target.clone(), cap, -1);
                                    }
                                    dbm.apply_nd_stride_step(target, &f2, &f1);
                                }
                            }
                        };
                        try_stride(dbm, &a, &b);
                        try_stride(dbm, &b, &a);
                        // Flat ND stride factoring: `z * (r * c) + y * c == (z * r + y) * c`
                        // so subsequent `+ x` (`0 <= x < c`) triggers the inductive stride lemma.
                        let try_factor_stride = |dbm: &mut Dbm, big: &Atom, small: &Atom| {
                            let Some((bf1, bf2)) = dbm.find_prod_eq(big) else {
                                return;
                            };
                            let Some((sf1, sf2)) = dbm.find_prod_eq(small) else {
                                return;
                            };
                            for (z, prod_rc) in [(&bf1, &bf2), (&bf2, &bf1)] {
                                let Some((p1, p2)) = dbm.find_prod_eq(prod_rc) else {
                                    continue;
                                };
                                for (r, c) in [(&p1, &p2), (&p2, &p1)] {
                                    for (y, sc) in [(&sf1, &sf2), (&sf2, &sf1)] {
                                        if dbm.entails_le(c, sc, 0)
                                            && dbm.entails_le(sc, c, 0)
                                            && dbm.is_nonneg(z)
                                            && dbm.is_nonneg(y)
                                            && dbm.entails_le(y, r, -1)
                                        {
                                            let t_zy = dbm.fresh_temp();
                                            dbm.add_le(Atom::Zero, t_zy.clone(), 0);
                                            for cap in dbm.find_mul_le_for_stride(z, r) {
                                                dbm.add_le(t_zy.clone(), cap, -1);
                                            }
                                            dbm.apply_nd_stride_step(&t_zy, z, r);
                                            dbm.add_prod_eq(target.clone(), t_zy, c.clone());
                                            return;
                                        }
                                    }
                                }
                            }
                        };
                        try_factor_stride(dbm, &a, &b);
                        try_factor_stride(dbm, &b, &a);
                    }
                }
                "-" => {
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if let Some(cb) = dbm.exact(&b)
                        && let Some(neg_cb) = cb.checked_neg()
                    {
                        dbm.add_eq(target.clone(), a.clone(), neg_cb);
                    } else {
                        // Direct difference bounds from closed matrix: `a - b <= diff_ub(a, b)` & `b - a <= diff_ub(b, a)`!
                        if let Some(du) = dbm.diff_ub(&a, &b) {
                            dbm.add_le(target.clone(), Atom::Zero, du);
                        }
                        if let Some(dl) = dbm.diff_ub(&b, &a) {
                            // b - a <= dl => -(a - b) <= dl => 0 - target <= dl
                            dbm.add_le(Atom::Zero, target.clone(), dl);
                        }
                        if let Some(lb_b) = dbm.lb(&b)
                            && let Some(neg) = lb_b.checked_neg()
                        {
                            // target <= a - lb(b)  <=>  target - a <= -lb(b)
                            dbm.add_le(target.clone(), a.clone(), neg);
                        }
                        if let Some(ub_b) = dbm.ub(&b) {
                            // target >= a - ub(b)  <=>  a - target <= ub(b)
                            dbm.add_le(a.clone(), target.clone(), ub_b);
                        }
                        dbm.add_diff_eq(target.clone(), a, b, 0);
                    }
                }
                "*" => {
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if let Some(ca) = dbm.exact(&a) {
                        if ca == 0 {
                            dbm.add_eq(target.clone(), Atom::Zero, 0);
                        } else if ca == 1 {
                            dbm.add_eq(target.clone(), b.clone(), 0);
                        } else if let Some(neg_ca) = ca.checked_neg() {
                            dbm.add_lin_le(&[(target.clone(), 1), (b.clone(), neg_ca)], 0);
                            dbm.add_lin_le(&[(target.clone(), -1), (b.clone(), ca)], 0);
                        }
                    } else if let Some(cb) = dbm.exact(&b) {
                        if cb == 0 {
                            dbm.add_eq(target.clone(), Atom::Zero, 0);
                        } else if cb == 1 {
                            dbm.add_eq(target.clone(), a.clone(), 0);
                        } else if let Some(neg_cb) = cb.checked_neg() {
                            dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), neg_cb)], 0);
                            dbm.add_lin_le(&[(target.clone(), -1), (a.clone(), cb)], 0);
                        }
                    }
                    if dbm.is_pos(&a) && dbm.is_pos(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), -1);
                        dbm.add_le(a.clone(), target.clone(), 0);
                        dbm.add_le(b.clone(), target.clone(), 0);
                        if dbm.lb(&b).is_some_and(|k| k >= 2) {
                            // a >= 1, b >= 2 => a * b >= a + 1 and a * b >= 2
                            dbm.add_le(a.clone(), target.clone(), -1);
                            dbm.add_le(Atom::Zero, target.clone(), -2);
                        }
                        if dbm.lb(&a).is_some_and(|k| k >= 2) {
                            // b >= 1, a >= 2 => a * b >= b + 1 and a * b >= 2
                            dbm.add_le(b.clone(), target.clone(), -1);
                            dbm.add_le(Atom::Zero, target.clone(), -2);
                        }
                    } else if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                    }
                    if let Some(existing) = dbm.find_prod_target(&a, &b) {
                        dbm.add_eq(target.clone(), existing, 0);
                    }
                    dbm.add_prod_eq(target.clone(), a.clone(), b.clone());
                    if dbm.is_nonneg(&a) && dbm.is_pos(&b) {
                        for cap in dbm.find_mul_le_for_stride(&a, &b) {
                            dbm.add_le(target.clone(), cap, -1);
                        }
                        dbm.apply_nd_stride_step(target, &a, &b);
                    }
                    if dbm.is_nonneg(&b) && dbm.is_pos(&a) {
                        for cap in dbm.find_mul_le_for_stride(&b, &a) {
                            dbm.add_le(target.clone(), cap, -1);
                        }
                        dbm.apply_nd_stride_step(target, &b, &a);
                    }
                    if dbm.is_nonzero(&a) && dbm.is_nonzero(&b) {
                        dbm.add_ne(target.clone(), Atom::Zero, 0);
                    }
                    if let (Some(la), Some(ua), Some(lb), Some(ub)) =
                        (dbm.lb(&a), dbm.ub(&a), dbm.lb(&b), dbm.ub(&b))
                        && let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                            la.checked_mul(lb),
                            la.checked_mul(ub),
                            ua.checked_mul(lb),
                            ua.checked_mul(ub),
                        )
                    {
                        let min_p = p1.min(p2).min(p3).min(p4);
                        let max_p = p1.max(p2).max(p3).max(p4);
                        if let Some(neg) = min_p.checked_neg() {
                            dbm.add_le(Atom::Zero, target.clone(), neg);
                        }
                        dbm.add_le(target.clone(), Atom::Zero, max_p);
                    }
                }
                "/" => {
                    // Check Convex Midpoint Lemma B: `(lo + hi) / 2` when `0 <= lo <= hi`.
                    if self.try_convex_midpoint_div(dctx, dbm, target, *left, *right) {
                        return;
                    }
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_pos(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), a.clone(), 0);
                        if dbm.is_pos(&a) && dbm.lb(&b).is_some_and(|k| k >= 2) {
                            // a >= 1, b >= 2 => a / b <= a - 1
                            dbm.add_le(target.clone(), a.clone(), -1);
                        }
                        if dbm.entails_le(&b, &a, 0) {
                            // a >= b > 0 => a / b >= 1
                            dbm.add_le(Atom::Zero, target.clone(), -1);
                        }
                    }
                    // Exact constant-divisor truncating division toward zero in LIA.
                    if let Some(d) = dbm.exact(&b)
                        && d != 0
                        && let Some(abs_d) = d.checked_abs()
                        && abs_d <= (1i128 << 120)
                    {
                        let dm1 = abs_d - 1;
                        if d == 1 {
                            dbm.add_eq(target.clone(), a, 0);
                        } else if d == -1 {
                            dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), 1)], 0);
                            dbm.add_lin_le(&[(target.clone(), -1), (a, -1)], 0);
                        } else {
                            let a_nonneg = dbm.is_nonneg(&a);
                            let a_nonpos = dbm.ub(&a).is_some_and(|u| u <= 0);
                            if a_nonneg {
                                if d > 0 {
                                    dbm.add_le(Atom::Zero, target.clone(), 0);
                                    if (abs_d as u128).is_power_of_two() {
                                        let shift = (abs_d as u128).trailing_zeros();
                                        let t = dbm.tnum_of(&a).shr(shift);
                                        dbm.add_tnum(target.clone(), t);
                                    }
                                } else {
                                    dbm.add_le(target.clone(), Atom::Zero, 0);
                                }
                                // `d * target <= a <= d * target + (|d| - 1)`
                                dbm.add_lin_le(&[(target.clone(), d), (a.clone(), -1)], 0);
                                if let Some(neg_d) = d.checked_neg() {
                                    dbm.add_lin_le(&[(a.clone(), 1), (target.clone(), neg_d)], dm1);
                                }
                            } else if a_nonpos {
                                if d > 0 {
                                    dbm.add_le(target.clone(), Atom::Zero, 0);
                                } else {
                                    dbm.add_le(Atom::Zero, target.clone(), 0);
                                }
                                // `d * target - (|d| - 1) <= a <= d * target`
                                dbm.add_lin_le(&[(target.clone(), d), (a.clone(), -1)], dm1);
                                if let Some(neg_d) = d.checked_neg() {
                                    dbm.add_lin_le(&[(a.clone(), 1), (target.clone(), neg_d)], 0);
                                }
                            } else {
                                // Unknown sign 3-way envelope: `d * target - (|d| - 1) <= a <= d * target + (|d| - 1)`
                                dbm.add_lin_le(&[(target.clone(), d), (a.clone(), -1)], dm1);
                                if let Some(neg_d) = d.checked_neg() {
                                    dbm.add_lin_le(&[(a.clone(), 1), (target.clone(), neg_d)], dm1);
                                }
                            }
                            if let Some(la) = dbm.lb(&a) {
                                if d > 0 {
                                    if let Some(q_lo) = la.checked_div(d)
                                        && let Some(neg) = q_lo.checked_neg()
                                    {
                                        dbm.add_le(Atom::Zero, target.clone(), neg);
                                    }
                                } else if let Some(q_hi) = la.checked_div(d) {
                                    dbm.add_le(target.clone(), Atom::Zero, q_hi);
                                }
                            }
                            if let Some(ua) = dbm.ub(&a) {
                                if d > 0 {
                                    if let Some(q_hi) = ua.checked_div(d) {
                                        dbm.add_le(target.clone(), Atom::Zero, q_hi);
                                    }
                                } else if let Some(q_lo) = ua.checked_div(d)
                                    && let Some(neg) = q_lo.checked_neg()
                                {
                                    dbm.add_le(Atom::Zero, target.clone(), neg);
                                }
                            }
                        }
                    }
                }
                "%" => {
                    // Truncating remainder `a % b` (sign matches `a`, `|a % b| < |b|`).
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_pos(&b) {
                        dbm.add_le(target.clone(), b.clone(), -1);
                        dbm.add_lin_le(&[(target.clone(), -1), (b.clone(), -1)], -1);
                        if dbm.is_nonneg(&a) {
                            dbm.add_le(Atom::Zero, target.clone(), 0);
                            dbm.add_le(target.clone(), a.clone(), 0);
                        } else if dbm.ub(&a).is_some_and(|u| u <= 0) {
                            dbm.add_le(target.clone(), Atom::Zero, 0);
                            dbm.add_le(a.clone(), target.clone(), 0);
                        }
                    } else if dbm.ub(&b).is_some_and(|u| u <= -1) {
                        dbm.add_lin_le(&[(target.clone(), 1), (b.clone(), 1)], -1);
                        dbm.add_le(b.clone(), target.clone(), -1);
                        if dbm.is_nonneg(&a) {
                            dbm.add_le(Atom::Zero, target.clone(), 0);
                            dbm.add_le(target.clone(), a.clone(), 0);
                        } else if dbm.ub(&a).is_some_and(|u| u <= 0) {
                            dbm.add_le(target.clone(), Atom::Zero, 0);
                            dbm.add_le(a.clone(), target.clone(), 0);
                        }
                    } else if dbm.is_nonzero(&b) {
                        if dbm.is_nonneg(&a) {
                            dbm.add_le(Atom::Zero, target.clone(), 0);
                            dbm.add_le(target.clone(), a.clone(), 0);
                        } else if dbm.ub(&a).is_some_and(|u| u <= 0) {
                            dbm.add_le(target.clone(), Atom::Zero, 0);
                            dbm.add_le(a.clone(), target.clone(), 0);
                        }
                        // Sign-agnostic clauses: `b >= 1 => target + b >= 1 && target <= b - 1`,
                        // and `b <= -1 => target - b >= 1 && target + b <= -1`.
                        let b_neg = crate::dbm::ProofPred::diff_le(Some(b.clone()), None, -1);
                        let b_pos = crate::dbm::ProofPred::diff_le(None, Some(b.clone()), -1);
                        if let Some(pos_lo) = crate::dbm::ProofPred::try_lin_le(
                            vec![(target.clone(), -1), (b.clone(), -1)],
                            -1,
                        ) {
                            dbm.assume(&crate::dbm::ProofPred::or(vec![b_neg.clone(), pos_lo]));
                        }
                        dbm.assume(&crate::dbm::ProofPred::or(vec![
                            b_neg,
                            crate::dbm::ProofPred::diff_le(
                                Some(target.clone()),
                                Some(b.clone()),
                                -1,
                            ),
                        ]));
                        dbm.assume(&crate::dbm::ProofPred::or(vec![
                            b_pos.clone(),
                            crate::dbm::ProofPred::diff_le(
                                Some(b.clone()),
                                Some(target.clone()),
                                -1,
                            ),
                        ]));
                        if let Some(neg_hi) = crate::dbm::ProofPred::try_lin_le(
                            vec![(target.clone(), 1), (b.clone(), 1)],
                            -1,
                        ) {
                            dbm.assume(&crate::dbm::ProofPred::or(vec![b_pos, neg_hi]));
                        }
                    }
                    if let Some(d) = dbm.exact(&b)
                        && d != 0
                        && let Some(abs_d) = d.checked_abs()
                    {
                        if abs_d == 1 {
                            dbm.add_eq(target.clone(), Atom::Zero, 0);
                        } else if dbm.is_nonneg(&a) {
                            let pm1 = abs_d - 1;
                            if dbm.entails_le(&a, &Atom::Zero, pm1) {
                                dbm.add_eq(target.clone(), a.clone(), 0);
                            }
                            if (abs_d as u128).is_power_of_two() {
                                let t = dbm.tnum_of(&a).bitand(lang_dbm::Tnum::from_const(pm1));
                                dbm.add_tnum(target.clone(), t);
                            }
                        }
                    }
                }
                "&" => {
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), b.clone(), 0);
                    }
                    if dbm.is_nonneg(&a) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), a.clone(), 0);
                    }
                    let ta = dbm.tnum_of(&a);
                    let tb = dbm.tnum_of(&b);
                    let tres = ta.bitand(tb);
                    if !tres.is_top() {
                        dbm.add_tnum(target.clone(), tres);
                    }
                }
                "|" => {
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                    }
                    let tres = dbm.tnum_of(&a).bitor(dbm.tnum_of(&b));
                    if !tres.is_top() {
                        dbm.add_tnum(target.clone(), tres);
                    }
                }
                "^" => {
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                    }
                    let tres = dbm.tnum_of(&a).bitxor(dbm.tnum_of(&b));
                    if !tres.is_top() {
                        dbm.add_tnum(target.clone(), tres);
                    }
                }
                "<<" => {
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(a.clone(), target.clone(), 0);
                        if dbm.is_pos(&a) && dbm.is_pos(&b) {
                            // a >= 1, b >= 1 => (a << b) >= a + 1 and >= 2
                            dbm.add_le(a.clone(), target.clone(), -1);
                            dbm.add_le(Atom::Zero, target.clone(), -2);
                        }
                    }
                    if let Some(s) = dbm.exact(&b)
                        && (0..=120).contains(&s)
                    {
                        let p = 1i128 << (s as u32);
                        dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), -p)], 0);
                        dbm.add_lin_le(&[(target.clone(), -1), (a.clone(), p)], 0);
                        let tres = dbm.tnum_of(&a).shl(s as u32);
                        if !tres.is_top() {
                            dbm.add_tnum(target.clone(), tres);
                        }
                        if let Some(la) = dbm.lb(&a)
                            && let Some(lo) = la.checked_mul(p)
                            && let Some(neg) = lo.checked_neg()
                        {
                            dbm.add_le(Atom::Zero, target.clone(), neg);
                        }
                        if let Some(ua) = dbm.ub(&a)
                            && let Some(hi) = ua.checked_mul(p)
                        {
                            dbm.add_le(target.clone(), Atom::Zero, hi);
                        }
                    } else if dbm.tnum_of(&a).known_pow2 && dbm.is_nonneg(&b) {
                        // `2^k << s` with `s >= 0` is still a power of two (`>= 1`).
                        let mut pow2 = lang_dbm::Tnum::nonneg();
                        pow2.known_pow2 = true;
                        dbm.add_tnum(target.clone(), pow2);
                    }
                }
                ">>" => {
                    // Unconditional arithmetic floor right shift: `2^s * q <= a <= 2^s * q + 2^s - 1`.
                    let a = self
                        .resolve_place_in(dctx.file, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *left));
                    let b = self
                        .resolve_place_in(dctx.file, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), a.clone(), 0);
                        if dbm.is_pos(&a) && dbm.is_pos(&b) {
                            dbm.add_le(target.clone(), a.clone(), -1);
                        }
                        if let (Some(ua), Some(lb)) = (dbm.ub(&a), dbm.lb(&b))
                            && ua >= 0
                            && lb >= 0
                        {
                            let shifted = if lb >= 127 { 0 } else { ua >> (lb as u32) };
                            dbm.add_le(target.clone(), Atom::Zero, shifted);
                        }
                    }
                    if let Some(s) = dbm.exact(&b)
                        && (0..=120).contains(&s)
                    {
                        let p = 1i128 << (s as u32);
                        let pm1 = p - 1;
                        if s == 0 {
                            dbm.add_eq(target.clone(), a, 0);
                        } else {
                            dbm.add_lin_le(&[(target.clone(), p), (a.clone(), -1)], 0);
                            dbm.add_lin_le(&[(a.clone(), 1), (target.clone(), -p)], pm1);
                            let tres = dbm.tnum_of(&a).shr(s as u32);
                            if !tres.is_top() {
                                dbm.add_tnum(target.clone(), tres);
                            }
                            if let Some(la) = dbm.lb(&a)
                                && let Some(neg) = la.div_euclid(p).checked_neg()
                            {
                                dbm.add_le(Atom::Zero, target.clone(), neg);
                            }
                            if let Some(ua) = dbm.ub(&a) {
                                dbm.add_le(target.clone(), Atom::Zero, ua.div_euclid(p));
                            }
                        }
                    }
                }
                _ => {}
            },
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                if self
                    .types
                    .get(&ast.expr(*base).span)
                    .is_some_and(|t| self.normalize(t) == Ty::Bytes)
                {
                    dbm.add_le(Atom::Zero, target.clone(), 0);
                    dbm.add_le(target.clone(), Atom::Zero, 255);
                }
                if let Some(base_place) = self.resolve_place_in(dctx.file, *base)
                    && !self.container_key_contains_f64_in(dctx, *base)
                {
                    let idx_atom = self
                        .key_expr_to_atom(dctx, dbm, *index)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, *index));
                    dbm.add_select(&base_place, idx_atom.clone(), target.clone());
                    dbm.instantiate_foralls_at(&base_place, &idx_atom, target);
                }
                if let Some(elem_ty) = self.types.get(&ast.expr(expr).span).cloned() {
                    self.constrain_atom_from_ty(dctx, dbm, target, &elem_ty);
                }
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                let mut then_dbm = dbm.clone();
                if let Some(cond) = condition.as_single_expr() {
                    self.relate_proofs_in_dbm(dctx, &mut then_dbm, cond, true);
                }
                self.constrain_expr(dctx, &mut then_dbm, target, *yes);
                let mut else_dbm = dbm.clone();
                if let Some(cond) = condition.as_single_expr() {
                    self.relate_proofs_in_dbm(dctx, &mut else_dbm, cond, false);
                }
                self.constrain_expr(dctx, &mut else_dbm, target, *no);
                *dbm = Dbm::join(&then_dbm, &else_dbm);
            }
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.constrain_expr(dctx, dbm, target, tail);
                }
            }
            _ => {}
        }
    }

    /// Convex Midpoint Lemma A: `lo + (hi - lo) / k` with constant `k >= 2`:
    /// `lo <= hi => lo <= target <= hi`, and `lo < hi => lo <= target <= hi - 1`.
    pub(super) fn try_convex_midpoint_add(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        lo_expr: ExprId,
        div_expr: ExprId,
    ) -> bool {
        let ast = self.ast(dctx.file);
        let Expr::Binary {
            op,
            left: diff_expr,
            right: denom_expr,
        } = &ast.expr(div_expr).value
        else {
            return false;
        };
        if op.value != "/" {
            return false;
        }
        let Some(k) = self.const_int_in_dbm(dctx, dbm, *denom_expr) else {
            return false;
        };
        if k < 2 {
            return false;
        }
        let Expr::Binary {
            op: sub_op,
            left: hi_expr,
            right: lo_expr2,
        } = &ast.expr(*diff_expr).value
        else {
            return false;
        };
        if sub_op.value != "-" {
            return false;
        }
        let lo = self.expr_to_atom(dctx, dbm, lo_expr);
        let lo2 = self.expr_to_atom(dctx, dbm, *lo_expr2);
        if !(lo == lo2 || (dbm.entails_le(&lo, &lo2, 0) && dbm.entails_le(&lo2, &lo, 0))) {
            return false;
        }
        let hi = self.expr_to_atom(dctx, dbm, *hi_expr);
        if !dbm.entails_le(&lo, &hi, 0) {
            return false;
        }
        // lo <= target
        dbm.add_le(lo.clone(), target.clone(), 0);
        if dbm.entails_le(&lo, &hi, -1) {
            // lo < hi => target <= hi - 1
            dbm.add_le(target.clone(), hi, -1);
        } else {
            // lo <= hi => target <= hi
            dbm.add_le(target.clone(), hi, 0);
        }
        true
    }

    /// Convex Midpoint Lemma B: `(lo + hi) / 2` when `0 <= lo <= hi` (or `0 <= hi <= lo`).
    pub(super) fn try_convex_midpoint_div(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        sum_expr: ExprId,
        denom_expr: ExprId,
    ) -> bool {
        if self.const_int_in_dbm(dctx, dbm, denom_expr) != Some(2) {
            return false;
        }
        let Expr::Binary { op, left, right } = &self.ast(dctx.file).expr(sum_expr).value else {
            return false;
        };
        if op.value != "+" {
            return false;
        }
        let a = self.expr_to_atom(dctx, dbm, *left);
        let b = self.expr_to_atom(dctx, dbm, *right);
        if !dbm.is_nonneg(&a) || !dbm.is_nonneg(&b) {
            return false;
        }
        let (lo, hi) = if dbm.entails_le(&a, &b, 0) {
            (a, b)
        } else if dbm.entails_le(&b, &a, 0) {
            (b, a)
        } else {
            return false;
        };
        dbm.add_le(lo.clone(), target.clone(), 0);
        if dbm.entails_le(&lo, &hi, -1) {
            dbm.add_le(target.clone(), hi, -1);
        } else {
            dbm.add_le(target.clone(), hi, 0);
        }
        true
    }

    pub(crate) fn expr_to_atom(&self, dctx: DbmCtx<'_>, dbm: &mut Dbm, expr: ExprId) -> Atom {
        if let Some(c) = self.const_int_in_dbm(dctx, dbm, expr) {
            if c == 0 {
                return Atom::Zero;
            }
            let t = dbm.fresh_temp();
            dbm.add_eq(t.clone(), Atom::Zero, c);
            return t;
        }
        if let Some(v) = self.eval_const_f64_bound(dctx.file, expr) {
            return Atom::KeyConst(KeyConst::F64(v.to_bits()));
        }
        if let Some(p) = self.resolve_place_in(dctx.file, expr) {
            let a = Atom::Val(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        if let Some(inner_arg) = self.erased_pre_in_len_call(dctx.file, expr)
            && let Some(p) = self.resolve_place_in(dctx.file, inner_arg)
        {
            let a = Atom::EntryLen(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        if let Some((_, Intrinsic::ProofLen, val_args)) = self.erased_type_fn_call(dctx.file, expr)
            && let [arg] = val_args.as_slice()
            && let Some(p) = self.resolve_place_in(dctx.file, *arg)
        {
            let a = Atom::Len(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        if let Expr::Call { callee, args } = &self.ast(dctx.file).expr(expr).value
            && let Expr::Path(path) = &self.ast(dctx.file).expr(*callee).value
            && let Some(id) = self.resolve(path.span)
            && matches!(
                self.hir.intrinsic(id),
                Some(Intrinsic::Len | Intrinsic::ProofLen)
            )
            && let [arg] = args.as_slice()
            && let Some(p) = self.resolve_place_in(dctx.file, arg.value)
        {
            let a = Atom::Len(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        let t = dbm.fresh_temp();
        self.constrain_expr(dctx, dbm, &t, expr);
        if let Some(ty) = self
            .types
            .get(&self.ast(dctx.file).expr(expr).span)
            .cloned()
            && let Ty::Refined(_, refs) = self.normalize(&ty)
        {
            let subj = LinExpr::Pos {
                atom: t.clone(),
                offset: 0,
            };
            for r in &refs {
                match r {
                    crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                        if let Some(lo_b) = lo
                            && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                            && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                        {
                            dbm.assume(&pred);
                        }
                        if let Some(hi_b) = hi
                            && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                            && let Some(pred) = LinExpr::compare(
                                if *inclusive { "<=" } else { "<" },
                                subj.clone(),
                                hi_lin,
                            )
                        {
                            dbm.assume(&pred);
                        }
                    }
                    crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                        if let Some(lo_b) = lo
                            && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, lo_b)
                        {
                            dbm.assume(&crate::dbm::ProofPred::FloatBound {
                                atom: t.clone(),
                                constraint: crate::dbm::FloatConstraint::Ge,
                                rhs: Some(rhs),
                                negated: false,
                            });
                        }
                        if let Some(hi_b) = hi
                            && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, hi_b)
                        {
                            dbm.assume(&crate::dbm::ProofPred::FloatBound {
                                atom: t.clone(),
                                constraint: if *inclusive {
                                    crate::dbm::FloatConstraint::Le
                                } else {
                                    crate::dbm::FloatConstraint::Lt
                                },
                                rhs: Some(rhs),
                                negated: false,
                            });
                        }
                    }
                    crate::TypeRefinement::SingletonExpr(b) => {
                        if let Some(rhs) = self.bound_expr_to_lin(dctx, dbm, b)
                            && let Some(pred) = LinExpr::compare("==", subj.clone(), rhs)
                        {
                            dbm.assume(&pred);
                        }
                    }
                    _ => {}
                }
            }
        }
        t
    }

    pub(crate) fn literal_collection_len_in(&self, file: FileId, expr: ExprId) -> Option<usize> {
        let ast = self.ast(file);
        let span = ast.expr(expr).span;
        if let Some(val) = self.staging.static_values.get(&span) {
            match val {
                Value::Str(s) => return Some(s.chars().count()),
                Value::Bytes(b) => return Some(b.len()),
                Value::Array(items) => return Some(items.len()),
                Value::Map(entries) => return Some(entries.len()),
                _ => {}
            }
        }
        match &ast.expr(expr).value {
            Expr::Array(items) => Some(items.len()),
            Expr::Map(entries) if entries.is_empty() => Some(0),
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::Str(s) => Some(s.chars().count()),
                Value::Bytes(b) => Some(b.len()),
                _ => None,
            },
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                match self.static_constant_value(id)? {
                    Value::Str(s) => Some(s.chars().count()),
                    Value::Bytes(b) => Some(b.len()),
                    Value::Array(items) => Some(items.len()),
                    Value::Map(entries) => Some(entries.len()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn literal_collection_len(&self, env: &Env, expr: ExprId) -> Option<usize> {
        self.literal_collection_len_in(env.ctx.file, expr)
    }

    pub(crate) fn constrain_atom_from_ty(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        ty: &Ty,
    ) {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    dbm.add_eq(target.clone(), Atom::Zero, c);
                }
            }
            Ty::Refined(base, refs) => {
                self.constrain_atom_from_ty(dctx, dbm, target, base);
                let subj = LinExpr::Pos {
                    atom: target.clone(),
                    offset: 0,
                };
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                                && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                dbm.assume(&pred);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                                && let Some(pred) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj.clone(),
                                    hi_lin,
                                )
                            {
                                dbm.assume(&pred);
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, lo_b)
                            {
                                dbm.assume(&crate::dbm::ProofPred::FloatBound {
                                    atom: target.clone(),
                                    constraint: crate::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, hi_b)
                            {
                                dbm.assume(&crate::dbm::ProofPred::FloatBound {
                                    atom: target.clone(),
                                    constraint: if *inclusive {
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            if let Atom::Val(place) = target {
                                let len_subj = LinExpr::Pos {
                                    atom: Atom::Len(place.clone()),
                                    offset: 0,
                                };
                                if let Some(lo_b) = lo
                                    && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                                    && let Some(pred) =
                                        LinExpr::compare("<=", lo_lin, len_subj.clone())
                                {
                                    dbm.assume(&pred);
                                }
                                if let Some(hi_b) = hi
                                    && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                                    && let Some(pred) = LinExpr::compare(
                                        if *inclusive { "<=" } else { "<" },
                                        len_subj,
                                        hi_lin,
                                    )
                                {
                                    dbm.assume(&pred);
                                }
                            }
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let mut disj = Vec::new();
                            for m in members {
                                match m {
                                    crate::ValueUnionMember::Literal(Value::Int(n)) => {
                                        if let Some(c) = n.to_i128() {
                                            disj.push(crate::dbm::ProofPred::diff_eq(
                                                Some(target.clone()),
                                                None,
                                                c,
                                            ));
                                        }
                                    }
                                    crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let mut parts = Vec::new();
                                        if let Some(lo_b) = lo
                                            && let Some(lo_lin) =
                                                self.bound_expr_to_lin(dctx, dbm, lo_b)
                                            && let Some(p) =
                                                LinExpr::compare("<=", lo_lin, subj.clone())
                                        {
                                            parts.push(p);
                                        }
                                        if let Some(hi_b) = hi
                                            && let Some(hi_lin) =
                                                self.bound_expr_to_lin(dctx, dbm, hi_b)
                                            && let Some(p) = LinExpr::compare(
                                                if *inclusive { "<=" } else { "<" },
                                                subj.clone(),
                                                hi_lin,
                                            )
                                        {
                                            parts.push(p);
                                        }
                                        if !parts.is_empty() {
                                            disj.push(crate::dbm::ProofPred::and(parts));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !disj.is_empty() && disj.len() == members.len() {
                                dbm.assume(&crate::dbm::ProofPred::or(disj));
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(bound) => {
                            if let Some(lin) = self.bound_expr_to_lin(dctx, dbm, bound)
                                && let Some(p) = LinExpr::compare("==", subj.clone(), lin)
                            {
                                dbm.assume(&p);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn eval_f64_facts(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> lang_dbm::FloatFacts {
        use lang_dbm::FloatFacts;
        if let Some(v) = self.eval_const_f64_bound(dctx.file, expr) {
            return FloatFacts::from_const(v);
        }
        if let Some(place) = self.resolve_place_in(dctx.file, expr) {
            return dbm.float_facts_of(&Atom::Val(place));
        }
        let ast = self.ast(dctx.file);
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_f64_facts(dctx, dbm, *value).neg()
            }
            Expr::Binary { op, left, right } => {
                let fa = self.eval_f64_facts(dctx, dbm, *left);
                let fb = self.eval_f64_facts(dctx, dbm, *right);
                match op.value.as_str() {
                    "+" => fa.add(&fb),
                    "-" => fa.sub(&fb),
                    "*" => fa.mul(&fb),
                    "/" => fa.div(&fb),
                    _ => FloatFacts::default(),
                }
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    let def = self.hir.definition(id);
                    if self.hir.is_stdlib_file(def.name.span.file) {
                        let module = self.hir.primitive_module(id);
                        match (module, def.name.value.as_str()) {
                            (Some("Numeric"), "to_f64") => {
                                if let [arg] = args.as_slice() {
                                    let a = self.expr_to_atom(dctx, dbm, arg.value);
                                    return FloatFacts::from_int_range(dbm.lb(&a), dbm.ub(&a));
                                }
                            }
                            (Some("Math"), "abs") => {
                                if let [arg] = args.as_slice() {
                                    return self.eval_f64_facts(dctx, dbm, arg.value).abs();
                                }
                            }
                            (Some("Math"), "sqrt") => {
                                if let [arg] = args.as_slice() {
                                    return self.eval_f64_facts(dctx, dbm, arg.value).sqrt();
                                }
                            }
                            (Some("Math"), "min") => {
                                if let [a, b] = args.as_slice() {
                                    let fa = self.eval_f64_facts(dctx, dbm, a.value);
                                    let fb = self.eval_f64_facts(dctx, dbm, b.value);
                                    return fa.min(&fb);
                                }
                            }
                            (Some("Math"), "max") => {
                                if let [a, b] = args.as_slice() {
                                    let fa = self.eval_f64_facts(dctx, dbm, a.value);
                                    let fb = self.eval_f64_facts(dctx, dbm, b.value);
                                    return fa.max(&fb);
                                }
                            }
                            (Some("Math"), "clamp") => {
                                if let [x, lo, hi] = args.as_slice() {
                                    let fx = self.eval_f64_facts(dctx, dbm, x.value);
                                    let flo = self.eval_f64_facts(dctx, dbm, lo.value);
                                    let fhi = self.eval_f64_facts(dctx, dbm, hi.value);
                                    return fx.clamp(&flo, &fhi);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                FloatFacts::default()
            }
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.eval_f64_facts(dctx, dbm, tail)
                } else {
                    FloatFacts::default()
                }
            }
            _ => FloatFacts::default(),
        }
    }

    pub(crate) fn constrain_len_expr(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        expr: ExprId,
    ) {
        if dbm.unsat {
            return;
        }
        dbm.add_le(Atom::Zero, target.clone(), 0);
        if let Some(n) = self.literal_collection_len_in(dctx.file, expr) {
            dbm.add_eq(target.clone(), Atom::Zero, n as i128);
            return;
        }
        if let Some(place) = self.resolve_place_in(dctx.file, expr) {
            dbm.add_eq(target.clone(), Atom::Len(place), 0);
            if let Some(ty) = self
                .types
                .get(&self.ast(dctx.file).expr(expr).span)
                .cloned()
                && let Ty::Refined(_, refs) = self.normalize(&ty)
            {
                let subj = LinExpr::Pos {
                    atom: target.clone(),
                    offset: 0,
                };
                for r in &refs {
                    if let crate::TypeRefinement::ArrayLen { lo, hi, inclusive } = r {
                        if let Some(lo_b) = lo
                            && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                            && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                        {
                            dbm.assume(&pred);
                        }
                        if let Some(hi_b) = hi
                            && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                            && let Some(pred) = LinExpr::compare(
                                if *inclusive { "<=" } else { "<" },
                                subj.clone(),
                                hi_lin,
                            )
                        {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            return;
        }
        if let Some(ty) = self
            .types
            .get(&self.ast(dctx.file).expr(expr).span)
            .cloned()
            && let Ty::Refined(_, refs) = self.normalize(&ty)
        {
            let subj = LinExpr::Pos {
                atom: target.clone(),
                offset: 0,
            };
            for r in &refs {
                if let crate::TypeRefinement::ArrayLen { lo, hi, inclusive } = r {
                    if let Some(lo_b) = lo
                        && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                        && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                    {
                        dbm.assume(&pred);
                    }
                    if let Some(hi_b) = hi
                        && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                        && let Some(pred) = LinExpr::compare(
                            if *inclusive { "<=" } else { "<" },
                            subj.clone(),
                            hi_lin,
                        )
                    {
                        dbm.assume(&pred);
                    }
                }
            }
        }
        let ast = self.ast(dctx.file);
        match &ast.expr(expr).value {
            Expr::Path(_) => {
                if let Some((_, Intrinsic::Pre, val_args)) =
                    self.erased_type_fn_call(dctx.file, expr)
                    && let [arg] = val_args.as_slice()
                    && let Some(place) = self.resolve_place_in(dctx.file, *arg)
                {
                    dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                }
            }
            Expr::Wrap { args, .. } => {
                if let [arg] = args.as_slice() {
                    self.constrain_len_expr(dctx, dbm, target, arg.value);
                }
            }
            Expr::Raw(base) => {
                self.constrain_len_expr(dctx, dbm, target, *base);
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(place) = self.resolve_place_in(dctx.file, arg.value)
                {
                    dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                    return;
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                    && let [arg] = args.as_slice()
                {
                    self.constrain_len_expr(dctx, dbm, target, arg.value);
                    return;
                }
                if let Some(proofs) = dctx.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload {
                            continue;
                        }
                        if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                            ReturnAtom::SubjectLen(p) if p.is_empty() => Some(target.clone()),
                            ReturnAtom::Caller(a) => Some(a.clone()),
                            _ => None,
                        }) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = ast.expr(*index).value
                {
                    self.constrain_slice_len(
                        dctx,
                        dbm,
                        target,
                        *base,
                        RangeBounds {
                            start,
                            end,
                            inclusive,
                        },
                        false,
                    );
                }
            }
            Expr::Binary { op, left, right } if op.value == "+" => {
                // `str + str` and `bytes + bytes` concatenation length: `len(a + b) == len(a) + len(b)`.
                let expr_ty = self.types.get(&ast.expr(expr).span);
                let is_concat = expr_ty.is_some_and(|t| {
                    matches!(self.normalize(t).erased_base(), Ty::Str | Ty::Bytes)
                });
                if is_concat {
                    let la = dbm.fresh_temp();
                    let lb = dbm.fresh_temp();
                    self.constrain_len_expr(dctx, dbm, &la, *left);
                    self.constrain_len_expr(dctx, dbm, &lb, *right);
                    if let Some(cb) = dbm.exact(&lb) {
                        dbm.add_eq(target.clone(), la, cb);
                    } else if let Some(ca) = dbm.exact(&la) {
                        dbm.add_eq(target.clone(), lb, ca);
                    } else {
                        dbm.add_le(la.clone(), target.clone(), 0);
                        dbm.add_le(lb.clone(), target.clone(), 0);
                        if let (Some(lla), Some(llb)) = (dbm.lb(&la), dbm.lb(&lb))
                            && let Some(sum) = lla.checked_add(llb)
                            && let Some(neg) = sum.checked_neg()
                        {
                            dbm.add_le(Atom::Zero, target.clone(), neg);
                        }
                        if let (Some(ula), Some(ulb)) = (dbm.ub(&la), dbm.ub(&lb))
                            && let Some(sum) = ula.checked_add(ulb)
                        {
                            dbm.add_le(target.clone(), Atom::Zero, sum);
                        }
                        dbm.add_lin_le(
                            &[(target.clone(), 1), (la.clone(), -1), (lb.clone(), -1)],
                            0,
                        );
                        dbm.add_lin_le(&[(target.clone(), -1), (la, 1), (lb, 1)], 0);
                    }
                }
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                let mut then_dbm = dbm.clone();
                if let Some(cond) = condition.as_single_expr() {
                    self.relate_proofs_in_dbm(dctx, &mut then_dbm, cond, true);
                }
                self.constrain_len_expr(dctx, &mut then_dbm, target, *yes);
                let mut else_dbm = dbm.clone();
                if let Some(cond) = condition.as_single_expr() {
                    self.relate_proofs_in_dbm(dctx, &mut else_dbm, cond, false);
                }
                self.constrain_len_expr(dctx, &mut else_dbm, target, *no);
                *dbm = Dbm::join(&then_dbm, &else_dbm);
            }
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.constrain_len_expr(dctx, dbm, target, tail);
                }
            }
            _ => {}
        }
    }

    pub(super) fn constrain_slice_len(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        base: ExprId,
        bounds: RangeBounds,
        assume_valid: bool,
    ) {
        let RangeBounds {
            start,
            end,
            inclusive,
        } = bounds;
        if dbm.unsat {
            return;
        }
        let base_len = if let Some(p) = self.resolve_place_in(dctx.file, base) {
            let a = Atom::Len(p);
            dbm.ensure_atom(a.clone());
            a
        } else if let Some(n) = self.literal_collection_len_in(dctx.file, base) {
            let t = dbm.fresh_temp();
            dbm.add_eq(t.clone(), Atom::Zero, n as i128);
            t
        } else {
            let t = dbm.fresh_temp();
            self.constrain_len_expr(dctx, dbm, &t, base);
            t
        };
        let lo_atom = match start {
            Some(lo) => self.expr_to_atom(dctx, dbm, lo),
            None => Atom::Zero,
        };
        let hi_atom = match end {
            Some(hi) => self.expr_to_atom(dctx, dbm, hi),
            None => base_len.clone(),
        };
        let bonus: i128 = i128::from(inclusive);
        // Soundness guard: only assert slice length equality when bounds are valid in `dbm`
        // (or already validated at runtime by `Some(sub)` unwrap of `xs?[a..b]`).
        // This prevents an ill-typed/out-of-bounds slice from poisoning `dbm.unsat`!
        let valid = if assume_valid {
            dbm.add_le(Atom::Zero, lo_atom.clone(), 0);
            dbm.add_le(lo_atom.clone(), hi_atom.clone(), 0);
            dbm.add_le(
                hi_atom.clone(),
                base_len.clone(),
                if inclusive { -1 } else { 0 },
            );
            !dbm.unsat
        } else {
            dbm.is_nonneg(&lo_atom)
                && dbm.entails_le(&lo_atom, &hi_atom, 0)
                && dbm.entails_le(&hi_atom, &base_len, if inclusive { -1 } else { 0 })
        };
        if !valid {
            return;
        }
        dbm.add_le(target.clone(), base_len.clone(), 0);
        if let (Some(c_lo), Some(c_hi)) = (dbm.exact(&lo_atom), dbm.exact(&hi_atom))
            && let Some(len) = c_hi.checked_sub(c_lo).and_then(|d| d.checked_add(bonus))
            && len >= 0
        {
            dbm.add_eq(target.clone(), Atom::Zero, len);
        } else if lo_atom == Atom::Zero && !inclusive {
            dbm.add_eq(target.clone(), hi_atom.clone(), 0);
        } else if let Some(c_lo) = dbm.exact(&lo_atom)
            && let Some(offset) = bonus.checked_sub(c_lo)
        {
            dbm.add_eq(target.clone(), hi_atom.clone(), offset);
        } else {
            dbm.add_diff_eq(target.clone(), hi_atom.clone(), lo_atom.clone(), bonus);
            if let Some(d_ub) = dbm.diff_ub(&hi_atom, &lo_atom)
                && let Some(u) = d_ub.checked_add(bonus)
            {
                dbm.add_le(target.clone(), Atom::Zero, u);
            }
            if let Some(d_lb) = dbm.diff_ub(&lo_atom, &hi_atom)
                && let Some(l) = d_lb.checked_sub(bonus)
            {
                dbm.add_le(Atom::Zero, target.clone(), l);
            }
        }
    }
}
