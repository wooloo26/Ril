mod atoms;
mod len;

use lang_hir::Intrinsic;
use lang_syntax::syntax::{Expr, ExprId};

use crate::{
    Ty,
    check::Checker,
    env::DbmCtx,
    proofs::ReturnAtom,
    solver::{Atom, Dbm},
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
        // 1b. Strict IEEE-754 `f32`/`f64`/`Float` interval transfer functions.
        if self
            .types
            .get(&self.ast(dctx.file).expr(expr).span)
            .is_some_and(|t| self.is_float_scalar_in(dctx.generics, t))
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
            Expr::Call { .. } | Expr::Pipeline { .. } => {
                if let Some((callee, args, propagate)) = self.desugar_call_like(dctx.file, expr) {
                    if !propagate {
                        // `pre(x)`
                        if let Expr::Path(path) = &ast.expr(callee).value
                            && let Some(id) = self.resolve(path.span)
                            && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                            && let [arg] = args.as_slice()
                            && let Some(place) = self.resolve_place_in(dctx.file, *arg)
                        {
                            dbm.add_eq(target.clone(), Atom::EntryVal(place), 0);
                            return;
                        }
                        // `len(x)`
                        if let Expr::Path(path) = &ast.expr(callee).value
                            && let Some(id) = self.resolve(path.span)
                            && matches!(
                                self.hir.intrinsic(id),
                                Some(Intrinsic::Len | Intrinsic::ProofLen)
                            )
                            && let [arg] = args.as_slice()
                        {
                            self.constrain_len_expr(dctx, dbm, target, *arg);
                            return;
                        }
                    }
                    // Inline call return proofs (honoring `propagate` for `|>` vs `|>?`).
                    if let Some(proofs) = dctx.call_proofs.get(&expr) {
                        for cp in proofs {
                            if cp.is_payload != propagate {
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
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let is_float = self
                    .types
                    .get(&ast.expr(expr).span)
                    .is_some_and(|t| self.is_float_scalar_in(dctx.generics, t));
                if is_float {
                    if let Some(vp) = self.resolve_place_in(dctx.file, *value) {
                        let va = Atom::Val(vp);
                        dbm.assume(&crate::solver::ProofPred::or(vec![
                            crate::solver::ProofPred::FloatBound {
                                atom: va.clone(),
                                constraint: crate::solver::FloatConstraint::Finite,
                                rhs: None,
                                negated: true,
                            },
                            crate::solver::ProofPred::FloatBound {
                                atom: target.clone(),
                                constraint: crate::solver::FloatConstraint::Finite,
                                rhs: None,
                                negated: false,
                            },
                        ]));
                        dbm.assume(&crate::solver::ProofPred::or(vec![
                            crate::solver::ProofPred::FloatBound {
                                atom: va,
                                constraint: crate::solver::FloatConstraint::NonNaN,
                                rhs: None,
                                negated: true,
                            },
                            crate::solver::ProofPred::FloatBound {
                                atom: target.clone(),
                                constraint: crate::solver::FloatConstraint::NonNaN,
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
                        let b_neg = crate::solver::ProofPred::diff_le(Some(b.clone()), None, -1);
                        let b_pos = crate::solver::ProofPred::diff_le(None, Some(b.clone()), -1);
                        if let Some(pos_lo) = crate::solver::ProofPred::try_lin_le(
                            vec![(target.clone(), -1), (b.clone(), -1)],
                            -1,
                        ) {
                            dbm.assume(&crate::solver::ProofPred::or(vec![b_neg.clone(), pos_lo]));
                        }
                        dbm.assume(&crate::solver::ProofPred::or(vec![
                            b_neg,
                            crate::solver::ProofPred::diff_le(
                                Some(target.clone()),
                                Some(b.clone()),
                                -1,
                            ),
                        ]));
                        dbm.assume(&crate::solver::ProofPred::or(vec![
                            b_pos.clone(),
                            crate::solver::ProofPred::diff_le(
                                Some(b.clone()),
                                Some(target.clone()),
                                -1,
                            ),
                        ]));
                        if let Some(neg_hi) = crate::solver::ProofPred::try_lin_le(
                            vec![(target.clone(), 1), (b.clone(), 1)],
                            -1,
                        ) {
                            dbm.assume(&crate::solver::ProofPred::or(vec![b_pos, neg_hi]));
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
                                let t = dbm.tnum_of(&a).bitand(lang_solver::Tnum::from_const(pm1));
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
                        let mut pow2 = lang_solver::Tnum::nonneg();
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
                "??" => {
                    // `left ?? right`: join `Some(payload)` branch with `None -> right` branch
                    // (pruning `right` when `left` is statically proved `Some`).
                    let mut left_dbm = dbm.clone();
                    let mut left_proved_some = false;
                    let mut left_proved_none = false;
                    if let Some((callee, args, false)) = self.desugar_call_like(dctx.file, *left)
                        && let Expr::Path(path) = &ast.expr(callee).value
                        && let Some(cid) = self.resolve(path.span)
                        && matches!(
                            self.hir.definition(cid).kind,
                            lang_hir::DefinitionKind::Variant(parent)
                                if self.hir.std_type(parent) == Some(lang_hir::StdType::Option)
                        )
                        && self.hir.definition(cid).name.value == "Some"
                        && let [arg] = args.as_slice()
                    {
                        left_proved_some = true;
                        self.constrain_expr(dctx, &mut left_dbm, target, *arg);
                    } else if self.is_none_in(dctx.file, *left) {
                        left_dbm.unsat = true;
                    } else {
                        if let Some(lp) = self.resolve_place_in(dctx.file, *left) {
                            let la = Atom::Val(lp);
                            if left_dbm.entails_is_tag(&la, "Some")
                                || left_dbm.entails_not_tag(&la, "None")
                            {
                                left_proved_some = true;
                            } else if left_dbm.entails_is_tag(&la, "None") {
                                left_proved_none = true;
                                left_dbm.unsat = true;
                            } else {
                                left_dbm.add_is_tag(la, "Some".to_owned());
                            }
                        }
                        if !left_proved_none {
                            if let Some(lty) = self.types.get(&ast.expr(*left).span).cloned()
                                && let Some(payload_ty) = self.normalize(&lty).as_option(self.hir)
                            {
                                self.constrain_atom_from_ty(
                                    dctx,
                                    &mut left_dbm,
                                    target,
                                    payload_ty,
                                );
                            }
                            if let Some(proofs) = dctx.call_proofs.get(left) {
                                for cp in proofs {
                                    if !cp.is_payload {
                                        continue;
                                    }
                                    if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                                        ReturnAtom::SubjectVal(p) if p.is_empty() => {
                                            Some(target.clone())
                                        }
                                        ReturnAtom::Caller(a) => Some(a.clone()),
                                        _ => None,
                                    }) {
                                        left_dbm.assume(&pred);
                                    }
                                }
                            }
                            if let Expr::Index {
                                base,
                                index,
                                safe: true,
                            } = &ast.expr(*left).value
                            {
                                if self
                                    .types
                                    .get(&ast.expr(*base).span)
                                    .is_some_and(|t| self.normalize(t) == Ty::Bytes)
                                {
                                    left_dbm.add_le(Atom::Zero, target.clone(), 0);
                                    left_dbm.add_le(target.clone(), Atom::Zero, 255);
                                }
                                if let Some(base_place) = self.resolve_place_in(dctx.file, *base)
                                    && !self.container_key_contains_f64_in(dctx, *base)
                                {
                                    let idx_atom = self
                                        .key_expr_to_atom(dctx, &mut left_dbm, *index)
                                        .unwrap_or_else(|| {
                                            self.expr_to_atom(dctx, &mut left_dbm, *index)
                                        });
                                    left_dbm.instantiate_foralls_at(&base_place, &idx_atom, target);
                                }
                            }
                        }
                    }
                    if left_proved_some {
                        *dbm = left_dbm;
                    } else {
                        let mut right_dbm = dbm.clone();
                        if let Some(lp) = self.resolve_place_in(dctx.file, *left) {
                            right_dbm.add_is_tag(Atom::Val(lp), "None".to_owned());
                        }
                        self.constrain_expr(dctx, &mut right_dbm, target, *right);
                        *dbm = Dbm::join(&left_dbm, &right_dbm);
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
                let mut else_dbm = dbm.clone();
                let mut pat_defs = std::collections::HashSet::new();
                if let Some(cond) = condition.as_single_expr() {
                    self.relate_proofs_in_dbm(dctx, &mut then_dbm, cond, true);
                    if self.is_pure_condition_expr_in(dctx.file, cond) {
                        self.relate_proofs_in_dbm(dctx, &mut else_dbm, cond, false);
                    }
                } else {
                    for item in &condition.items {
                        match item {
                            lang_syntax::syntax::ConditionItem::Expr(cond) => {
                                self.relate_proofs_in_dbm(dctx, &mut then_dbm, *cond, true);
                            }
                            lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                                self.collect_pattern_def_ids(dctx.file, *pattern, &mut pat_defs);
                                self.seed_pattern_proofs_in_dbm(
                                    dctx,
                                    &mut then_dbm,
                                    *pattern,
                                    *value,
                                );
                            }
                        }
                    }
                    if let [lang_syntax::syntax::ConditionItem::Let { pattern, value, .. }] =
                        condition.items.as_slice()
                    {
                        self.negate_pattern_proofs_in_dbm(dctx, &mut else_dbm, *pattern, *value);
                    }
                }
                self.constrain_expr(dctx, &mut then_dbm, target, *yes);
                if !pat_defs.is_empty() {
                    then_dbm.project_out(|a| match a {
                        Atom::Val(p) | Atom::Len(p) => pat_defs.contains(&p.root),
                        _ => false,
                    });
                }
                self.constrain_expr(dctx, &mut else_dbm, target, *no);
                *dbm = Dbm::join(&then_dbm, &else_dbm);
            }
            Expr::GuardMatch {
                is_meta: false,
                arms,
            } => {
                let mut rem = dbm.clone();
                let mut joined: Option<Dbm> = None;
                for arm in arms {
                    if rem.unsat {
                        break;
                    }
                    let mut arm_dbm = rem.clone();
                    let mut pat_defs = std::collections::HashSet::new();
                    let body = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b) => {
                            rem.unsat = true;
                            *b
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            if let Some(cond) = condition.as_single_expr() {
                                self.relate_proofs_in_dbm(dctx, &mut arm_dbm, cond, true);
                                if self.is_pure_condition_expr_in(dctx.file, cond) {
                                    self.relate_proofs_in_dbm(dctx, &mut rem, cond, false);
                                }
                            } else {
                                for item in &condition.items {
                                    match item {
                                        lang_syntax::syntax::ConditionItem::Expr(cond) => {
                                            self.relate_proofs_in_dbm(
                                                dctx,
                                                &mut arm_dbm,
                                                *cond,
                                                true,
                                            );
                                        }
                                        lang_syntax::syntax::ConditionItem::Let {
                                            pattern,
                                            value,
                                            ..
                                        } => {
                                            self.collect_pattern_def_ids(
                                                dctx.file,
                                                *pattern,
                                                &mut pat_defs,
                                            );
                                            self.seed_pattern_proofs_in_dbm(
                                                dctx,
                                                &mut arm_dbm,
                                                *pattern,
                                                *value,
                                            );
                                        }
                                    }
                                }
                                if let [
                                    lang_syntax::syntax::ConditionItem::Let {
                                        pattern, value, ..
                                    },
                                ] = condition.items.as_slice()
                                {
                                    self.negate_pattern_proofs_in_dbm(
                                        dctx, &mut rem, *pattern, *value,
                                    );
                                }
                            }
                            *body
                        }
                    };
                    self.constrain_expr(dctx, &mut arm_dbm, target, body);
                    if !pat_defs.is_empty() {
                        arm_dbm.project_out(|a| match a {
                            Atom::Val(p) | Atom::Len(p) => pat_defs.contains(&p.root),
                            _ => false,
                        });
                    }
                    joined = Some(match joined {
                        None => arm_dbm,
                        Some(acc) => Dbm::join(&acc, &arm_dbm),
                    });
                }
                if let Some(j) = joined {
                    *dbm = j;
                }
            }
            Expr::Match {
                is_meta: false,
                value,
                arms,
                ..
            } => {
                let mut rem = dbm.clone();
                let mut joined: Option<Dbm> = None;
                for arm in arms {
                    if rem.unsat {
                        break;
                    }
                    arm.for_each_case(&mut |pattern, guard, body| {
                        if rem.unsat {
                            return;
                        }
                        let mut arm_dbm = rem.clone();
                        let mut pat_defs = std::collections::HashSet::new();
                        self.collect_pattern_def_ids(dctx.file, pattern, &mut pat_defs);
                        self.seed_pattern_proofs_in_dbm(dctx, &mut arm_dbm, pattern, *value);
                        if let Some(g) = guard {
                            if let Some(cond) = g.as_single_expr() {
                                self.relate_proofs_in_dbm(dctx, &mut arm_dbm, cond, true);
                            } else {
                                for item in &g.items {
                                    match item {
                                        lang_syntax::syntax::ConditionItem::Expr(cond) => {
                                            self.relate_proofs_in_dbm(
                                                dctx,
                                                &mut arm_dbm,
                                                *cond,
                                                true,
                                            );
                                        }
                                        lang_syntax::syntax::ConditionItem::Let {
                                            pattern: gp,
                                            value: gv,
                                            ..
                                        } => {
                                            self.collect_pattern_def_ids(
                                                dctx.file,
                                                *gp,
                                                &mut pat_defs,
                                            );
                                            self.seed_pattern_proofs_in_dbm(
                                                dctx,
                                                &mut arm_dbm,
                                                *gp,
                                                *gv,
                                            );
                                        }
                                    }
                                }
                            }
                        } else {
                            self.negate_pattern_proofs_in_dbm(dctx, &mut rem, pattern, *value);
                        }
                        self.constrain_expr(dctx, &mut arm_dbm, target, body);
                        if !pat_defs.is_empty() {
                            arm_dbm.project_out(|a| match a {
                                Atom::Val(p) | Atom::Len(p) => pat_defs.contains(&p.root),
                                _ => false,
                            });
                        }
                        joined = Some(match joined.take() {
                            None => arm_dbm,
                            Some(acc) => Dbm::join(&acc, &arm_dbm),
                        });
                    });
                }
                if let Some(j) = joined {
                    *dbm = j;
                }
            }
            Expr::For { .. } | Expr::Loop { .. } => {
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
            Expr::Block { statements, .. } => {
                if let Some(tail) = Self::block_tail_expr_if_direct(ast, statements) {
                    self.constrain_expr(dctx, dbm, target, tail);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn is_pure_condition_expr_in(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> bool {
        let mut muts = crate::narrowing::invalidate::LoopMutations::default();
        self.collect_loop_mutations_detailed_in(file, expr, &mut muts);
        muts.mutated_places.is_empty()
            && muts.indexed_places.is_empty()
            && muts.resized_places.is_empty()
            && muts.open_mut == crate::narrowing::invalidate::OpenMutation::None
    }

    pub(crate) fn seed_pattern_proofs_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        pattern: lang_syntax::syntax::PatternId,
        value_expr: ExprId,
    ) {
        use lang_syntax::syntax::Pattern;
        let ast = self.ast(dctx.file);
        match &ast.pattern(pattern).value {
            Pattern::Wildcard => {}
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    let target = crate::solver::Place::local(id);
                    if self.is_int_expr_in(dctx.file, value_expr) {
                        self.constrain_expr(dctx, dbm, &Atom::Val(target.clone()), value_expr);
                    }
                    if let Some(vp) = self.resolve_place_in(dctx.file, value_expr) {
                        dbm.add_eq(Atom::Len(target), Atom::Len(vp), 0);
                    }
                }
            }
            Pattern::Literal(lit) => {
                if let Ok(val) = crate::literal(lit) {
                    self.assume_expr_literal_in_dbm(dctx, dbm, value_expr, &val, true);
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                self.relate_range_in_dbm(
                    dctx,
                    dbm,
                    value_expr,
                    crate::narrowing::relate::RangeBounds {
                        start: *start,
                        end: *end,
                        inclusive: *inclusive,
                    },
                    true,
                );
            }
            Pattern::Or(items) => {
                let mut joined: Option<Dbm> = None;
                for &item in items {
                    let mut branch = dbm.clone();
                    self.seed_pattern_proofs_in_dbm(dctx, &mut branch, item, value_expr);
                    joined = Some(match joined {
                        None => branch,
                        Some(acc) => Dbm::join(&acc, &branch),
                    });
                }
                if let Some(j) = joined {
                    *dbm = j;
                }
            }
            Pattern::Constructor(path, items_opt) => {
                if let Some(seg) = path.segments.last()
                    && let Some(p) = self.resolve_place_in(dctx.file, value_expr)
                {
                    dbm.add_is_tag(Atom::Val(p), seg.name.value.clone());
                }
                if let Some(items) = items_opt
                    && let [inner_pat] = items.as_slice()
                    && let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                    && let Some(seg) = path.segments.last()
                    && matches!(seg.name.value.as_str(), "Some" | "Ok")
                {
                    let target = Atom::Val(crate::solver::Place::local(id));
                    if let Some(proofs) = dctx.call_proofs.get(&value_expr) {
                        for cp in proofs {
                            if !cp.is_payload {
                                continue;
                            }
                            if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                                ReturnAtom::SubjectVal(p) if p.is_empty() => Some(target.clone()),
                                ReturnAtom::SubjectLen(p) if p.is_empty() => {
                                    Some(Atom::Len(crate::solver::Place::local(id)))
                                }
                                ReturnAtom::Caller(a) => Some(a.clone()),
                                _ => None,
                            }) {
                                dbm.assume(&pred);
                            }
                        }
                    }
                    if let Some(vty) = self.types.get(&ast.expr(value_expr).span).cloned() {
                        let norm = self.normalize(&vty);
                        let payload_ty = if seg.name.value == "Some" {
                            norm.as_option(self.hir).cloned()
                        } else {
                            norm.as_result(self.hir).map(|(ok, _)| ok.clone())
                        };
                        if let Some(pt) = payload_ty {
                            self.constrain_atom_from_ty(dctx, dbm, &target, &pt);
                        }
                    }
                }
            }
            Pattern::Typed { pattern: inner, .. } => {
                self.seed_pattern_proofs_in_dbm(dctx, dbm, *inner, value_expr);
            }
            _ => {}
        }
    }

    pub(crate) fn assume_expr_literal_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        value_expr: ExprId,
        lit_val: &crate::Value,
        positive: bool,
    ) {
        use lang_solver::LinExpr;
        use num_traits::ToPrimitive;
        match lit_val {
            crate::Value::Int(n) => {
                if let Some(c) = n.to_i128() {
                    let x_lin = self.lower_expr_to_lin(dctx, dbm, value_expr).or_else(|| {
                        self.resolve_place_in(dctx.file, value_expr)
                            .map(|p| LinExpr::Pos {
                                atom: Atom::Val(p),
                                offset: 0,
                            })
                    });
                    if let Some(x_lin) = x_lin {
                        let op = if positive { "==" } else { "!=" };
                        if let Some(pred) = LinExpr::compare(op, x_lin, LinExpr::Const(c)) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            crate::Value::Bool(b) => {
                let want = if positive { *b } else { !*b };
                self.relate_proofs_in_dbm(dctx, dbm, value_expr, want);
            }
            _ => {}
        }
    }

    pub(crate) fn negate_pattern_proofs_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        pattern: lang_syntax::syntax::PatternId,
        value_expr: ExprId,
    ) {
        use lang_syntax::syntax::Pattern;
        let ast = self.ast(dctx.file);
        match &ast.pattern(pattern).value {
            Pattern::Wildcard | Pattern::Binding(..) => {
                dbm.unsat = true;
            }
            Pattern::Literal(lit) => {
                if let Ok(val) = crate::literal(lit) {
                    self.assume_expr_literal_in_dbm(dctx, dbm, value_expr, &val, false);
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                self.relate_range_in_dbm(
                    dctx,
                    dbm,
                    value_expr,
                    crate::narrowing::relate::RangeBounds {
                        start: *start,
                        end: *end,
                        inclusive: *inclusive,
                    },
                    false,
                );
            }
            Pattern::Or(items) => {
                for &item in items {
                    self.negate_pattern_proofs_in_dbm(dctx, dbm, item, value_expr);
                }
            }
            Pattern::Constructor(path, items_opt) => {
                let irrefutable_payload = items_opt.as_ref().is_none_or(|items| {
                    items.iter().all(|&p| {
                        matches!(
                            ast.pattern(p).value,
                            Pattern::Wildcard | Pattern::Binding(..)
                        )
                    })
                });
                if irrefutable_payload
                    && let Some(seg) = path.segments.last()
                    && let Some(p) = self.resolve_place_in(dctx.file, value_expr)
                {
                    dbm.add_not_tag(Atom::Val(p), seg.name.value.clone());
                }
            }
            _ => {}
        }
    }
}
