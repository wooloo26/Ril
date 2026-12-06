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
        // 2. Direct Place.
        if let Some(place) = self.resolve_place_in(dctx.file, expr) {
            dbm.add_eq(target.clone(), Atom::Val(place), 0);
            if let Expr::Index {
                base, safe: false, ..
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
                                }
                                // Case 2: `f2` is `y`, `f1` is `stride`.
                                if dbm.is_nonneg(&f2) && dbm.entails_le(off, &f1, -1) {
                                    for cap in dbm.find_mul_le_for_stride(&f2, &f1) {
                                        dbm.add_le(target.clone(), cap, -1);
                                    }
                                }
                            }
                        };
                        try_stride(dbm, &a, &b);
                        try_stride(dbm, &b, &a);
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
                    } else if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                    }
                    dbm.add_prod_eq(target.clone(), a.clone(), b.clone());
                    if dbm.is_nonneg(&a) && dbm.is_pos(&b) {
                        for cap in dbm.find_mul_le_for_stride(&a, &b) {
                            dbm.add_le(target.clone(), cap, -1);
                        }
                    }
                    if dbm.is_nonneg(&b) && dbm.is_pos(&a) {
                        for cap in dbm.find_mul_le_for_stride(&b, &a) {
                            dbm.add_le(target.clone(), cap, -1);
                        }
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
                }
                "%" => {
                    // Non-negative Modulo Lemma: `a >= 0 && b > 0 => 0 <= a % b < b && a % b <= a`.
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
                        dbm.add_le(target.clone(), b, -1);
                        dbm.add_le(target.clone(), a, 0);
                    }
                }
                "&" => {
                    // Two's-complement BigInt bitwise AND: if either operand is >= 0,
                    // its infinite sign-bit prefix is 0, so `0 <= (a & b) <= nonneg_operand`.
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
                        dbm.add_le(target.clone(), a, 0);
                    }
                }
                "|" | "^" => {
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
                }
                ">>" => {
                    // Arithmetic right shift on non-negative `a` with `b >= 0`: `0 <= (a >> b) <= a`.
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
                }
                _ => {}
            },
            Expr::Index {
                base, safe: false, ..
            } => {
                if self
                    .types
                    .get(&ast.expr(*base).span)
                    .is_some_and(|t| self.normalize(t) == Ty::Bytes)
                {
                    dbm.add_le(Atom::Zero, target.clone(), 0);
                    dbm.add_le(target.clone(), Atom::Zero, 255);
                }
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

    pub(super) fn constrain_atom_from_ty(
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
                        _ => {}
                    }
                }
            }
            _ => {}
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
