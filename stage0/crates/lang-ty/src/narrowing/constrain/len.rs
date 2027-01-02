use lang_hir::Intrinsic;
use lang_syntax::syntax::{Expr, ExprId};

use crate::{
    Ty,
    check::Checker,
    env::DbmCtx,
    narrowing::relate::RangeBounds,
    proofs::{LinExpr, ReturnAtom},
    solver::{Atom, Dbm},
};

impl Checker<'_> {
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
        if let Some(join) = self.effects.joins.get(&self.ast(dctx.file).expr(expr).span)
            && join.shape == crate::JoinShape::Array
        {
            self.constrain_len_expr(dctx, dbm, target, join.input);
            return;
        }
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
            Expr::Raw { base, safe: false } => {
                self.constrain_len_expr(dctx, dbm, target, *base);
            }
            Expr::Call { .. } | Expr::Pipeline { .. } => {
                if let Some((callee, args, propagate)) = self.desugar_call_like(dctx.file, expr) {
                    if !propagate {
                        if let Expr::Path(path) = &ast.expr(callee).value
                            && let Some(id) = self.resolve(path.span)
                            && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                            && let [arg] = args.as_slice()
                            && let Some(place) = self.resolve_place_in(dctx.file, *arg)
                        {
                            dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                            return;
                        }
                        if let Expr::Path(path) = &ast.expr(callee).value
                            && let Some(id) = self.resolve(path.span)
                            && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                            && let [arg] = args.as_slice()
                        {
                            self.constrain_len_expr(dctx, dbm, target, *arg);
                            return;
                        }
                    }
                    if let Some(proofs) = dctx.call_proofs.get(&expr) {
                        for cp in proofs {
                            if cp.is_payload != propagate {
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
                if let Some(tail) = Self::block_tail_expr_if_direct(ast, statements) {
                    self.constrain_len_expr(dctx, dbm, target, tail);
                }
            }
            Expr::Per { .. } | Expr::Loop { .. } => {
                if let Some(proofs) = dctx.call_proofs.get(&expr) {
                    for cp in proofs {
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
            Expr::ArrayComp { source, .. } => {
                if let Expr::Range {
                    start: Some(lo_expr),
                    end: Some(hi_expr),
                    inclusive,
                } = ast.expr(*source).value
                {
                    let lo_a = self.expr_to_atom(dctx, dbm, lo_expr);
                    let hi_a = self.expr_to_atom(dctx, dbm, hi_expr);
                    let bonus = i128::from(inclusive);
                    if let (Some(lo_c), Some(hi_c)) = (dbm.exact(&lo_a), dbm.exact(&hi_a)) {
                        let exact_len = (hi_c - lo_c + bonus).max(0);
                        dbm.add_eq(target.clone(), Atom::Zero, exact_len);
                    } else if dbm.entails_le(&hi_a, &lo_a, -bonus) {
                        dbm.add_eq(target.clone(), Atom::Zero, 0);
                    } else if dbm.entails_le(&lo_a, &hi_a, bonus) {
                        if lo_a == Atom::Zero {
                            dbm.add_eq(target.clone(), hi_a, bonus);
                        } else {
                            dbm.add_lin_le(
                                &[(target.clone(), 1), (hi_a.clone(), -1), (lo_a.clone(), 1)],
                                bonus,
                            );
                            dbm.add_lin_le(&[(target.clone(), -1), (hi_a, 1), (lo_a, -1)], -bonus);
                        }
                    } else {
                        // Unknown-sign range (e.g. unconstrained `n: int` in `0..n`):
                        // assert only `target >= 0` (already added) and `target >= hi - lo + bonus`
                        // so negative ranges never poison `dbm.unsat`.
                        if lo_a == Atom::Zero {
                            dbm.add_le(hi_a, target.clone(), -bonus);
                        } else {
                            dbm.add_lin_le(&[(target.clone(), -1), (hi_a, 1), (lo_a, -1)], -bonus);
                        }
                    }
                } else {
                    self.constrain_len_expr(dctx, dbm, target, *source);
                }
            }
            Expr::MapComp { source, .. } => {
                // Duplicate keys collapse entries, so `0 <= len(out) <= len(source)`
                // (plus `len(source) == 0 => len(out) == 0` and `len(source) >= 1 => len(out) >= 1`).
                let src_len = dbm.fresh_temp();
                dbm.add_le(Atom::Zero, src_len.clone(), 0);
                if let Expr::Range {
                    start: Some(lo_expr),
                    end: Some(hi_expr),
                    inclusive,
                } = ast.expr(*source).value
                {
                    let lo_a = self.expr_to_atom(dctx, dbm, lo_expr);
                    let hi_a = self.expr_to_atom(dctx, dbm, hi_expr);
                    let bonus = i128::from(inclusive);
                    if let (Some(lo_c), Some(hi_c)) = (dbm.exact(&lo_a), dbm.exact(&hi_a)) {
                        let exact_len = (hi_c - lo_c + bonus).max(0);
                        dbm.add_eq(src_len.clone(), Atom::Zero, exact_len);
                    } else if dbm.entails_le(&hi_a, &lo_a, -bonus) {
                        dbm.add_eq(src_len.clone(), Atom::Zero, 0);
                    } else if dbm.entails_le(&lo_a, &hi_a, bonus) {
                        if lo_a == Atom::Zero {
                            dbm.add_eq(src_len.clone(), hi_a, bonus);
                        } else {
                            dbm.add_lin_le(
                                &[(src_len.clone(), 1), (hi_a.clone(), -1), (lo_a.clone(), 1)],
                                bonus,
                            );
                            dbm.add_lin_le(&[(src_len.clone(), -1), (hi_a, 1), (lo_a, -1)], -bonus);
                        }
                    } else if lo_a == Atom::Zero {
                        dbm.add_le(hi_a, src_len.clone(), -bonus);
                    } else {
                        dbm.add_lin_le(&[(src_len.clone(), -1), (hi_a, 1), (lo_a, -1)], -bonus);
                    }
                } else {
                    self.constrain_len_expr(dctx, dbm, &src_len, *source);
                }
                dbm.add_le(target.clone(), src_len.clone(), 0);
                if dbm.entails_le(&src_len, &Atom::Zero, 0) {
                    dbm.add_eq(target.clone(), Atom::Zero, 0);
                } else if dbm.entails_le(&Atom::Zero, &src_len, -1) {
                    dbm.add_le(Atom::Zero, target.clone(), -1);
                }
            }
            _ => {}
        }
    }

    pub(in crate::narrowing) fn constrain_slice_len(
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
        // Cancel shared terms before temporary endpoint atoms expire. In
        // particular, len(xs[start..start + n]) must stay related to n
        // when the slice is assigned to a local or returned through a call.
        if let (Some(start), Some(end)) = (start, end)
            && let Some(lo) = self.lower_expr_to_lin(dctx, dbm, start)
            && let Some(hi) = self.lower_expr_to_lin(dctx, dbm, end)
            && let Some(delta) = hi
                .sub(lo)
                .and_then(|length| length.add(LinExpr::Const(bonus)))
        {
            match delta {
                LinExpr::Pos { atom, offset } => dbm.add_eq(target.clone(), atom, offset),
                LinExpr::Const(size) if size >= 0 => dbm.add_eq(target.clone(), Atom::Zero, size),
                _ => {}
            }
        }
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
