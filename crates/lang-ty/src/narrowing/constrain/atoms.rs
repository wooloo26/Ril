use lang_hir::Intrinsic;
use lang_source::span::FileId;
use lang_syntax::syntax::{Expr, ExprId, StmtKind};
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, Dbm, KeyConst},
    env::DbmCtx,
    proofs::LinExpr,
};

impl Checker<'_> {
    /// Convex Midpoint Lemma A: `lo + (hi - lo) / k` with constant `k >= 2`:
    /// `lo <= hi => lo <= target <= hi`, and `lo < hi => lo <= target <= hi - 1`.
    pub(in crate::narrowing) fn try_convex_midpoint_add(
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
    pub(in crate::narrowing) fn try_convex_midpoint_div(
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
            self.seed_expr_ty_refinements_on_atom(dctx, dbm, &a, expr);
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
        self.seed_expr_ty_refinements_on_atom(dctx, dbm, &t, expr);
        t
    }

    pub(crate) fn seed_expr_ty_refinements_on_atom(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        target: &Atom,
        expr: ExprId,
    ) {
        let span = self.ast(dctx.file).expr(expr).span;
        if let Some(&(lo, hi)) = self.proofs.expr_int_bounds.get(&span) {
            if let Some(neg_lo) = lo.checked_neg() {
                dbm.add_le(Atom::Zero, target.clone(), neg_lo);
            }
            dbm.add_le(target.clone(), Atom::Zero, hi);
        }
        if let Some(ty) = self.types.get(&span).cloned()
            && let Ty::Refined(_, refs) = self.normalize(&ty)
        {
            let subj = LinExpr::Pos {
                atom: target.clone(),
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
        use lang_dbm::{FloatFacts, FloatWidth};
        let ast = self.ast(dctx.file);
        let width = if self
            .types
            .get(&ast.expr(expr).span)
            .is_some_and(|t| self.normalize(t).erased_base() == Ty::F32)
        {
            FloatWidth::F32
        } else {
            FloatWidth::F64
        };
        if let Some(v) = self.eval_const_f64_bound(dctx.file, expr) {
            return match width {
                FloatWidth::F32 => FloatFacts::from_const_f32(v as f32),
                FloatWidth::F64 => FloatFacts::from_const(v),
            };
        }
        if let Some(place) = self.resolve_place_in(dctx.file, expr) {
            return dbm.float_facts_of(&Atom::Val(place));
        }
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_f64_facts(dctx, dbm, *value).neg()
            }
            Expr::Binary { op, left, right } => {
                let fa = self.eval_f64_facts(dctx, dbm, *left);
                let fb = self.eval_f64_facts(dctx, dbm, *right);
                match op.value.as_str() {
                    "+" => fa.add_with(width, &fb),
                    "-" => fa.sub_with(width, &fb),
                    "*" => fa.mul_with(width, &fb),
                    "/" => fa.div_with(width, &fb),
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
                            (Some("Numeric" | "Numeric::NoGc"), "to_f64") => {
                                if let [arg] = args.as_slice() {
                                    let a = self.expr_to_atom(dctx, dbm, arg.value);
                                    return FloatFacts::from_int_range_with(
                                        FloatWidth::F64,
                                        dbm.lb(&a),
                                        dbm.ub(&a),
                                    );
                                }
                            }
                            (Some("Numeric" | "Numeric::NoGc"), "to_f32") => {
                                if let [arg] = args.as_slice() {
                                    let a = self.expr_to_atom(dctx, dbm, arg.value);
                                    return FloatFacts::from_int_range_with(
                                        FloatWidth::F32,
                                        dbm.lb(&a),
                                        dbm.ub(&a),
                                    );
                                }
                            }
                            (Some("Numeric" | "Numeric::NoGc"), "f32_to_f64") => {
                                if let [arg] = args.as_slice() {
                                    return self.eval_f64_facts(dctx, dbm, arg.value);
                                }
                            }
                            (Some("Numeric" | "Numeric::NoGc"), "f64_to_f32") => {
                                if let [arg] = args.as_slice() {
                                    return self
                                        .eval_f64_facts(dctx, dbm, arg.value)
                                        .narrow_to_f32();
                                }
                            }
                            (Some("Math" | "Math::F32"), "abs") => {
                                if let [arg] = args.as_slice() {
                                    return self.eval_f64_facts(dctx, dbm, arg.value).abs();
                                }
                            }
                            (Some("Math" | "Math::F32"), "sqrt") => {
                                if let [arg] = args.as_slice() {
                                    return self
                                        .eval_f64_facts(dctx, dbm, arg.value)
                                        .sqrt_with(width);
                                }
                            }
                            (Some("Math" | "Math::F32"), "min") => {
                                if let [a, b] = args.as_slice() {
                                    let fa = self.eval_f64_facts(dctx, dbm, a.value);
                                    let fb = self.eval_f64_facts(dctx, dbm, b.value);
                                    return fa.min(&fb);
                                }
                            }
                            (Some("Math" | "Math::F32"), "max") => {
                                if let [a, b] = args.as_slice() {
                                    let fa = self.eval_f64_facts(dctx, dbm, a.value);
                                    let fb = self.eval_f64_facts(dctx, dbm, b.value);
                                    return fa.max(&fb);
                                }
                            }
                            (Some("Math" | "Math::F32"), "clamp") => {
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
}
