use std::collections::HashSet;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::FileId;
use lang_syntax::syntax::{Expr, ExprId, StmtKind};
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, Dbm, FloatConstraint, KeyConst, Place},
    env::{DbmCtx, GenericEnv},
    proofs::{LinExpr, ReturnAtom, ReturnPredExt},
};

#[derive(Clone, Copy)]
pub(crate) struct RangeBounds {
    pub(crate) start: Option<ExprId>,
    pub(crate) end: Option<ExprId>,
    pub(crate) inclusive: bool,
}

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // DBM-Powered Symbolic Proof Engine
    // -------------------------------------------------------------------------

    pub(crate) fn static_constant_value(&self, id: DefinitionId) -> Option<&Value> {
        let def = self.hir.definition(id);
        let stmt = def.stmt?;
        let ast = self.ast(def.name.span.file);
        match &ast.stmt(stmt).value.kind {
            StmtKind::Binding(binding) if let Some(expr) = binding.value => {
                let span = ast.expr(expr).span;
                return self.staging.static_values.get(&span);
            }
            StmtKind::Resource(decl) => {
                return self.staging.static_values.get(&decl.path_span);
            }
            _ => {}
        }
        None
    }

    pub(crate) fn const_int(&self, env: &Env, expr: ExprId) -> Option<i128> {
        self.const_int_in_dbm(env.dbm_ctx(), &env.flow.refinements.dbm, expr)
    }

    pub(crate) fn const_int_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &Dbm,
        expr: ExprId,
    ) -> Option<i128> {
        let ast = self.ast(dctx.file);
        if let Some(n) = self.literal_integer_in(dctx.file, expr) {
            return n.to_i128();
        }
        let span = ast.expr(expr).span;
        if let Some(Value::Int(n)) = self.staging.static_values.get(&span) {
            return n.to_i128();
        }
        if let Some(place) = self.resolve_place_in(dctx.file, expr) {
            if let Some(c) = dbm.exact(&Atom::Val(place.clone())) {
                return Some(c);
            }
            if place.path.is_empty()
                && let Some(Value::Int(n)) = self.static_constant_value(place.root)
            {
                return n.to_i128();
            }
        }
        None
    }

    pub(crate) fn is_int_expr_in(&self, file: FileId, expr: ExprId) -> bool {
        let ast = self.ast(file);
        let span = ast.expr(expr).span;
        if let Some(ty) = self.types.get(&span) {
            let base = self.normalize(ty).erased_base();
            if !matches!(base, Ty::Unknown | Ty::Infer(_)) {
                return matches!(base, Ty::Int);
            }
        }
        // During pre-typecheck loop abstract interpretation, structurally verify integer type
        // (never treat `f64`, `str`, or unresolved expressions as `int`).
        match &ast.expr(expr).value {
            Expr::Literal(lit) => matches!(crate::literal(lit), Ok(Value::Int(_))),
            Expr::Path(path) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(file, expr) {
                    if intr == Intrinsic::ProofLen {
                        return true;
                    }
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                    {
                        return self.is_int_expr_in(file, *arg);
                    }
                }
                self.resolve(path.span)
                    .and_then(|id| self.bindings.get(&id))
                    .is_some_and(|ty| matches!(self.normalize(ty).erased_base(), Ty::Int))
            }
            Expr::Call { callee, .. } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    ) {
                        return true;
                    }
                    return self.callables.get(&id).is_some_and(|sig| {
                        matches!(self.normalize(&sig.result).erased_base(), Ty::Int)
                    });
                }
                false
            }
            Expr::Unary { op, value } if op.value == "-" => self.is_int_expr_in(file, *value),
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "+" | "-" | "*" | "/" | "%") =>
            {
                self.is_int_expr_in(file, *left) && self.is_int_expr_in(file, *right)
            }
            _ => false,
        }
    }

    pub(crate) fn is_int_expr(&self, env: &Env, expr: ExprId) -> bool {
        self.is_int_expr_in(env.ctx.file, expr)
    }

    pub(crate) fn key_expr_to_atom(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<Atom> {
        let ast = self.ast(dctx.file);
        if let Some(p) = self.resolve_place_in(dctx.file, expr) {
            return Some(Atom::Val(p));
        }
        let span = ast.expr(expr).span;
        if let Some(val) = self.staging.static_values.get(&span) {
            match val {
                Value::Int(n) => return n.to_i128().map(|c| Atom::KeyConst(KeyConst::Int(c))),
                Value::F64(bits) => return Some(Atom::KeyConst(KeyConst::F64(*bits))),
                Value::Str(s) => return Some(Atom::KeyConst(KeyConst::Str(s.clone()))),
                Value::Bool(b) => return Some(Atom::KeyConst(KeyConst::Bool(*b))),
                Value::Bytes(b) => return Some(Atom::KeyConst(KeyConst::Bytes(b.clone()))),
                Value::Unit => return Some(Atom::KeyConst(KeyConst::Unit)),
                _ => {}
            }
        }
        match &ast.expr(expr).value {
            Expr::Unit => return Some(Atom::KeyConst(KeyConst::Unit)),
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::Int(n) => return n.to_i128().map(|c| Atom::KeyConst(KeyConst::Int(c))),
                Value::F64(bits) => return Some(Atom::KeyConst(KeyConst::F64(bits))),
                Value::Str(s) => return Some(Atom::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => return Some(Atom::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => return Some(Atom::KeyConst(KeyConst::Bytes(b))),
                _ => return None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                match self.key_expr_to_atom(dctx, dbm, *value) {
                    Some(Atom::KeyConst(KeyConst::Int(c))) => {
                        return c.checked_neg().map(|nc| Atom::KeyConst(KeyConst::Int(nc)));
                    }
                    Some(Atom::KeyConst(KeyConst::F64(bits))) => {
                        return Some(Atom::KeyConst(KeyConst::F64(
                            (-f64::from_bits(bits)).to_bits(),
                        )));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        if self.is_int_expr_in(dctx.file, expr) {
            if let Some(c) = self.const_int_in_dbm(dctx, dbm, expr) {
                return Some(Atom::KeyConst(KeyConst::Int(c)));
            }
            return Some(self.expr_to_atom(dctx, dbm, expr));
        }
        None
    }

    pub(crate) fn ty_contains_f64_in(&self, generics: &GenericEnv, ty: &Ty) -> bool {
        let mut seen = HashSet::new();
        self.ty_contains_f64_rec(generics, ty, &mut seen)
    }

    pub(super) fn ty_contains_f64_rec(
        &self,
        generics: &GenericEnv,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::F64 => true,
            Ty::Param(id) => generics.domains.get(&id).is_none_or(|dom| {
                dom.iter()
                    .any(|t| self.ty_contains_f64_rec(generics, t, seen))
            }),
            Ty::Tuple(items) => items
                .iter()
                .any(|m| self.ty_contains_f64_rec(generics, &m.ty, seen)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|m| self.ty_contains_f64_rec(generics, &m.ty, seen)),
            Ty::Array(item) => self.ty_contains_f64_rec(generics, &item.ty, seen),
            Ty::Map(k, v) => {
                self.ty_contains_f64_rec(generics, &k, seen)
                    || self.ty_contains_f64_rec(generics, &v.ty, seen)
            }
            Ty::Draft(inner) => self.ty_contains_f64_rec(generics, &inner, seen),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = adt.arguments.iter().any(|arg| match arg {
                    crate::GenericValue::Type(t) => self.ty_contains_f64_rec(generics, t, seen),
                    _ => false,
                }) || self
                    .adts
                    .nominal_layouts
                    .get(&adt.definition)
                    .is_some_and(|rep| self.ty_contains_f64_rec(generics, rep, seen));
                seen.remove(&adt.definition);
                res
            }
            _ => false,
        }
    }

    pub(super) fn container_key_contains_f64_in(
        &self,
        dctx: DbmCtx<'_>,
        container_expr: ExprId,
    ) -> bool {
        let span = self.ast(dctx.file).expr(container_expr).span;
        let ty = self.types.get(&span).cloned().or_else(|| {
            self.resolve_local_in(dctx.file, container_expr)
                .and_then(|id| self.bindings.get(&id).cloned())
        });
        let Some(ty) = ty else {
            return true;
        };
        let mut norm = self.normalize(&ty);
        if let Ty::Draft(inner) = norm {
            norm = self.normalize(&inner);
        }
        if let Some(elem) = norm.as_set(self.hir) {
            return self.ty_contains_f64_in(dctx.generics, elem);
        }
        match norm {
            Ty::Map(k, _) => self.ty_contains_f64_in(dctx.generics, &k),
            _ => true,
        }
    }

    pub(super) fn container_key_contains_f64(&self, env: &Env, container_expr: ExprId) -> bool {
        self.container_key_contains_f64_in(env.dbm_ctx(), container_expr)
    }

    pub(super) fn is_map_indexed_write_in(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<(ExprId, ExprId)> {
        let ast = self.ast(file);
        let Expr::Index {
            base,
            index,
            safe: false,
        } = &ast.expr(expr).value
        else {
            return None;
        };
        let base_span = ast.expr(*base).span;
        let base_ty = self.types.get(&base_span).cloned().or_else(|| {
            self.resolve_local_in(file, *base)
                .and_then(|id| self.bindings.get(&id).cloned())
        })?;
        let mut norm = self.normalize(&base_ty);
        if let Ty::Draft(inner) = norm {
            norm = self.normalize(&inner);
        }
        matches!(norm, Ty::Map(..)).then_some((*base, *index))
    }

    pub(super) fn is_map_safe_index_in(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<(ExprId, ExprId)> {
        let ast = self.ast(file);
        let Expr::Index {
            base,
            index,
            safe: true,
        } = &ast.expr(expr).value
        else {
            return None;
        };
        let base_span = ast.expr(*base).span;
        let base_ty = self.types.get(&base_span).cloned().or_else(|| {
            self.resolve_local_in(file, *base)
                .and_then(|id| self.bindings.get(&id).cloned())
        })?;
        let mut norm = self.normalize(&base_ty);
        if let Ty::Draft(inner) = norm {
            norm = self.normalize(&inner);
        }
        matches!(norm, Ty::Map(..)).then_some((*base, *index))
    }

    pub(super) fn is_map_safe_index(&self, env: &Env, expr: ExprId) -> Option<(ExprId, ExprId)> {
        self.is_map_safe_index_in(env.ctx.file, expr)
    }

    pub(crate) fn is_set_stdlib_callee(&self, id: DefinitionId, name: &str) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Set")
            && def.name.value == name
    }

    pub(crate) fn is_array_stdlib_callee(&self, id: DefinitionId, name: &str) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && def.name.value == name
    }

    pub(crate) fn is_map_stdlib_callee(&self, id: DefinitionId, name: &str) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Map")
            && def.name.value == name
    }

    pub(crate) fn is_map_clear_callee(&self, id: DefinitionId) -> bool {
        self.is_map_stdlib_callee(id, "clear")
    }

    pub(super) fn lower_expr_to_lin(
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
                .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::F64))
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
                            dbm.assume(&crate::dbm::ProofPred::or(vec![lo_neg, hi_neg]));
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
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(dctx.file, test)
                    && intr == Intrinsic::KeyIn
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
                let mut has_open = false;
                self.collect_loop_mutations_in(
                    dctx.file,
                    *right,
                    &mut mutated_vars,
                    &mut resized_colls,
                    &mut has_open,
                );
                for var in mutated_vars {
                    dbm.forget_matching(|a| matches!(a, Atom::Val(p) if p.root == var));
                }
                for coll in resized_colls {
                    dbm.forget_matching(
                        |a| matches!(a, Atom::Len(p) | Atom::Val(p) if p.root == coll),
                    );
                }
                if has_open {
                    dbm.forget_matching(|a| match a {
                        Atom::Val(p) | Atom::Len(p) => {
                            self.locals.live.contains(&p.root)
                                && !(p.path.is_empty()
                                    && self.locals.confined_locals.contains(&p.root))
                        }
                        _ => false,
                    });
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
                    dbm.assume(&crate::dbm::ProofPred::or(vec![lp, rp]));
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
                    && self.hir.intrinsic(id) == Some(Intrinsic::KeyIn)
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
                    if let Some(cmp_expr) = compared
                        && let Some((base, index)) = self.is_map_safe_index_in(dctx.file, cmp_expr)
                        && let Some(c_place) = self.resolve_place_in(dctx.file, base)
                        && let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index)
                    {
                        let non_none =
                            matches!((op.value.as_str(), truth), ("==", false) | ("!=", true));
                        if non_none {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        } else {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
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
                if let (Some(l), Some(r)) = (
                    self.lower_expr_to_lin(dctx, dbm, *left),
                    self.lower_expr_to_lin(dctx, dbm, *right),
                ) && let Some(pred) = LinExpr::compare(effective, l, r)
                {
                    dbm.assume(&pred);
                }
                // Targeted 2D stride / rectangle product bound `a * b <= rhs` / `rhs >= a * b`.
                if matches!(effective, "<=" | ">=") {
                    let (mul_side, rhs_side) = if effective == "<=" {
                        (*left, *right)
                    } else {
                        (*right, *left)
                    };
                    if let Expr::Binary {
                        op: mop,
                        left: ma,
                        right: mb,
                    } = &ast.expr(mul_side).value
                        && mop.value == "*"
                    {
                        let a_at = self.expr_to_atom(dctx, dbm, *ma);
                        let b_at = self.expr_to_atom(dctx, dbm, *mb);
                        let rhs_at = self.expr_to_atom(dctx, dbm, rhs_side);
                        dbm.add_mul_le(a_at, b_at, rhs_at);
                    }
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
                .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::F64))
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
        // Only narrow when `truth == true` (false branch of IEEE-754 `<`/`<=`/`>`/`>=` could be NaN!).
        if !truth {
            if op == "==" {
                // `!(x == 0.0)` when `x` is already known `NonNaN` proves `NonZero`.
                if let Some(lp) = self.resolve_place_in(dctx.file, left)
                    && let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                        self.key_expr_to_atom(dctx, dbm, right)
                    && f64::from_bits(bits) == 0.0
                    && dbm.entails_float_bound(
                        &Atom::Val(lp.clone()),
                        FloatConstraint::NonNaN,
                        None,
                        false,
                    )
                {
                    dbm.add_float_bound(Atom::Val(lp), FloatConstraint::NonZero, None, false);
                }
            }
            return;
        }
        let apply_place_const = |dbm: &mut Dbm, place: Place, cmp: &str, bits: u64| {
            let v = f64::from_bits(bits);
            let at = Atom::Val(place);
            let rhs = Atom::KeyConst(KeyConst::F64(bits));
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
            && let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                self.key_expr_to_atom(dctx, dbm, right)
        {
            apply_place_const(dbm, lp, op, bits);
        } else if let Some(rp) = self.resolve_place_in(dctx.file, right)
            && let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                self.key_expr_to_atom(dctx, dbm, left)
        {
            let flipped = match op {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                other => other,
            };
            apply_place_const(dbm, rp, flipped, bits);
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
    ) -> Option<crate::dbm::ProofPred<Atom>> {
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
                Some(crate::dbm::ProofPred::or(vec![l, r]))
            }
            Expr::Binary { op, left, right }
                if (op.value == "&&" && truth) || (op.value == "||" && !truth) =>
            {
                let l = self.expr_to_disj_pred(dctx, dbm, *left, truth)?;
                let r = self.expr_to_disj_pred(dctx, dbm, *right, truth)?;
                Some(crate::dbm::ProofPred::and(vec![l, r]))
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
                    Some(crate::dbm::ProofPred::Bool {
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

    // -------------------------------------------------------------------------
    // O(1) Expression Transfer Lemmas into DBM
    // -------------------------------------------------------------------------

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
        use num_traits::ToPrimitive;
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

    pub(crate) fn is_proved_map_index(
        &self,
        env: &Env,
        base_expr: Option<ExprId>,
        key_expr: ExprId,
    ) -> bool {
        if env.flow.refinements.dbm.unsat {
            return true;
        }
        let Some(base_expr) = base_expr else {
            return false;
        };
        let Some(base_place) = self.resolve_place_in(env.ctx.file, base_expr) else {
            return false;
        };
        let mut scratch = env.flow.refinements.dbm.clone();
        let Some(key_atom) = self.key_expr_to_atom(env.dbm_ctx(), &mut scratch, key_expr) else {
            return false;
        };
        scratch.entails_contains(&Atom::Val(base_place), &key_atom)
    }

    // -------------------------------------------------------------------------
    // Proof Queries (used by `/`, `%`, `<<`, `>>`, `xs[i]`, `s[lo..hi]`)
    // -------------------------------------------------------------------------

    pub(crate) fn is_proved_nonzero(&self, env: &Env, expr: ExprId) -> bool {
        let mut scratch = env.flow.refinements.dbm.clone();
        let t = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
        scratch.is_nonzero(&t)
    }

    pub(crate) fn is_proved_nonneg(&self, env: &Env, expr: ExprId) -> bool {
        let mut scratch = env.flow.refinements.dbm.clone();
        let t = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
        scratch.is_nonneg(&t)
    }

    pub(crate) fn is_proved_small_shift(&self, env: &Env, expr: ExprId) -> bool {
        let mut scratch = env.flow.refinements.dbm.clone();
        let t = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
        scratch.is_nonneg(&t) && scratch.entails_le(&t, &Atom::Zero, 64)
    }

    pub(crate) fn is_proved_index(
        &self,
        env: &Env,
        base_expr: Option<ExprId>,
        index: ExprId,
    ) -> bool {
        let Some(base_expr) = base_expr else {
            return false;
        };
        let mut scratch = env.flow.refinements.dbm.clone();
        let idx = self.expr_to_atom(env.dbm_ctx(), &mut scratch, index);
        if !scratch.is_nonneg(&idx) {
            return false;
        }
        let len_atom = if let Some(n) = self.literal_collection_len(env, base_expr) {
            let t = scratch.fresh_temp();
            scratch.add_eq(t.clone(), Atom::Zero, n as i128);
            t
        } else if let Some(p) = self.resolve_place_in(env.ctx.file, base_expr) {
            let a = Atom::Len(p);
            scratch.ensure_atom(a.clone());
            a
        } else {
            let t = scratch.fresh_temp();
            self.constrain_len_expr(env.dbm_ctx(), &mut scratch, &t, base_expr);
            t
        };
        scratch.entails_le(&idx, &len_atom, -1)
    }

    pub(crate) fn is_proved_slice(
        &self,
        env: &Env,
        base_expr: Option<ExprId>,
        range_expr: ExprId,
    ) -> bool {
        let Some(base_expr) = base_expr else {
            return false;
        };
        let Expr::Range {
            start,
            end,
            inclusive,
        } = self.ast(env.ctx.file).expr(range_expr).value
        else {
            return false;
        };
        let mut scratch = env.flow.refinements.dbm.clone();
        let len_atom = if let Some(n) = self.literal_collection_len(env, base_expr) {
            let t = scratch.fresh_temp();
            scratch.add_eq(t.clone(), Atom::Zero, n as i128);
            t
        } else if let Some(p) = self.resolve_place_in(env.ctx.file, base_expr) {
            let a = Atom::Len(p);
            scratch.ensure_atom(a.clone());
            a
        } else {
            let t = scratch.fresh_temp();
            self.constrain_len_expr(env.dbm_ctx(), &mut scratch, &t, base_expr);
            t
        };
        match (start, end, inclusive) {
            (None, None, false) => true,
            (None, Some(hi), false) => {
                let h = self.expr_to_atom(env.dbm_ctx(), &mut scratch, hi);
                scratch.is_nonneg(&h) && scratch.entails_le(&h, &len_atom, 0)
            }
            (None, Some(hi), true) => {
                let h = self.expr_to_atom(env.dbm_ctx(), &mut scratch, hi);
                scratch.is_nonneg(&h) && scratch.entails_le(&h, &len_atom, -1)
            }
            (Some(lo), None, false) => {
                let l = self.expr_to_atom(env.dbm_ctx(), &mut scratch, lo);
                scratch.is_nonneg(&l) && scratch.entails_le(&l, &len_atom, 0)
            }
            (Some(lo), Some(hi), false) => {
                let l = self.expr_to_atom(env.dbm_ctx(), &mut scratch, lo);
                let h = self.expr_to_atom(env.dbm_ctx(), &mut scratch, hi);
                scratch.is_nonneg(&l)
                    && scratch.entails_le(&l, &h, 0)
                    && scratch.entails_le(&h, &len_atom, 0)
            }
            (Some(lo), Some(hi), true) => {
                let l = self.expr_to_atom(env.dbm_ctx(), &mut scratch, lo);
                let h = self.expr_to_atom(env.dbm_ctx(), &mut scratch, hi);
                scratch.is_nonneg(&l)
                    && scratch.entails_le(&l, &h, 0)
                    && scratch.entails_le(&h, &len_atom, -1)
            }
            _ => false,
        }
    }
}
