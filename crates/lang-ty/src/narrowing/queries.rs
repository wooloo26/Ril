use std::collections::HashSet;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::FileId;
use lang_syntax::syntax::{Expr, ExprId, StmtKind};
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    env::{DbmCtx, GenericEnv},
    solver::{Atom, Dbm, KeyConst},
};

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // DBM-Powered Symbolic Proof Engine
    // -------------------------------------------------------------------------

    pub(crate) fn static_constant_value(&self, id: DefinitionId) -> Option<&Value> {
        let def = self.hir.definition(id);
        let stmt = def.stmt?;
        let ast = self.ast(def.name.span.file);
        if let StmtKind::Binding(binding) = &ast.stmt(stmt).value.kind
            && let Some(expr) = binding.value
        {
            let span = ast.expr(expr).span;
            return self.staging.static_values.get(&span);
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

    /// Desugars both `Expr::Call { callee, args }` and `Expr::Pipeline { value, target, propagate }`
    /// into `(callee_expr, arg_exprs, propagate)`.
    pub(crate) fn desugar_call_like(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<(ExprId, Vec<ExprId>, bool)> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Call { callee, args } => {
                Some((*callee, args.iter().map(|a| a.value).collect(), false))
            }
            Expr::Pipeline {
                value,
                target,
                propagate,
                ..
            } => match &ast.expr(*target).value {
                Expr::Call { callee, args } => {
                    let mut all = Vec::with_capacity(1 + args.len());
                    all.push(*value);
                    all.extend(args.iter().map(|a| a.value));
                    Some((*callee, all, propagate.is_some()))
                }
                Expr::Wrap { .. } => None,
                _ => Some((*target, vec![*value], propagate.is_some())),
            },
            _ => None,
        }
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
                // An implicit array length is an erased integer. Entry predicates
                // can refer to it before their expressions have been typechecked.
                self.resolve(path.span).is_some_and(|id| {
                    self.hir.is_erased_index(id)
                        || self
                            .bindings
                            .get(&id)
                            .is_some_and(|ty| matches!(self.normalize(ty).erased_base(), Ty::Int))
                })
            }
            Expr::Call { .. }
            | Expr::Pipeline {
                propagate: None, ..
            } => {
                if let Some((callee, _, false)) = self.desugar_call_like(file, expr)
                    && let Expr::Path(path) = &ast.expr(callee).value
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
                if matches!(
                    op.value.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "&" | "|" | "^"
                ) =>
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
                Value::F32(bits) => return Some(Atom::KeyConst(KeyConst::F32(*bits))),
                Value::F64(bits) => return Some(Atom::KeyConst(KeyConst::F64(*bits))),
                Value::Str(s) => return Some(Atom::KeyConst(KeyConst::str(s))),
                Value::Bool(b) => return Some(Atom::KeyConst(KeyConst::Bool(*b))),
                Value::Bytes(b) => return Some(Atom::KeyConst(KeyConst::Bytes(b.clone()))),
                Value::Unit => return Some(Atom::KeyConst(KeyConst::Unit)),
                _ => {}
            }
        }
        match &ast.expr(expr).value {
            Expr::Unit => return Some(Atom::KeyConst(KeyConst::Unit)),
            Expr::Literal(lit) => {
                let is_f32 = lit.kind == lang_syntax::syntax::LiteralKind::F64
                    && self
                        .types
                        .get(&span)
                        .is_some_and(|t| self.normalize(t).erased_base() == Ty::F32);
                let parsed = if is_f32 {
                    crate::value::literal_f32(lit).ok()?
                } else {
                    crate::literal(lit).ok()?
                };
                match parsed {
                    Value::Int(n) => return n.to_i128().map(|c| Atom::KeyConst(KeyConst::Int(c))),
                    Value::F32(bits) => return Some(Atom::KeyConst(KeyConst::F32(bits))),
                    Value::F64(bits) => return Some(Atom::KeyConst(KeyConst::F64(bits))),
                    Value::Str(s) => return Some(Atom::KeyConst(KeyConst::str(&s))),
                    Value::Bool(b) => return Some(Atom::KeyConst(KeyConst::Bool(b))),
                    Value::Bytes(b) => return Some(Atom::KeyConst(KeyConst::Bytes(b))),
                    _ => return None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                match self.key_expr_to_atom(dctx, dbm, *value) {
                    Some(Atom::KeyConst(KeyConst::Int(c))) => {
                        return c.checked_neg().map(|nc| Atom::KeyConst(KeyConst::Int(nc)));
                    }
                    Some(Atom::KeyConst(KeyConst::F32(bits))) => {
                        return Some(Atom::KeyConst(KeyConst::F32(
                            (-f32::from_bits(bits)).to_bits(),
                        )));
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

    pub(crate) fn is_float_scalar_in(&self, generics: &GenericEnv, ty: &Ty) -> bool {
        match self.normalize(ty).erased_base() {
            Ty::F32 | Ty::F64 => true,
            Ty::Infer(id) if self.infer.float_infers.contains(&id) => true,
            Ty::Domain(dom) => {
                !dom.is_empty()
                    && dom
                        .iter()
                        .all(|t| matches!(self.normalize(t).erased_base(), Ty::F32 | Ty::F64))
            }
            Ty::Param(id) => generics.domains.get(&id).is_some_and(|dom| {
                !dom.is_empty()
                    && dom
                        .iter()
                        .all(|t| matches!(self.normalize(t).erased_base(), Ty::F32 | Ty::F64))
            }),
            _ => false,
        }
    }

    pub(crate) fn float_scalar_includes_f32_in(&self, generics: &GenericEnv, ty: &Ty) -> bool {
        match self.normalize(ty).erased_base() {
            Ty::F32 => true,
            Ty::Infer(id) if self.infer.float_infers.contains(&id) => true,
            Ty::Domain(dom) => {
                !dom.is_empty()
                    && dom
                        .iter()
                        .all(|t| matches!(self.normalize(t).erased_base(), Ty::F32 | Ty::F64))
                    && dom
                        .iter()
                        .any(|t| self.normalize(t).erased_base() == Ty::F32)
            }
            Ty::Param(id) => generics.domains.get(&id).is_some_and(|dom| {
                !dom.is_empty()
                    && dom
                        .iter()
                        .all(|t| matches!(self.normalize(t).erased_base(), Ty::F32 | Ty::F64))
                    && dom
                        .iter()
                        .any(|t| self.normalize(t).erased_base() == Ty::F32)
            }),
            _ => false,
        }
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
            Ty::F32 | Ty::F64 => true,
            Ty::Infer(id) if self.infer.float_infers.contains(&id) => true,
            Ty::Param(id) if self.key_parameters.contains(&id) => false,
            Ty::Refined(inner, _) => self.ty_contains_f64_rec(generics, &inner, seen),
            Ty::Domain(dom) => dom
                .iter()
                .any(|t| self.ty_contains_f64_rec(generics, t, seen)),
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
            Ty::Set(e) => self.ty_contains_f64_rec(generics, &e, seen),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = adt.arguments.iter().any(|arg| match arg {
                    crate::GenericValue::Type(t) => self.ty_contains_f64_rec(generics, t, seen),
                    _ => false,
                }) || if !adt.arguments.is_empty()
                    && self.adts.dependent_adts.contains(&adt.definition)
                {
                    let norm_args = self.finalize_generic_values(&adt.arguments);
                    if let Some(entries) =
                        self.adts.instantiated_nominal_layouts.get(&adt.definition)
                        && let Some((_, rep)) = entries.iter().find(|(a, _)| *a == norm_args)
                    {
                        self.ty_contains_f64_rec(generics, rep, seen)
                    } else {
                        true
                    }
                } else {
                    self.adts
                        .nominal_layouts
                        .get(&adt.definition)
                        .is_some_and(|rep| self.ty_contains_f64_rec(generics, rep, seen))
                };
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
        let norm = self.normalize(&ty);
        if let Some(elem) = norm.as_set(self.hir) {
            return self.ty_contains_f64_in(dctx.generics, elem);
        }
        match norm.erased_base() {
            Ty::Map(k, _) => self.ty_contains_f64_in(dctx.generics, &k),
            Ty::Array(_) | Ty::Bytes | Ty::Str => false,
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
        let norm = self.normalize(&base_ty);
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
        let norm = self.normalize(&base_ty);
        matches!(norm, Ty::Map(..)).then_some((*base, *index))
    }

    pub(super) fn is_map_safe_index(&self, env: &Env, expr: ExprId) -> Option<(ExprId, ExprId)> {
        self.is_map_safe_index_in(env.ctx.file, expr)
    }

    pub(crate) fn is_proved_map_index(
        &self,
        env: &mut Env,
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
        env.with_dbm_scope(|env, scratch| {
            let Some(key_atom) = self.key_expr_to_atom(env.dbm_ctx(), scratch, key_expr) else {
                return false;
            };
            let goal = crate::solver::ProofPred::Contains {
                container: Atom::Val(base_place),
                key: key_atom,
                negated: false,
            };
            scratch.entails_mut(&goal)
        })
    }

    // -------------------------------------------------------------------------
    // Proof Queries (used by `/`, `%`, `<<`, `>>`, `xs[i]`, `s[lo..hi]`)
    // -------------------------------------------------------------------------

    pub(crate) fn is_proved_nonzero(&self, env: &mut Env, expr: ExprId) -> bool {
        env.with_dbm_scope(|env, scratch| {
            let t = self.expr_to_atom(env.dbm_ctx(), scratch, expr);
            scratch.entails_mut(&crate::solver::ProofPred::diff_ne(Some(t), None, 0))
        })
    }

    pub(crate) fn is_proved_nonneg(&self, env: &mut Env, expr: ExprId) -> bool {
        env.with_dbm_scope(|env, scratch| {
            let t = self.expr_to_atom(env.dbm_ctx(), scratch, expr);
            scratch.entails_mut(&crate::solver::ProofPred::diff_le(None, Some(t), 0))
        })
    }

    pub(crate) fn is_proved_valid_left_shift(&self, env: &mut Env, expr: ExprId) -> bool {
        env.with_dbm_scope(|env, scratch| {
            let t = self.expr_to_atom(env.dbm_ctx(), scratch, expr);
            let goal = crate::solver::ProofPred::and(vec![
                crate::solver::ProofPred::diff_le(None, Some(t.clone()), 0),
                crate::solver::ProofPred::diff_le(Some(t), None, 65_536),
            ]);
            scratch.entails_mut(&goal)
        })
    }

    pub(crate) fn is_proved_small_shift(&self, env: &mut Env, expr: ExprId) -> bool {
        env.with_dbm_scope(|env, scratch| {
            let t = self.expr_to_atom(env.dbm_ctx(), scratch, expr);
            let goal = crate::solver::ProofPred::and(vec![
                crate::solver::ProofPred::diff_le(None, Some(t.clone()), 0),
                crate::solver::ProofPred::diff_le(Some(t), None, 64),
            ]);
            scratch.entails_mut(&goal)
        })
    }

    pub(crate) fn record_via_len_reliance_for_pred(
        &mut self,
        env: &Env,
        scratch: &mut Dbm,
        pred: &crate::solver::ProofPred<Atom>,
    ) {
        if env.flags.shadow || env.flow.refinements.protected_via_lens.is_empty() {
            return;
        }
        let Some(fn_id) = env.fn_ctx.current_fn else {
            return;
        };
        for &vid in &env.flow.refinements.protected_via_lens {
            if self
                .proofs
                .via_non_shared_required
                .get(&fn_id)
                .is_some_and(|s| s.contains(&vid))
            {
                continue;
            }
            let relies = scratch.scope(|dropped| {
                dropped.forget_matching(
                    |a| matches!(a, Atom::Len(p) if p.root == vid && p.path.is_empty()),
                );
                !dropped.entails_mut(pred)
            });
            if relies {
                self.proofs
                    .via_non_shared_required
                    .entry(fn_id)
                    .or_default()
                    .insert(vid);
            }
        }
    }

    pub(crate) fn is_proved_index(
        &mut self,
        env: &mut Env,
        base_expr: Option<ExprId>,
        index: ExprId,
    ) -> bool {
        let Some(base_expr) = base_expr else {
            return false;
        };
        env.with_dbm_scope(|env, scratch| {
            let idx = self.expr_to_atom(env.dbm_ctx(), scratch, index);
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
                self.constrain_len_expr(env.dbm_ctx(), scratch, &t, base_expr);
                t
            };
            let upper_pred =
                crate::solver::ProofPred::diff_le(Some(idx.clone()), Some(len_atom), -1);
            let full_goal = crate::solver::ProofPred::and(vec![
                crate::solver::ProofPred::diff_le(None, Some(idx), 0),
                upper_pred.clone(),
            ]);
            let ok = scratch.entails_mut(&full_goal);
            if ok && !env.flow.refinements.protected_via_lens.is_empty() {
                self.record_via_len_reliance_for_pred(env, scratch, &upper_pred);
            }
            ok
        })
    }

    pub(crate) fn is_proved_slice(
        &mut self,
        env: &mut Env,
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
        env.with_dbm_scope(|env, scratch| {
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
                self.constrain_len_expr(env.dbm_ctx(), scratch, &t, base_expr);
                t
            };
            let mut upper_goals = Vec::new();
            let mut all_goals = Vec::new();
            let ok = match (start, end, inclusive) {
                (None, None, false) => true,
                (None, Some(hi), false) => {
                    let h = self.expr_to_atom(env.dbm_ctx(), scratch, hi);
                    let up = crate::solver::ProofPred::diff_le(Some(h.clone()), Some(len_atom), 0);
                    upper_goals.push(up.clone());
                    all_goals.push(crate::solver::ProofPred::diff_le(None, Some(h), 0));
                    all_goals.push(up);
                    scratch.entails_mut(&crate::solver::ProofPred::and(all_goals))
                }
                (None, Some(hi), true) => {
                    let h = self.expr_to_atom(env.dbm_ctx(), scratch, hi);
                    let up = crate::solver::ProofPred::diff_le(Some(h.clone()), Some(len_atom), -1);
                    upper_goals.push(up.clone());
                    all_goals.push(crate::solver::ProofPred::diff_le(None, Some(h), 0));
                    all_goals.push(up);
                    scratch.entails_mut(&crate::solver::ProofPred::and(all_goals))
                }
                (Some(lo), None, false) => {
                    let l = self.expr_to_atom(env.dbm_ctx(), scratch, lo);
                    let up = crate::solver::ProofPred::diff_le(Some(l.clone()), Some(len_atom), 0);
                    upper_goals.push(up.clone());
                    all_goals.push(crate::solver::ProofPred::diff_le(None, Some(l), 0));
                    all_goals.push(up);
                    scratch.entails_mut(&crate::solver::ProofPred::and(all_goals))
                }
                (Some(lo), Some(hi), false) => {
                    let l = self.expr_to_atom(env.dbm_ctx(), scratch, lo);
                    let h = self.expr_to_atom(env.dbm_ctx(), scratch, hi);
                    let up = crate::solver::ProofPred::diff_le(Some(h.clone()), Some(len_atom), 0);
                    upper_goals.push(up.clone());
                    all_goals.push(crate::solver::ProofPred::diff_le(None, Some(l.clone()), 0));
                    all_goals.push(crate::solver::ProofPred::diff_le(Some(l), Some(h), 0));
                    all_goals.push(up);
                    scratch.entails_mut(&crate::solver::ProofPred::and(all_goals))
                }
                (Some(lo), Some(hi), true) => {
                    let l = self.expr_to_atom(env.dbm_ctx(), scratch, lo);
                    let h = self.expr_to_atom(env.dbm_ctx(), scratch, hi);
                    let up = crate::solver::ProofPred::diff_le(Some(h.clone()), Some(len_atom), -1);
                    upper_goals.push(up.clone());
                    all_goals.push(crate::solver::ProofPred::diff_le(None, Some(l.clone()), 0));
                    all_goals.push(crate::solver::ProofPred::diff_le(Some(l), Some(h), 0));
                    all_goals.push(up);
                    scratch.entails_mut(&crate::solver::ProofPred::and(all_goals))
                }
                _ => false,
            };
            if ok && !upper_goals.is_empty() && !env.flow.refinements.protected_via_lens.is_empty()
            {
                let pred = crate::solver::ProofPred::and(upper_goals);
                self.record_via_len_reliance_for_pred(env, scratch, &pred);
            }
            ok
        })
    }
}
