use std::collections::HashMap;

use lang_source::span::FileId;
use lang_syntax::syntax::{Expr, ExprId};

use crate::{
    ProofAstArg, Ty, Value,
    check::{Checker, Env},
    env::DbmCtx,
    solver::{Atom, Dbm, KeyConst, PathStep, Place, ProofPred},
};

use super::{LinExpr, ProofArgVal, ast_arg_to_proof_val};

impl Checker<'_> {
    pub(crate) fn eval_const_int_bound(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<num_bigint::BigInt> {
        let node = self.ast(file).expr(expr);
        if let Some(Value::Int(n)) = self.staging.static_values.get(&node.span) {
            return Some(n.clone());
        }
        match &node.value {
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::Int(n) => Some(n),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_const_int_bound(file, *value).map(|n| -n)
            }
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(Value::Int(n)) = self.static_constant_value(id) {
                    return Some(n.clone());
                }
                None
            }
            Expr::Binary { op, left, right } => {
                let l = self.eval_const_int_bound(file, *left)?;
                let r = self.eval_const_int_bound(file, *right)?;
                match op.value.as_str() {
                    "+" => Some(l + r),
                    "-" => Some(l - r),
                    "*" => Some(l * r),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn eval_const_f64_bound(&self, file: FileId, expr: ExprId) -> Option<f64> {
        let node = self.ast(file).expr(expr);
        match self.staging.static_values.get(&node.span) {
            Some(Value::F32(bits)) => return Some(f64::from(f32::from_bits(*bits))),
            Some(Value::F64(bits)) => return Some(f64::from_bits(*bits)),
            _ => {}
        }
        match &node.value {
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::F32(bits) => Some(f64::from(f32::from_bits(bits))),
                Value::F64(bits) => Some(f64::from_bits(bits)),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_const_f64_bound(file, *value).map(|v| -v)
            }
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                match self.static_constant_value(id) {
                    Some(Value::F32(bits)) => Some(f64::from(f32::from_bits(*bits))),
                    Some(Value::F64(bits)) => Some(f64::from_bits(*bits)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn float_bound_to_atom(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        bound: &crate::FloatBound,
    ) -> Option<Atom> {
        match bound {
            crate::FloatBound::Const(bits) => Some(Atom::KeyConst(KeyConst::F64(*bits))),
            crate::FloatBound::Place(p) => {
                let a = Atom::Val(p.clone());
                dbm.ensure_atom(a.clone());
                Some(a)
            }
            crate::FloatBound::Expr(file, expr) => {
                if let Some(v) = self.eval_const_f64_bound(*file, *expr) {
                    return Some(Atom::KeyConst(KeyConst::F64(v.to_bits())));
                }
                if *file == dctx.file
                    && let Some(place) = self.resolve_place_in(dctx.file, *expr)
                {
                    let a = Atom::Val(place);
                    dbm.ensure_atom(a.clone());
                    return Some(a);
                }
                None
            }
        }
    }

    pub(crate) fn bound_expr_to_lin(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        bound: &crate::BoundExpr,
    ) -> Option<LinExpr<Atom>> {
        match bound {
            crate::BoundExpr::Const(c) => Some(LinExpr::Const(*c)),
            crate::BoundExpr::Place(p, off) => {
                let a = Atom::Val(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            crate::BoundExpr::Len(p, off) => {
                let a = Atom::Len(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            crate::BoundExpr::EntryVal(p, off) => {
                let a = Atom::EntryVal(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            crate::BoundExpr::EntryLen(p, off) => {
                let a = Atom::EntryLen(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            crate::BoundExpr::Expr(file, expr) if *file == dctx.file => {
                self.lower_proof_expr_to_lin(dctx, dbm, *expr)
            }
            crate::BoundExpr::SelfField(..)
            | crate::BoundExpr::SelfFieldLen(..)
            | crate::BoundExpr::Expr(..) => None,
        }
    }

    pub(crate) fn ty_contains_refinement(ty: &Ty) -> bool {
        match ty {
            Ty::Refined(..) | Ty::Literal(_) | Ty::Computed(_) => true,
            Ty::Tuple(items) => items.iter().any(|m| Self::ty_contains_refinement(&m.ty)),
            Ty::Record(fields, _) => fields.values().any(|m| Self::ty_contains_refinement(&m.ty)),
            Ty::Array(item) => Self::ty_contains_refinement(&item.ty),
            Ty::Map(key, val) => {
                Self::ty_contains_refinement(key) || Self::ty_contains_refinement(&val.ty)
            }
            Ty::Set(elem) => Self::ty_contains_refinement(elem),
            Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                crate::GenericValue::Type(t) => Self::ty_contains_refinement(t),
                _ => false,
            }),
            _ => false,
        }
    }

    pub(crate) fn guard_arg_for_env(
        &self,
        env: &Env,
        file: FileId,
        opt: Option<ProofAstArg>,
    ) -> Option<ProofArgVal> {
        if !env.fn_ctx.closure_result_bindings.is_empty()
            && let Some(arg) = opt
            && let Some(mapped) =
                self.eval_mapped_guard_arg(file, arg, &env.fn_ctx.closure_result_bindings)
        {
            return Some(mapped);
        }
        if file == env.ctx.file {
            Some(ast_arg_to_proof_val(opt))
        } else {
            match opt {
                Some(arg) => self.eval_mapped_guard_arg(file, arg, &HashMap::new()),
                None => Some(ProofArgVal::Unbound),
            }
        }
    }

    pub(crate) fn seed_ty_refinements(&mut self, env: &mut Env, place: &Place, ty: &Ty) {
        use num_traits::ToPrimitive;
        let norm = self.normalize(ty);
        match &norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    let a = Atom::Val(place.clone());
                    env.flow.refinements.dbm.add_eq(a, Atom::Zero, c);
                }
            }
            Ty::Literal(Value::Bool(b)) => {
                env.flow.refinements.dbm.add_bool(place.clone(), *b);
            }
            Ty::Refined(base, refs) => {
                self.seed_ty_refinements(env, place, base);
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let (dctx, dbm) = env.split_dbm();
                            let subj = LinExpr::Pos {
                                atom: Atom::Val(place.clone()),
                                offset: 0,
                            };
                            dbm.ensure_atom(Atom::Val(place.clone()));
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
                                    subj,
                                    hi_lin,
                                )
                            {
                                dbm.assume(&pred);
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let (dctx, dbm) = env.split_dbm();
                            let subj = Atom::Val(place.clone());
                            dbm.ensure_atom(subj.clone());
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, lo_b)
                            {
                                dbm.assume(&ProofPred::FloatBound {
                                    atom: subj.clone(),
                                    constraint: crate::solver::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, hi_b)
                            {
                                dbm.assume(&ProofPred::FloatBound {
                                    atom: subj,
                                    constraint: if *inclusive {
                                        crate::solver::FloatConstraint::Le
                                    } else {
                                        crate::solver::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let (dctx, dbm) = env.split_dbm();
                            let len_atom = Atom::Len(place.clone());
                            dbm.ensure_atom(len_atom.clone());
                            dbm.add_le(Atom::Zero, len_atom.clone(), 0);
                            let subj = LinExpr::Pos {
                                atom: len_atom,
                                offset: 0,
                            };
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
                                    subj,
                                    hi_lin,
                                )
                            {
                                dbm.assume(&pred);
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::SingletonExpr(bound) => {
                            let (dctx, dbm) = env.split_dbm();
                            let subj = LinExpr::Pos {
                                atom: Atom::Val(place.clone()),
                                offset: 0,
                            };
                            dbm.ensure_atom(Atom::Val(place.clone()));
                            if let Some(rhs) = self.bound_expr_to_lin(dctx, dbm, bound)
                                && let Some(pred) = LinExpr::compare("==", subj, rhs)
                            {
                                dbm.assume(&pred);
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let (dctx, dbm) = env.split_dbm();
                            let subj = LinExpr::Pos {
                                atom: Atom::Val(place.clone()),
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
                                            disj.push(ProofPred::and(parts));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !disj.is_empty() && disj.len() == members.len() {
                                dbm.assume(&ProofPred::or(disj));
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let inner_pred = match pred {
                                crate::BoolSingletonPred::Has { container, key } => {
                                    let prev_file = env.ctx.file;
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    let key_atom = self.key_expr_to_atom(
                                        eval_env.dbm_ctx(),
                                        &mut scratch,
                                        *key,
                                    );
                                    let _ = prev_file;
                                    key_atom.map(|ka| ProofPred::Contains {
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
                            if let Some(p) = inner_pred {
                                let b_true = ProofPred::Bool {
                                    atom: Atom::Val(place.clone()),
                                    negated: false,
                                };
                                let b_false = ProofPred::Bool {
                                    atom: Atom::Val(place.clone()),
                                    negated: true,
                                };
                                let not_p = p.negate();
                                let iff = ProofPred::or(vec![
                                    ProofPred::and(vec![b_true, p]),
                                    ProofPred::and(vec![b_false, not_p]),
                                ]);
                                scratch.assume(&iff);
                                scratch.forget_temps();
                                env.flow.refinements.dbm = scratch;
                            }
                        }
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Place(place.clone()));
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
                                if let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                ) {
                                    scratch.assume(&pred);
                                    scratch.forget_temps();
                                    env.flow.refinements.dbm = scratch;
                                }
                            }
                        }
                        crate::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let prev_file = std::mem::replace(&mut env.ctx.file, *file);
                            self.relate_proofs(env, *expr, true);
                            env.ctx.file = prev_file;
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            let (dctx, dbm) = env.split_dbm();
                            if let Some(inst) =
                                self.instantiate_refinement_pred_on_place(dctx, dbm, place, pred)
                            {
                                dbm.assume(&inst);
                            }
                            dbm.forget_temps();
                        }
                    }
                }
            }
            Ty::Tuple(items) => {
                for (idx, member) in items.iter().enumerate() {
                    if Self::ty_contains_refinement(&member.ty) {
                        let mut sub = place.clone();
                        sub.path.push(PathStep::Tuple(idx));
                        self.seed_ty_refinements(env, &sub, &member.ty);
                    }
                }
            }
            Ty::Record(fields, _) => {
                for (name, member) in fields {
                    if Self::ty_contains_refinement(&member.ty) {
                        let mut sub = place.clone();
                        sub.path.push(PathStep::field(name));
                        self.seed_ty_refinements(env, &sub, &member.ty);
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn refinement_atom_to_dbm_atom(
        &self,
        dctx: crate::env::DbmCtx<'_>,
        dbm: &mut Dbm,
        place: &Place,
        atom: &crate::RefinementAtom,
    ) -> Option<Atom> {
        match atom {
            crate::RefinementAtom::SelfVal(steps) => {
                let mut p = place.clone();
                p.path.extend(steps.iter().copied());
                let a = Atom::Val(p);
                dbm.ensure_atom(a.clone());
                Some(a)
            }
            crate::RefinementAtom::SelfLen(steps) => {
                let mut p = place.clone();
                p.path.extend(steps.iter().copied());
                let a = Atom::Len(p);
                dbm.ensure_atom(a.clone());
                Some(a)
            }
            crate::RefinementAtom::Bound(b) => {
                let lin = self.bound_expr_to_lin(dctx, dbm, b)?;
                match lin {
                    LinExpr::Const(0) => Some(Atom::Zero),
                    LinExpr::Const(c) => {
                        let t = dbm.fresh_temp();
                        dbm.add_eq(t.clone(), Atom::Zero, c);
                        Some(t)
                    }
                    LinExpr::Pos { atom, offset: 0 } => {
                        dbm.ensure_atom(atom.clone());
                        Some(atom)
                    }
                    LinExpr::Pos { atom, offset } => {
                        let t = dbm.fresh_temp();
                        dbm.add_eq(t.clone(), atom, offset);
                        Some(t)
                    }
                    _ => None,
                }
            }
            crate::RefinementAtom::Const(kc) => Some(Atom::KeyConst(kc.clone())),
        }
    }

    pub(crate) fn instantiate_refinement_pred_on_place(
        &self,
        dctx: crate::env::DbmCtx<'_>,
        dbm: &mut Dbm,
        place: &Place,
        pred: &ProofPred<crate::RefinementAtom>,
    ) -> Option<ProofPred<Atom>> {
        pred.map_atoms(&mut |a| self.refinement_atom_to_dbm_atom(dctx, dbm, place, a))
    }
}
