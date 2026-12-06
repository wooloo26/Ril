use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Expr, ExprId, Pattern, StmtKind, Type};
use num_traits::ToPrimitive;

use crate::{
    GenericValue, ProofAstArg, Ty, Value,
    check::{Checker, Env, Phase},
    dbm::{Atom, Dbm, KeyConst, PathStep, Place, ProofAtom, ProofPlace, ProofPred},
    env::DbmCtx,
};

use super::{
    CallReturnProof, CallerArgRef, ExportProof, LinExpr, LowerError, ProofArgVal, ReturnAtom,
    TfLocal, ast_arg_to_proof_val,
};

pub(super) struct TfLowerCtx<'a> {
    pub(super) file: FileId,
    pub(super) locals: &'a mut HashMap<DefinitionId, TfLocal>,
    pub(super) type_bindings: &'a HashMap<DefinitionId, Ty>,
    pub(super) stack: &'a mut HashSet<DefinitionId>,
}

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // 10. First-Class TypeRefinement Seeding, Verification & Decidable Lowering
    // -------------------------------------------------------------------------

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
        if let Some(Value::F64(bits)) = self.staging.static_values.get(&node.span) {
            return Some(f64::from_bits(*bits));
        }
        match &node.value {
            Expr::Literal(lit) => match crate::literal(lit).ok()? {
                Value::F64(bits) => Some(f64::from_bits(bits)),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_const_f64_bound(file, *value).map(|v| -v)
            }
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(Value::F64(bits)) = self.static_constant_value(id) {
                    return Some(f64::from_bits(*bits));
                }
                None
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

    pub(super) fn bind_tf_pattern(
        &mut self,
        ctx: &mut TfLowerCtx<'_>,
        pat: &Pattern,
        rhs: ExprId,
        span: Span,
    ) -> Result<(), LowerError> {
        let file = ctx.file;
        match pat {
            Pattern::Wildcard => Ok(()),
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    let val = self.lower_tf_arg_with_types(
                        file,
                        rhs,
                        ctx.locals,
                        ctx.type_bindings,
                        ctx.stack,
                    )?;
                    ctx.locals.insert(id, val);
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                if let Expr::Tuple(exprs) = self.ast(file).expr(rhs).value.clone()
                    && exprs.len() == elems.len()
                {
                    for (sub_pat_id, sub_expr) in elems.iter().zip(exprs) {
                        let sub_pat = self.ast(file).pattern(*sub_pat_id).value.clone();
                        self.bind_tf_pattern(ctx, &sub_pat, sub_expr, span)?;
                    }
                    return Ok(());
                }
                let val = self.lower_tf_arg_with_types(
                    file,
                    rhs,
                    ctx.locals,
                    ctx.type_bindings,
                    ctx.stack,
                )?;
                let TfLocal::Place(base_place) = val else {
                    return Err(LowerError {
                        span,
                        reason: "tuple destructuring binding is outside the decidable proof fragment",
                    });
                };
                for (i, sub_pat_id) in elems.iter().enumerate() {
                    let mut elem_place = base_place.clone();
                    elem_place.path.push(PathStep::Tuple(i));
                    self.bind_tf_place_pattern(file, *sub_pat_id, elem_place, ctx.locals, span)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                if let Expr::Record {
                    fields: rhs_fields, ..
                } = self.ast(file).expr(rhs).value.clone()
                {
                    for f in fields {
                        if let Some(rf) = rhs_fields.iter().find(|rf| rf.name.value == f.name.value)
                            && let Some(val_expr) = rf.value
                        {
                            if let Some(sub_pat_id) = f.pattern {
                                let sub_pat = self.ast(file).pattern(sub_pat_id).value.clone();
                                self.bind_tf_pattern(ctx, &sub_pat, val_expr, span)?;
                            } else if let Some(id) = self.resolve(f.name.span) {
                                let val = self.lower_tf_arg_with_types(
                                    file,
                                    val_expr,
                                    ctx.locals,
                                    ctx.type_bindings,
                                    ctx.stack,
                                )?;
                                ctx.locals.insert(id, val);
                            }
                        }
                    }
                    return Ok(());
                }
                let val = self.lower_tf_arg_with_types(
                    file,
                    rhs,
                    ctx.locals,
                    ctx.type_bindings,
                    ctx.stack,
                )?;
                let TfLocal::Place(base_place) = val else {
                    return Err(LowerError {
                        span,
                        reason: "record destructuring binding is outside the decidable proof fragment",
                    });
                };
                for f in fields {
                    let mut field_place = base_place.clone();
                    field_place.path.push(PathStep::Field(f.name.value.clone()));
                    if let Some(sub_pat_id) = f.pattern {
                        self.bind_tf_place_pattern(
                            file,
                            sub_pat_id,
                            field_place,
                            ctx.locals,
                            span,
                        )?;
                    } else if let Some(id) = self.resolve(f.name.span) {
                        ctx.locals.insert(id, TfLocal::Place(field_place));
                    }
                }
                Ok(())
            }
            _ => Err(LowerError {
                span,
                reason: "destructuring binding is outside the decidable proof fragment",
            }),
        }
    }

    pub(super) fn bind_tf_place_pattern(
        &self,
        file: FileId,
        pat_id: syntax::PatternId,
        place: ProofPlace,
        locals: &mut HashMap<DefinitionId, TfLocal>,
        span: Span,
    ) -> Result<(), LowerError> {
        match &self.ast(file).pattern(pat_id).value {
            Pattern::Wildcard => Ok(()),
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    locals.insert(id, TfLocal::Place(place));
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                for (i, &sub) in elems.iter().enumerate() {
                    let mut sub_place = place.clone();
                    sub_place.path.push(PathStep::Tuple(i));
                    self.bind_tf_place_pattern(file, sub, sub_place, locals, span)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    let mut sub_place = place.clone();
                    sub_place.path.push(PathStep::Field(f.name.value.clone()));
                    if let Some(sub_pat) = f.pattern {
                        self.bind_tf_place_pattern(file, sub_pat, sub_place, locals, span)?;
                    } else if let Some(id) = self.resolve(f.name.span) {
                        locals.insert(id, TfLocal::Place(sub_place));
                    }
                }
                Ok(())
            }
            _ => Err(LowerError {
                span,
                reason: "nested pattern binding is outside the decidable proof fragment",
            }),
        }
    }

    pub(super) fn resolve_tf_quoted_ty(
        &mut self,
        file: FileId,
        quoted_ty: syntax::TypeId,
        type_bindings: &HashMap<DefinitionId, Ty>,
    ) -> Ty {
        if let Type::Named(path) = &self.ast(file).ty(quoted_ty).value
            && path.segments.len() == 1
            && path
                .segments
                .first()
                .is_some_and(|s| s.arguments.is_empty())
            && let Some(pid) = self.resolve(path.span)
            && let Some(bound) = type_bindings.get(&pid)
        {
            return self.normalize(bound);
        }
        let mut tenv = Env::new(file, self.hir.module_scope(file));
        tenv.ctx.phase = Phase::TypeEval;
        tenv.flags.shadow = true;
        for (&pid, ty) in type_bindings {
            tenv.generics_mut()
                .values
                .insert(pid, GenericValue::Type(ty.clone()));
        }
        let resolved = self.type_expr(&mut tenv, quoted_ty);
        self.normalize(&resolved)
    }

    pub(super) fn match_tf_type_pattern(
        &mut self,
        file: FileId,
        pat_ty: syntax::TypeId,
        actual_ty: &Ty,
        type_bindings: &mut HashMap<DefinitionId, Ty>,
    ) -> bool {
        let actual = self.normalize(actual_ty);
        let pat_node = self.ast(file).ty(pat_ty).value.clone();
        match pat_node {
            Type::PatternWildcard => true,
            Type::PatternBinding(name) => {
                if let Some(bid) = self.resolve(name.span) {
                    type_bindings.insert(bid, actual);
                }
                true
            }
            Type::TypeFn {
                any_params,
                params: pat_params,
                result: pat_res,
            } => match &actual {
                Ty::TypeFn {
                    params: act_params,
                    result: act_res,
                } => {
                    if !any_params && pat_params.len() != act_params.len() {
                        return false;
                    }
                    if !any_params {
                        for (&pp, ap) in pat_params.iter().zip(act_params.iter()) {
                            if !self.match_tf_type_pattern(file, pp, ap, type_bindings) {
                                return false;
                            }
                        }
                    }
                    self.match_tf_type_pattern(file, pat_res, act_res, type_bindings)
                }
                _ => false,
            },
            Type::Array(_, pat_elem) => match &actual.erased_base() {
                Ty::Array(elem) => {
                    self.match_tf_type_pattern(file, pat_elem, &elem.ty, type_bindings)
                }
                _ => false,
            },
            Type::Map(pat_k, _, pat_v) => match &actual.erased_base() {
                Ty::Map(k, v) => {
                    self.match_tf_type_pattern(file, pat_k, k, type_bindings)
                        && self.match_tf_type_pattern(file, pat_v, &v.ty, type_bindings)
                }
                _ => false,
            },
            Type::Tuple(pat_items) => match &actual.erased_base() {
                Ty::Tuple(act_items) if act_items.len() == pat_items.len() => pat_items
                    .iter()
                    .zip(act_items.iter())
                    .all(|(p, a)| self.match_tf_type_pattern(file, p.1, &a.ty, type_bindings)),
                _ => false,
            },
            Type::Record { fields, tail } => match &actual.erased_base() {
                Ty::Record(act_fields, _) => {
                    if tail.is_none() && fields.len() != act_fields.len() {
                        return false;
                    }
                    fields.iter().all(|f| {
                        act_fields.get(&f.name.value).is_some_and(|am| {
                            self.match_tf_type_pattern(file, f.ty, &am.ty, type_bindings)
                        })
                    })
                }
                _ => false,
            },
            Type::Option(pat_inner) => match &actual.erased_base() {
                Ty::Adt(adt)
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Option) =>
                {
                    if let Some(GenericValue::Type(inner)) = adt.arguments.first() {
                        self.match_tf_type_pattern(file, pat_inner, inner, type_bindings)
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Type::Result(pat_ok, pat_err) => match &actual.erased_base() {
                Ty::Adt(adt)
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Result) =>
                {
                    if let (Some(GenericValue::Type(ok)), Some(GenericValue::Type(err))) =
                        (adt.arguments.first(), adt.arguments.get(1))
                    {
                        self.match_tf_type_pattern(file, pat_ok, ok, type_bindings)
                            && self.match_tf_type_pattern(file, pat_err, err, type_bindings)
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Type::Named(path) => {
                let mut tenv = Env::new(file, self.hir.module_scope(file));
                tenv.ctx.phase = Phase::TypeEval;
                tenv.flags.shadow = true;
                let resolved = self.type_expr(&mut tenv, pat_ty);
                let base = self.normalize(&resolved).erased_base();
                if base == Ty::Unknown {
                    return false;
                }
                match (&base, &actual.erased_base()) {
                    (Ty::Adt(pa), Ty::Adt(aa)) if pa.definition == aa.definition => {
                        let args = path
                            .segments
                            .last()
                            .map(|s| s.arguments.as_slice())
                            .unwrap_or(&[]);
                        if args.is_empty() {
                            return true;
                        }
                        args.iter().zip(aa.arguments.iter()).all(|(ga, av)| {
                            if let (syntax::GenericArg::Type(pty), GenericValue::Type(aty)) =
                                (ga, av)
                            {
                                self.match_tf_type_pattern(file, *pty, aty, type_bindings)
                            } else {
                                true
                            }
                        })
                    }
                    _ => actual.erased_base() == base,
                }
            }
            _ => {
                let mut tenv = Env::new(file, self.hir.module_scope(file));
                tenv.ctx.phase = Phase::TypeEval;
                tenv.flags.shadow = true;
                let resolved = self.type_expr(&mut tenv, pat_ty);
                let base = self.normalize(&resolved).erased_base();
                base != Ty::Unknown && actual.erased_base() == base
            }
        }
    }

    pub(super) fn lower_tf_closure_call(
        &mut self,
        cfile: FileId,
        cexpr: ExprId,
        call_args: &[TfLocal],
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
        span: Span,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let Expr::Closure { params, body, .. } = self.ast(cfile).expr(cexpr).value.clone() else {
            return Err(LowerError {
                span,
                reason: "expected static predicate closure",
            });
        };
        let mut closure_locals = HashMap::new();
        for (param, arg) in params.iter().zip(call_args.iter()) {
            if let Some(pname) = &param.name
                && let Some(id) = self.resolve(pname.span)
            {
                let param_base = param.ty.map(|ty_id| {
                    let mut tenv = Env::new(cfile, self.hir.module_scope(cfile));
                    tenv.ctx.phase = Phase::TypeEval;
                    tenv.flags.shadow = true;
                    let ty = self.type_expr(&mut tenv, ty_id);
                    self.normalize(&ty).erased_base()
                });
                let is_bool = param_base == Some(Ty::Bool);
                let is_f64 = param_base == Some(Ty::F64);
                let bound = match arg {
                    TfLocal::Place(p) if is_bool => TfLocal::Pred(ProofPred::Bool {
                        atom: ProofAtom::Val(p.clone()),
                        negated: false,
                    }),
                    TfLocal::Place(p) if is_f64 => TfLocal::FloatPlace(p.clone()),
                    other => other.clone(),
                };
                closure_locals.insert(id, bound);
            }
        }
        self.lower_tf_body_with_types(cfile, body, &closure_locals, type_bindings, stack)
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
            crate::BoundExpr::Expr(..) => None,
        }
    }

    pub(crate) fn ty_contains_refinement(ty: &Ty) -> bool {
        match ty {
            Ty::Refined(..) | Ty::Literal(_) => true,
            Ty::Tuple(items) => items.iter().any(|m| Self::ty_contains_refinement(&m.ty)),
            Ty::Record(fields, _) => fields.values().any(|m| Self::ty_contains_refinement(&m.ty)),
            Ty::Draft(inner) => Self::ty_contains_refinement(inner),
            _ => false,
        }
    }

    pub(crate) fn guard_arg_for_env(
        &self,
        env: &Env,
        file: FileId,
        opt: Option<ProofAstArg>,
    ) -> Option<ProofArgVal> {
        if file == env.ctx.file {
            Some(ast_arg_to_proof_val(opt))
        } else {
            match opt {
                Some(arg) => self.eval_mapped_guard_arg(file, arg, &HashMap::new()),
                None => Some(ProofArgVal::Const(0)),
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
                                    constraint: crate::dbm::FloatConstraint::Ge,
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
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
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
                                    self.lower_expr_to_pred(
                                        eval_env.dbm_ctx(),
                                        &mut scratch,
                                        *expr_id,
                                    )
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
                        sub.path.push(PathStep::Field(name.clone()));
                        self.seed_ty_refinements(env, &sub, &member.ty);
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn verify_expr_predicate(
        &mut self,
        env: &mut Env,
        pred_expr: ExprId,
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) {
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        if let Some(pred) = self.lower_expr_to_pred(env.dbm_ctx(), &mut scratch, pred_expr)
            && !scratch.entails(&pred)
        {
            let mut diag = Diagnostic::error(Code::E0323, report_span, msg_prefix.to_owned());
            if !self.hir.is_stdlib_file(guard_span.file) {
                diag = diag.with_label(guard_span, "required by this refinement predicate");
            }
            self.attach_proof_failure_notes(&mut diag, &scratch, &pred);
            self.diagnostics.push(diag);
        }
    }

    pub(crate) fn verify_ty_refinements(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
    ) {
        self.verify_ty_refinements_with_code(
            env,
            expr,
            expected_ty,
            report_span,
            msg_prefix,
            Code::E0323,
        );
    }

    pub(crate) fn verify_ty_refinements_with_code(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        use num_traits::ToPrimitive;
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let norm = self.normalize(expected_ty);
        match &norm {
            Ty::Literal(expected_val) => {
                let expr_span = self.ast(env.ctx.file).expr(expr).span;
                if let Some(actual_val) = self.staging.static_values.get(&expr_span) {
                    if actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                crate::render_preview(expected_val),
                                crate::render_preview(actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(expr).value
                    && let Ok(actual_val) = crate::literal(lit)
                {
                    if &actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                crate::render_preview(expected_val),
                                crate::render_preview(&actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Value::Int(n) = expected_val
                    && let Some(c) = n.to_i128()
                {
                    let mut scratch = env.flow.refinements.dbm.clone();
                    let a = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                    let goal = ProofPred::diff_eq(Some(a), None, c);
                    if !scratch.entails(&goal) {
                        let mut diag = Diagnostic::error(
                            failure_code,
                            report_span,
                            format!("{msg_prefix}: value is not proved equal to {c}"),
                        );
                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                        self.diagnostics.push(diag);
                    }
                    return;
                }
                if let Some(actual_ty) = self.types.get(&expr_span)
                    && matches!(self.normalize(actual_ty), Ty::Literal(v) if &v == expected_val)
                {
                    return;
                }
                self.error(
                    failure_code,
                    report_span,
                    format!(
                        "{msg_prefix}: value is not statically proved equal to {}",
                        crate::render_preview(expected_val)
                    ),
                );
            }
            Ty::Refined(base, refs) => {
                self.verify_ty_refinements_with_code(
                    env,
                    expr,
                    base,
                    report_span,
                    msg_prefix,
                    failure_code,
                );
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(rhs) =
                                    self.float_bound_to_atom(env.dbm_ctx(), &mut scratch, lo_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom.clone(),
                                    constraint: crate::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) =
                                    self.float_bound_to_atom(env.dbm_ctx(), &mut scratch, hi_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom,
                                    constraint: if *inclusive {
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let len_atom = scratch.fresh_temp();
                            self.constrain_len_expr(env.dbm_ctx(), &mut scratch, &len_atom, expr);
                            let subj = LinExpr::Pos {
                                atom: len_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: array length does not satisfy '{}'",
                                            norm.display(self.hir)
                                        ),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let expr_span = self.ast(env.ctx.file).expr(expr).span;
                            // Fast path: literal value directly in the union.
                            let lit_val = self
                                .staging
                                .static_values
                                .get(&expr_span)
                                .cloned()
                                .or_else(|| {
                                    if let Expr::Literal(lit) =
                                        &self.ast(env.ctx.file).expr(expr).value
                                    {
                                        crate::literal(lit).ok()
                                    } else {
                                        None
                                    }
                                });
                            if let Some(val) = lit_val {
                                let matched = members.iter().any(|m| match m {
                                    crate::ValueUnionMember::Literal(lv) => lv == &val,
                                    crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let Value::Int(n) = &val else { return false };
                                        let Some(v) = n.to_i128() else { return false };
                                        let lo_ok = match lo {
                                            Some(crate::BoundExpr::Const(l)) => v >= *l,
                                            None => true,
                                            _ => false,
                                        };
                                        let hi_ok = match hi {
                                            Some(crate::BoundExpr::Const(h)) => {
                                                if *inclusive {
                                                    v <= *h
                                                } else {
                                                    v < *h
                                                }
                                            }
                                            None => true,
                                            _ => false,
                                        };
                                        lo_ok && hi_ok
                                    }
                                });
                                if !matched {
                                    self.error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: literal {} is not in '{}'",
                                            crate::render(&val),
                                            norm.display(self.hir)
                                        ),
                                    );
                                }
                                continue;
                            }
                            if let Some(actual_ty) = self.types.get(&expr_span)
                                && self.normalize(actual_ty) == norm
                            {
                                continue;
                            }
                            // Integer range/literal union via DBM.
                            if **base == Ty::Int {
                                let mut scratch = env.flow.refinements.dbm.clone();
                                let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                                let subj = LinExpr::Pos {
                                    atom: val_atom,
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
                                                && let Some(lo_lin) = self.bound_expr_to_lin(
                                                    env.dbm_ctx(),
                                                    &mut scratch,
                                                    lo_b,
                                                )
                                                && let Some(p) =
                                                    LinExpr::compare("<=", lo_lin, subj.clone())
                                            {
                                                parts.push(p);
                                            }
                                            if let Some(hi_b) = hi
                                                && let Some(hi_lin) = self.bound_expr_to_lin(
                                                    env.dbm_ctx(),
                                                    &mut scratch,
                                                    hi_b,
                                                )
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
                                if !disj.is_empty() {
                                    let goal = ProofPred::or(disj);
                                    if !scratch.entails(&goal) {
                                        let mut diag = Diagnostic::error(
                                            failure_code,
                                            report_span,
                                            format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                        );
                                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                        self.diagnostics.push(diag);
                                    }
                                    continue;
                                }
                            }
                            self.error(
                                failure_code,
                                report_span,
                                format!(
                                    "{msg_prefix}: value is not statically proved in '{}'",
                                    norm.display(self.hir)
                                ),
                            );
                        }
                        crate::TypeRefinement::SingletonExpr(bound) => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            if let Some(rhs) =
                                self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, bound)
                                && let Some(goal) = LinExpr::compare("==", subj, rhs)
                                && !scratch.entails(&goal)
                            {
                                let mut diag = Diagnostic::error(
                                    failure_code,
                                    report_span,
                                    format!(
                                        "{msg_prefix}: value is not proved equal to '{}'",
                                        norm.display(self.hir)
                                    ),
                                );
                                self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                self.diagnostics.push(diag);
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let expected_pred = match pred {
                                crate::BoolSingletonPred::Has { container, key } => {
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    self.key_expr_to_atom(eval_env.dbm_ctx(), &mut scratch, *key)
                                        .map(|ka| ProofPred::Contains {
                                            container: Atom::Val(container.clone()),
                                            key: ka,
                                            negated: false,
                                        })
                                }
                                crate::BoolSingletonPred::Expr(expr_id) => {
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    self.lower_expr_to_pred(
                                        eval_env.dbm_ctx(),
                                        &mut scratch,
                                        *expr_id,
                                    )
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
                            if let Some(p) = expected_pred
                                && let Some(actual_pred) =
                                    self.lower_expr_to_pred(env.dbm_ctx(), &mut scratch, expr)
                            {
                                let not_p = p.negate();
                                let not_actual = actual_pred.negate();
                                let goal = ProofPred::or(vec![
                                    ProofPred::and(vec![actual_pred, p]),
                                    ProofPred::and(vec![not_actual, not_p]),
                                ]);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            span,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Expr(expr));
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
                                self.verify_proof_obligation_with_scratch_code(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                    super::ProofReport {
                                        report_span,
                                        guard_span: *span,
                                        msg_prefix,
                                        failure_code,
                                    },
                                );
                            }
                        }
                        crate::TypeRefinement::ExprGuard {
                            file,
                            expr: pred_expr,
                            span,
                        } => {
                            let prev_file = std::mem::replace(&mut env.ctx.file, *file);
                            self.verify_expr_predicate(
                                env,
                                *pred_expr,
                                report_span,
                                *span,
                                msg_prefix,
                            );
                            env.ctx.file = prev_file;
                        }
                    }
                }
            }
            Ty::Tuple(expected_items) => {
                if let Expr::Tuple(expr_items) = self.ast(env.ctx.file).expr(expr).value.clone() {
                    for (item_expr, expected_member) in expr_items.iter().zip(expected_items) {
                        if Self::ty_contains_refinement(&expected_member.ty) {
                            let item_span = self.ast(env.ctx.file).expr(*item_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                *item_expr,
                                &expected_member.ty,
                                item_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            Ty::Record(expected_fields, _) => {
                if let Expr::Record { fields, .. } = self.ast(env.ctx.file).expr(expr).value.clone()
                {
                    for field in &fields {
                        if let Some(val_expr) = field.value
                            && let Some(expected_member) = expected_fields.get(&field.name.value)
                            && Self::ty_contains_refinement(&expected_member.ty)
                        {
                            let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                val_expr,
                                &expected_member.ty,
                                val_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn violates_mutable_refinement_invariance(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
    ) -> bool {
        let a = self.normalize(actual);
        let b = self.normalize(expected);
        let a_has = matches!(a, Ty::Refined(..) | Ty::Literal(_));
        let b_has = matches!(b, Ty::Refined(..) | Ty::Literal(_));
        if !a_has && !b_has {
            return false;
        }
        // Passing an unrefined `[]T` to `mut xs: [n]T` where `n` is an implicit 0-quantity index
        // instantiates `n = Len(xs)` without widening any invariant on the caller's array.
        if let (Ty::Array(a_elem), Ty::Refined(b_base, b_refs)) = (&a, &b)
            && let Ty::Array(b_elem) = b_base.as_ref()
            && let [
                crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                },
            ] = b_refs.as_slice()
            && p1 == p2
            && p1.path.is_empty()
            && self.hir.is_erased_index(p1.root)
        {
            return !self.equiv(env, &a_elem.ty, &b_elem.ty);
        }
        // Similarly passing `[5]T` to `mut xs: [n]T` where `n` is an implicit 0-quantity index.
        if let (Ty::Refined(a_base, a_refs), Ty::Refined(b_base, b_refs)) = (&a, &b)
            && let (Ty::Array(a_elem), Ty::Array(b_elem)) = (a_base.as_ref(), b_base.as_ref())
            && a_refs
                .iter()
                .any(|r| matches!(r, crate::TypeRefinement::ArrayLen { .. }))
            && let [
                crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                },
            ] = b_refs.as_slice()
            && p1 == p2
            && p1.path.is_empty()
            && self.hir.is_erased_index(p1.root)
        {
            return !self.equiv(env, &a_elem.ty, &b_elem.ty);
        }
        !self.equiv(env, &a, &b)
    }

    pub(crate) fn caller_expr_to_bound(&self, env: &Env, expr: ExprId) -> Option<crate::BoundExpr> {
        if let Some(c) = self.const_int_in_dbm(env.dbm_ctx(), &env.flow.refinements.dbm, expr) {
            return Some(crate::BoundExpr::Const(c));
        }
        if let Some(p) = self.resolve_place(env, expr) {
            return Some(crate::BoundExpr::Place(p, 0));
        }
        Some(crate::BoundExpr::Expr(env.ctx.file, expr))
    }

    pub(crate) fn extract_implicit_index_bindings(
        &self,
        env: &Env,
        param_ty: &Ty,
        caller_expr: ExprId,
        out: &mut HashMap<DefinitionId, crate::BoundExpr>,
    ) {
        let norm = self.normalize(param_ty);
        let Ty::Refined(base, refs) = norm else {
            return;
        };
        for r in &refs {
            match r {
                crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                } if p1 == p2 && p1.path.is_empty() && self.hir.is_erased_index(p1.root) => {
                    if !out.contains_key(&p1.root) {
                        if let Some(n) = self.literal_collection_len(env, caller_expr) {
                            out.insert(p1.root, crate::BoundExpr::Const(n as i128));
                        } else if let Some(place) = self.resolve_place(env, caller_expr) {
                            out.insert(p1.root, crate::BoundExpr::Len(place, 0));
                        } else if let Some(actual_ty) = self
                            .types
                            .get(&self.ast(env.ctx.file).expr(caller_expr).span)
                            .map(|t| self.normalize(t))
                            && let Ty::Refined(_, a_refs) = actual_ty
                        {
                            for ar in a_refs {
                                if let crate::TypeRefinement::ArrayLen {
                                    lo: Some(lo_b),
                                    hi: Some(hi_b),
                                    inclusive: true,
                                } = ar
                                    && lo_b == hi_b
                                {
                                    out.insert(p1.root, lo_b);
                                    break;
                                }
                            }
                        }
                    }
                }
                crate::TypeRefinement::SingletonExpr(crate::BoundExpr::Place(p, 0))
                    if p.path.is_empty() && self.hir.is_erased_index(p.root) =>
                {
                    if !out.contains_key(&p.root)
                        && let Some(b) = self.caller_expr_to_bound(env, caller_expr)
                    {
                        out.insert(p.root, b);
                    }
                }
                _ => {}
            }
        }
        // Also extract inner dimension index from `[m][n]T` when caller is `[m_c][n_c]T`!
        if let Ty::Array(elem_param) = base.as_ref()
            && let Some(actual_ty) = self
                .types
                .get(&self.ast(env.ctx.file).expr(caller_expr).span)
                .map(|t| self.normalize(t))
            && let Ty::Array(actual_elem) = actual_ty.erased_base()
            && let Ty::Refined(_, inner_param_refs) = self.normalize(&elem_param.ty)
            && let Ty::Refined(_, inner_actual_refs) = self.normalize(&actual_elem.ty)
        {
            for r in &inner_param_refs {
                if let crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                } = r
                    && p1 == p2
                    && p1.path.is_empty()
                    && self.hir.is_erased_index(p1.root)
                    && !out.contains_key(&p1.root)
                {
                    for ar in &inner_actual_refs {
                        if let crate::TypeRefinement::ArrayLen {
                            lo: Some(lo_b),
                            hi: Some(hi_b),
                            inclusive: true,
                        } = ar
                            && lo_b == hi_b
                        {
                            out.insert(p1.root, lo_b.clone());
                            break;
                        }
                    }
                }
            }
        }
    }

    pub(super) fn substitute_bound(
        bound: &crate::BoundExpr,
        subst: &HashMap<DefinitionId, crate::BoundExpr>,
    ) -> crate::BoundExpr {
        match bound {
            crate::BoundExpr::Place(p, off) if p.path.is_empty() => {
                if let Some(repl) = subst.get(&p.root) {
                    match repl {
                        crate::BoundExpr::Const(c) => {
                            crate::BoundExpr::Const(c.saturating_add(*off))
                        }
                        crate::BoundExpr::Place(rp, roff) => {
                            crate::BoundExpr::Place(rp.clone(), roff.saturating_add(*off))
                        }
                        crate::BoundExpr::Len(rp, roff) => {
                            crate::BoundExpr::Len(rp.clone(), roff.saturating_add(*off))
                        }
                        other => other.clone(),
                    }
                } else {
                    bound.clone()
                }
            }
            crate::BoundExpr::Len(p, off) if p.path.is_empty() => {
                if let Some(crate::BoundExpr::Place(rp, 0)) = subst.get(&p.root) {
                    crate::BoundExpr::Len(rp.clone(), *off)
                } else {
                    bound.clone()
                }
            }
            other => other.clone(),
        }
    }

    pub(super) fn substitute_ty_bounds(
        &self,
        ty: &Ty,
        subst: &HashMap<DefinitionId, crate::BoundExpr>,
    ) -> Ty {
        if subst.is_empty() {
            return ty.clone();
        }
        match self.normalize(ty) {
            Ty::Refined(base, refs) => {
                let new_base = self.substitute_ty_bounds(&base, subst);
                let new_refs = refs
                    .into_iter()
                    .map(|r| match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            crate::TypeRefinement::IntRange {
                                lo: lo.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                hi: hi.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                inclusive,
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let subst_fb = |b: &crate::FloatBound| -> crate::FloatBound {
                                match b {
                                    crate::FloatBound::Place(p) => {
                                        if let Some(crate::BoundExpr::Place(caller_p, 0)) =
                                            subst.get(&p.root)
                                        {
                                            let mut merged = caller_p.clone();
                                            merged.path.extend(p.path.iter().cloned());
                                            crate::FloatBound::Place(merged)
                                        } else {
                                            b.clone()
                                        }
                                    }
                                    _ => b.clone(),
                                }
                            };
                            crate::TypeRefinement::FloatRange {
                                lo: lo.as_ref().map(subst_fb),
                                hi: hi.as_ref().map(subst_fb),
                                inclusive,
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            crate::TypeRefinement::ArrayLen {
                                lo: lo.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                hi: hi.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                inclusive,
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            crate::TypeRefinement::SingletonExpr(Self::substitute_bound(&b, subst))
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            crate::TypeRefinement::ValueUnion(
                                members
                                    .into_iter()
                                    .map(|m| match m {
                                        crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                            crate::ValueUnionMember::IntRange {
                                                lo: lo
                                                    .as_ref()
                                                    .map(|b| Self::substitute_bound(b, subst)),
                                                hi: hi
                                                    .as_ref()
                                                    .map(|b| Self::substitute_bound(b, subst)),
                                                inclusive,
                                            }
                                        }
                                        other => other,
                                    })
                                    .collect(),
                            )
                        }
                        other => other,
                    })
                    .collect();
                Ty::Refined(Box::new(new_base), new_refs)
            }
            other => other,
        }
    }

    pub(super) fn bound_expr_to_return_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        bound: &crate::BoundExpr,
    ) -> Option<LinExpr<ReturnAtom>> {
        let lin = self.bound_expr_to_lin(env.dbm_ctx(), dbm, bound)?;
        Some(match lin {
            LinExpr::Const(c) => LinExpr::Const(c),
            LinExpr::Pos { atom, offset } => LinExpr::Pos {
                atom: ReturnAtom::Caller(atom),
                offset,
            },
            LinExpr::Neg { atom, offset } => LinExpr::Neg {
                atom: ReturnAtom::Caller(atom),
                offset,
            },
            LinExpr::Diff { pos, neg, offset } => LinExpr::Diff {
                pos: ReturnAtom::Caller(pos),
                neg: ReturnAtom::Caller(neg),
                offset,
            },
            LinExpr::General { terms, offset } => LinExpr::General {
                terms: terms
                    .into_iter()
                    .map(|(a, k)| (ReturnAtom::Caller(a), k))
                    .collect(),
                offset,
            },
        })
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
                    LinExpr::compare(&op.value, l, r)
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
                    && let Expr::Path(arg_path) = &ast.expr(*arg).value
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
                let id = self.resolve(path.span)?;
                if let Some(b) = bound_subst.get(&id) {
                    return self.bound_expr_to_lin(env.dbm_ctx(), dbm, b);
                }
                if let Some(&caller_e) = formal_to_caller.get(&id) {
                    let a = self.expr_to_atom(env.dbm_ctx(), dbm, caller_e);
                    return Some(LinExpr::Pos { atom: a, offset: 0 });
                }
                None
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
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
                if op.value == "+" {
                    LinExpr::add(l, r)
                } else {
                    LinExpr::sub(l, r)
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

    pub(super) fn collect_return_ty_call_proofs(
        &mut self,
        env: &mut Env,
        _def_file: FileId,
        ret_ty: &Ty,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, crate::BoundExpr>,
        out: &mut Vec<CallReturnProof>,
    ) {
        let subst_ret = self.substitute_ty_bounds(ret_ty, bound_subst);
        match &subst_ret {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    out.push(CallReturnProof {
                        pred: ProofPred::diff_eq(Some(ReturnAtom::SubjectVal(Vec::new())), None, c),
                        is_payload: false,
                    });
                }
            }
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Refined(..) | Ty::Literal(_)) {
                    self.collect_return_ty_call_proofs(
                        env,
                        _def_file,
                        base,
                        formal_to_caller,
                        bound_subst,
                        out,
                    );
                }
                let subj_val = LinExpr::Pos {
                    atom: ReturnAtom::SubjectVal(Vec::new()),
                    offset: 0,
                };
                let subj_len = LinExpr::Pos {
                    atom: ReturnAtom::SubjectLen(Vec::new()),
                    offset: 0,
                };
                let mut scratch = env.flow.refinements.dbm.clone();
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_val.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_val.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload: false,
                                });
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            let fb_to_ret = |fb: &crate::FloatBound| -> Option<ReturnAtom> {
                                match fb {
                                    crate::FloatBound::Const(bits) => Some(ReturnAtom::Caller(
                                        Atom::KeyConst(KeyConst::F64(*bits)),
                                    )),
                                    crate::FloatBound::Place(p) => {
                                        Some(ReturnAtom::Caller(Atom::Val(p.clone())))
                                    }
                                    crate::FloatBound::Expr(file, expr) => {
                                        self.eval_const_f64_bound(*file, *expr).map(|v| {
                                            ReturnAtom::Caller(Atom::KeyConst(KeyConst::F64(
                                                v.to_bits(),
                                            )))
                                        })
                                    }
                                }
                            };
                            if let Some(lo_b) = lo
                                && let Some(rhs) = fb_to_ret(lo_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    constraint: crate::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = fb_to_ret(hi_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    constraint: if *inclusive {
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload: false,
                                });
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_len.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_len.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload: false,
                                });
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(bound) => {
                            if let Some(rhs) =
                                self.bound_expr_to_return_lin(env, &mut scratch, bound)
                                && let Some(p) = LinExpr::compare("==", subj_val.clone(), rhs)
                            {
                                out.push(CallReturnProof {
                                    pred: p,
                                    is_payload: false,
                                });
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => {
                            let caller_pred: Option<ProofPred<Atom>> = match pred {
                                crate::BoolSingletonPred::Has { container, key } => {
                                    formal_to_caller.get(&container.root).and_then(|&ce| {
                                        let cplace = self.resolve_place(env, ce)?;
                                        let key_ref = self.resolve_callee_guard_arg_for_return(
                                            env,
                                            *file,
                                            *key,
                                            formal_to_caller,
                                        )?;
                                        let key_atom = match key_ref {
                                            CallerArgRef::Place(kp) => Atom::Val(kp),
                                            CallerArgRef::KeyConst(kc) => Atom::KeyConst(kc),
                                            CallerArgRef::Const(c) => {
                                                Atom::KeyConst(KeyConst::Int(c))
                                            }
                                            _ => return None,
                                        };
                                        Some(ProofPred::Contains {
                                            container: Atom::Val(cplace),
                                            key: key_atom,
                                            negated: false,
                                        })
                                    })
                                }
                                crate::BoolSingletonPred::Expr(expr_id) => {
                                    let mut scratch = env.flow.refinements.dbm.clone();
                                    self.lower_callee_expr_pred(
                                        env,
                                        &mut scratch,
                                        *file,
                                        *expr_id,
                                        formal_to_caller,
                                        bound_subst,
                                    )
                                }
                                crate::BoolSingletonPred::Named { tf_id, value_args } => {
                                    let mut arg_vals = Vec::with_capacity(value_args.len());
                                    let mut ok = true;
                                    for opt in value_args {
                                        if let Some(e) = opt {
                                            if let Some(v) = self.eval_callee_guard_arg(
                                                env,
                                                *file,
                                                *e,
                                                formal_to_caller,
                                            ) {
                                                arg_vals.push(v);
                                            } else {
                                                ok = false;
                                                break;
                                            }
                                        } else {
                                            arg_vals.push(ProofArgVal::Const(0));
                                        }
                                    }
                                    if ok {
                                        let mut scratch = env.flow.refinements.dbm.clone();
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
                            if let Some(p) = caller_pred
                                && let Some(rp) =
                                    p.map_atoms(&mut |a| Some(ReturnAtom::Caller(a.clone())))
                            {
                                let subj_true = ProofPred::Bool {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    negated: false,
                                };
                                let subj_false = ProofPred::Bool {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    negated: true,
                                };
                                let iff = ProofPred::or(vec![
                                    ProofPred::and(vec![subj_true, rp.clone()]),
                                    ProofPred::and(vec![subj_false, rp.negate()]),
                                ]);
                                out.push(CallReturnProof {
                                    pred: iff,
                                    is_payload: false,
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

    pub(super) fn export_bound_to_lin(
        bound: &crate::BoundExpr,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<LinExpr<ProofAtom>> {
        match bound {
            crate::BoundExpr::Const(c) => Some(LinExpr::Const(*c)),
            crate::BoundExpr::Place(p, off) => {
                let TfLocal::Place(pp) = locals.get(&p.root)? else {
                    return None;
                };
                let mut full = pp.clone();
                full.path.extend(p.path.iter().cloned());
                Some(LinExpr::Pos {
                    atom: ProofAtom::Val(full),
                    offset: *off,
                })
            }
            crate::BoundExpr::Len(p, off) => {
                let TfLocal::Place(pp) = locals.get(&p.root)? else {
                    return None;
                };
                let mut full = pp.clone();
                full.path.extend(p.path.iter().cloned());
                Some(LinExpr::Pos {
                    atom: ProofAtom::Len(full),
                    offset: *off,
                })
            }
            _ => None,
        }
    }

    pub(crate) fn export_ty_refinements(
        &self,
        ty: &Ty,
        subject: &ProofPlace,
        locals: &HashMap<DefinitionId, TfLocal>,
        is_payload: bool,
        out: &mut Vec<ExportProof>,
    ) {
        match self.normalize(ty) {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    out.push(ExportProof {
                        pred: Some(ProofPred::diff_eq(
                            Some(ProofAtom::Val(subject.clone())),
                            None,
                            c,
                        )),
                        fallback: String::new(),
                        is_payload,
                    });
                }
            }
            Ty::Literal(v) => {
                out.push(ExportProof {
                    pred: None,
                    fallback: format!("lit:{}", crate::render_shape(&v)),
                    is_payload,
                });
            }
            Ty::Refined(base, refs) => {
                self.export_ty_refinements(&base, subject, locals, is_payload, out);
                let subj_val = LinExpr::Pos {
                    atom: ProofAtom::Val(subject.clone()),
                    offset: 0,
                };
                let subj_len = LinExpr::Pos {
                    atom: ProofAtom::Len(subject.clone()),
                    offset: 0,
                };
                for r in &refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = Self::export_bound_to_lin(lo_b, locals)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_val.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = Self::export_bound_to_lin(hi_b, locals)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_val.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::and(parts)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            let fb_to_proof = |fb: &crate::FloatBound| -> Option<ProofAtom> {
                                match fb {
                                    crate::FloatBound::Const(bits) => {
                                        Some(ProofAtom::Const(KeyConst::F64(*bits)))
                                    }
                                    crate::FloatBound::Place(p) => {
                                        let (TfLocal::Place(pp) | TfLocal::FloatPlace(pp)) =
                                            locals.get(&p.root)?
                                        else {
                                            return None;
                                        };
                                        let mut merged = pp.clone();
                                        merged.path.extend(p.path.iter().cloned());
                                        Some(ProofAtom::Val(merged))
                                    }
                                    crate::FloatBound::Expr(file, expr) => self
                                        .eval_const_f64_bound(*file, *expr)
                                        .map(|v| ProofAtom::Const(KeyConst::F64(v.to_bits()))),
                                }
                            };
                            if let Some(lo_b) = lo
                                && let Some(rhs) = fb_to_proof(lo_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ProofAtom::Val(subject.clone()),
                                    constraint: crate::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = fb_to_proof(hi_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ProofAtom::Val(subject.clone()),
                                    constraint: if *inclusive {
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !parts.is_empty() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::and(parts)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = Self::export_bound_to_lin(lo_b, locals)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_len.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = Self::export_bound_to_lin(hi_b, locals)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_len.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::and(parts)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            if let Some(rhs) = Self::export_bound_to_lin(b, locals)
                                && let Some(p) = LinExpr::compare("==", subj_val.clone(), rhs)
                            {
                                out.push(ExportProof {
                                    pred: Some(p),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let mut disj = Vec::new();
                            for m in members {
                                match m {
                                    crate::ValueUnionMember::Literal(Value::Int(n)) => {
                                        if let Some(c) = n.to_i128()
                                            && let Some(p) = LinExpr::compare(
                                                "==",
                                                subj_val.clone(),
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
                                                Self::export_bound_to_lin(lo_b, locals)
                                            && let Some(p) =
                                                LinExpr::compare("<=", lo_lin, subj_val.clone())
                                        {
                                            parts.push(p);
                                        }
                                        if let Some(hi_b) = hi
                                            && let Some(hi_lin) =
                                                Self::export_bound_to_lin(hi_b, locals)
                                            && let Some(p) = LinExpr::compare(
                                                if *inclusive { "<=" } else { "<" },
                                                subj_val.clone(),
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
                                out.push(ExportProof {
                                    pred: Some(ProofPred::or(disj)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            } else {
                                out.push(ExportProof {
                                    pred: None,
                                    fallback: format!("union:{}", ty.display(self.hir)),
                                    is_payload,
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

    pub(super) fn is_unstable_live_binding(&self, id: DefinitionId) -> bool {
        if !self.locals.live.contains(&id) {
            return false;
        }
        if self.locals.shared_live.contains(&id) {
            return true;
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return true;
        };
        match &self.ast(def.name.span.file).stmt(stmt).value.kind {
            StmtKind::Binding(binding) => {
                binding.storage.variable
                    || matches!(
                        binding.storage.mode,
                        syntax::Mode::Mut | syntax::Mode::Shared
                    )
            }
            StmtKind::Function(fun) => fun.signature.params.iter().any(|p| {
                p.name.as_ref().is_some_and(|n| n.span == def.name.span)
                    && matches!(p.mode, syntax::Mode::Mut | syntax::Mode::Shared)
            }),
            _ => false,
        }
    }

    pub(crate) fn check_stable_refinements(&mut self, ty: &Ty, span: Span) {
        let mut unstable = None;
        let check_bound = |b: &crate::BoundExpr| -> Option<DefinitionId> {
            match b {
                crate::BoundExpr::Place(p, _) | crate::BoundExpr::Len(p, _)
                    if self.is_unstable_live_binding(p.root) =>
                {
                    Some(p.root)
                }
                _ => None,
            }
        };
        crate::check::transform(&self.normalize(ty), &mut |part| {
            if unstable.is_some() {
                return None;
            }
            if let Ty::Refined(_, refs) = part {
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, .. }
                        | crate::TypeRefinement::ArrayLen { lo, hi, .. } => {
                            if let Some(b) = lo {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                            if let Some(b) = hi {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, .. } => {
                            for b in [lo, hi].into_iter().flatten() {
                                if let crate::FloatBound::Place(p) = b
                                    && self.is_unstable_live_binding(p.root)
                                {
                                    unstable = unstable.or(Some(p.root));
                                }
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            unstable = unstable.or_else(|| check_bound(b));
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            for m in members {
                                if let crate::ValueUnionMember::IntRange { lo, hi, .. } = m {
                                    if let Some(b) = lo {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                    if let Some(b) = hi {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                }
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => match pred {
                            crate::BoolSingletonPred::Has { container, key } => {
                                if self.is_unstable_live_binding(container.root) {
                                    unstable = unstable.or(Some(container.root));
                                }
                                let key_span = self.ast(*file).expr(*key).span;
                                for (_, def_id) in self.hir.references_within(key_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            crate::BoolSingletonPred::Expr(expr_id) => {
                                let expr_span = self.ast(*file).expr(*expr_id).span;
                                for (_, def_id) in self.hir.references_within(expr_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            crate::BoolSingletonPred::Named { value_args, .. } => {
                                for opt in value_args {
                                    if let Some(ProofAstArg::Expr(e)) = opt {
                                        let expr_span = self.ast(*file).expr(*e).span;
                                        for (_, def_id) in self.hir.references_within(expr_span) {
                                            if self.is_unstable_live_binding(def_id) {
                                                unstable = unstable.or(Some(def_id));
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        crate::TypeRefinement::NamedGuard {
                            file, value_args, ..
                        } => {
                            for opt in value_args {
                                if let Some(ProofAstArg::Expr(e)) = opt {
                                    let expr_span = self.ast(*file).expr(*e).span;
                                    for (_, def_id) in self.hir.references_within(expr_span) {
                                        if self.is_unstable_live_binding(def_id) {
                                            unstable = unstable.or(Some(def_id));
                                        }
                                    }
                                }
                            }
                        }
                        crate::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let expr_span = self.ast(*file).expr(*expr).span;
                            for (_, def_id) in self.hir.references_within(expr_span) {
                                if self.is_unstable_live_binding(def_id) {
                                    unstable = unstable.or(Some(def_id));
                                }
                            }
                        }
                    }
                }
            }
            None
        });
        if let Some(id) = unstable {
            let name = &self.hir.definition(id).name.value;
            self.error(
                Code::E0363,
                span,
                format!(
                    "dependent type cannot reference non-stable live/mutable binding '{name}'; snapshot into an immutable 'let' binding first"
                ),
            );
        }
    }
}
