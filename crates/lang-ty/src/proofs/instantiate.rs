use std::collections::HashMap;

use lang_hir::Intrinsic;
use lang_syntax::syntax::{Expr, ExprId};

use crate::{
    check::{Checker, Env},
    solver::{Atom, Dbm, KeyConst, PathStep, Place, ProofAtom, ProofPlace, ProofPred},
};

use super::ProofArgVal;

impl Checker<'_> {
    pub(crate) fn instantiate_proof_pred(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        pred: &ProofPred<ProofAtom>,
        arg_vals: &[ProofArgVal],
    ) -> Option<ProofPred<Atom>> {
        let mut cache: HashMap<ProofAtom, Atom> = HashMap::new();
        self.instantiate_proof_pred_rec(env, dbm, pred, arg_vals, &mut cache)
    }

    pub(super) fn instantiate_proof_pred_rec(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        pred: &ProofPred<ProofAtom>,
        arg_vals: &[ProofArgVal],
        cache: &mut HashMap<ProofAtom, Atom>,
    ) -> Option<ProofPred<Atom>> {
        Some(match pred {
            ProofPred::True => ProofPred::True,
            ProofPred::False => ProofPred::False,
            ProofPred::DiffLe { lhs, rhs, bound } => ProofPred::diff_le(
                match lhs {
                    Some(a) => Some(self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?),
                    None => None,
                },
                match rhs {
                    Some(b) => Some(self.resolve_cached_proof_atom(env, dbm, b, arg_vals, cache)?),
                    None => None,
                },
                *bound,
            ),
            ProofPred::DiffNe { lhs, rhs, offset } => ProofPred::diff_ne(
                match lhs {
                    Some(a) => Some(self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?),
                    None => None,
                },
                match rhs {
                    Some(b) => Some(self.resolve_cached_proof_atom(env, dbm, b, arg_vals, cache)?),
                    None => None,
                },
                *offset,
            ),
            ProofPred::DiffEq3 {
                target,
                hi,
                lo,
                bonus,
                negated,
            } => ProofPred::DiffEq3 {
                target: self.resolve_cached_proof_atom(env, dbm, target, arg_vals, cache)?,
                hi: self.resolve_cached_proof_atom(env, dbm, hi, arg_vals, cache)?,
                lo: self.resolve_cached_proof_atom(env, dbm, lo, arg_vals, cache)?,
                bonus: *bonus,
                negated: *negated,
            },
            ProofPred::Contains {
                container,
                key,
                negated,
            } => ProofPred::Contains {
                container: self.resolve_proof_membership_atom(env, dbm, container, arg_vals)?,
                key: self.resolve_proof_membership_atom(env, dbm, key, arg_vals)?,
                negated: *negated,
            },
            ProofPred::IsTag {
                target,
                tag,
                negated,
            } => ProofPred::IsTag {
                target: self.resolve_proof_membership_atom(env, dbm, target, arg_vals)?,
                tag: *tag,
                negated: *negated,
            },
            ProofPred::Aligned {
                atom,
                mask,
                negated,
            } => ProofPred::Aligned {
                atom: self.resolve_cached_proof_atom(env, dbm, atom, arg_vals, cache)?,
                mask: *mask,
                negated: *negated,
            },
            ProofPred::Forall {
                container,
                lo,
                hi,
                pred,
            } => {
                let predicate = self.instantiate_proof_pred_rec(env, dbm, pred, arg_vals, cache)?;
                // An array literal has no addressable place. Check its elements
                // individually rather than losing the obligation on a fresh atom.
                if let ProofAtom::Val(place) = container
                    && place.path.is_empty()
                    && !place.is_entry
                    && matches!(lo, ProofAtom::Const(KeyConst::Int(0)))
                    && matches!(hi, ProofAtom::Len(p) if p == place)
                    && let Some(ProofArgVal::Expr(input)) = arg_vals.get(place.param_idx)
                {
                    let input = self.ast(env.ctx.file).expr(*input);
                    let source = match &input.value {
                        Expr::Path(path)
                            if let Some(id) = self.resolve(path.span)
                                && !self.locals.live.contains(&id)
                                && self.hir.definition(id).name.span.file == env.ctx.file
                                && let Some(&expr) =
                                    self.proof_scratch.structural_literals.get(&id) =>
                        {
                            &self.ast(env.ctx.file).expr(expr).value
                        }
                        other => other,
                    };
                    if let Expr::Array(items) = source {
                        let mut obligations = Vec::with_capacity(items.len());
                        for &item in items {
                            // The expression has already run. A later element
                            // or argument may have changed a live binding. Only
                            // use the bounds recorded at the original read.
                            let value = dbm.fresh_temp();
                            let item_span = self.ast(env.ctx.file).expr(item).span;
                            if self
                                .hir
                                .references_within(item_span)
                                .any(|(_, id)| self.locals.live.contains(&id))
                            {
                                self.seed_expr_ty_refinements_on_atom(
                                    env.dbm_ctx(),
                                    dbm,
                                    &value,
                                    item,
                                );
                            } else {
                                self.constrain_expr(env.dbm_ctx(), dbm, &value, item);
                            }
                            obligations.push(Dbm::substitute_quant_pred(&predicate, &value, None)?);
                        }
                        return Some(ProofPred::and(obligations));
                    }
                    // An arbitrary element of a refined array may already
                    // entail the predicate. Its bounds belong to this check only.
                    if let Some(ty) = self.types.get(&input.span)
                        && let crate::Ty::Array(elem) = ty.base_ty()
                        && matches!(elem.ty, crate::Ty::Refined(..) | crate::Ty::Literal(_))
                    {
                        let mut local = dbm.clone();
                        let value = local.fresh_temp();
                        self.constrain_atom_from_ty(env.dbm_ctx(), &mut local, &value, &elem.ty);
                        let instance = Dbm::substitute_quant_pred(&predicate, &value, None)?;
                        if local.entails_mut(&instance) {
                            return Some(ProofPred::True);
                        }
                    }
                }
                ProofPred::Forall {
                    container: self
                        .resolve_proof_membership_atom(env, dbm, container, arg_vals)
                        .unwrap_or_else(|| dbm.fresh_temp()),
                    lo: match lo {
                        ProofAtom::Const(KeyConst::Int(0)) => Atom::Zero,
                        other => {
                            self.resolve_cached_proof_atom(env, dbm, other, arg_vals, cache)?
                        }
                    },
                    hi: match hi {
                        ProofAtom::Const(KeyConst::Int(0)) => Atom::Zero,
                        other => {
                            self.resolve_cached_proof_atom(env, dbm, other, arg_vals, cache)?
                        }
                    },
                    pred: Box::new(predicate),
                }
            }
            ProofPred::Bool { atom, negated } => {
                let p = self.resolve_proof_bool_pred(env, dbm, atom, arg_vals)?;
                if *negated { p.negate() } else { p }
            }
            ProofPred::LinLe { terms, bound } => {
                let mut resolved = Vec::with_capacity(terms.len());
                for (a, c) in terms {
                    resolved.push((
                        self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?,
                        *c,
                    ));
                }
                ProofPred::lin_le(resolved, *bound)
            }
            ProofPred::MulLe { a, b, rhs, negated } => ProofPred::MulLe {
                a: self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?,
                b: self.resolve_cached_proof_atom(env, dbm, b, arg_vals, cache)?,
                rhs: self.resolve_cached_proof_atom(env, dbm, rhs, arg_vals, cache)?,
                negated: *negated,
            },
            ProofPred::MulEq {
                factors,
                rhs,
                negated,
            } => {
                let mut resolved = Vec::with_capacity(factors.len());
                for f in factors {
                    resolved.push(self.resolve_cached_proof_atom(env, dbm, f, arg_vals, cache)?);
                }
                ProofPred::MulEq {
                    factors: resolved,
                    rhs: self.resolve_cached_proof_atom(env, dbm, rhs, arg_vals, cache)?,
                    negated: *negated,
                }
            }
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => ProofPred::FloatBound {
                atom: self.resolve_cached_proof_atom(env, dbm, atom, arg_vals, cache)?,
                constraint: *constraint,
                rhs: match rhs {
                    Some(r) => Some(self.resolve_cached_proof_atom(env, dbm, r, arg_vals, cache)?),
                    None => None,
                },
                negated: *negated,
            },
            ProofPred::And(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.instantiate_proof_pred_rec(env, dbm, p, arg_vals, cache)?);
                }
                ProofPred::and(out)
            }
            ProofPred::Or(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.instantiate_proof_pred_rec(env, dbm, p, arg_vals, cache)?);
                }
                ProofPred::or(out)
            }
        })
    }

    pub(super) fn resolve_cached_proof_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
        cache: &mut HashMap<ProofAtom, Atom>,
    ) -> Option<Atom> {
        if let Some(a) = cache.get(pa) {
            return Some(a.clone());
        }
        let atom = match pa {
            ProofAtom::Val(pp) => self.resolve_proof_val_atom(env, dbm, pp, arg_vals)?,
            ProofAtom::Len(pp) => self.resolve_proof_len_atom(env, dbm, pp, arg_vals)?,
            ProofAtom::Const(KeyConst::Int(c)) => {
                let t = dbm.fresh_temp();
                dbm.add_eq(t.clone(), Atom::Zero, *c);
                t
            }
            ProofAtom::Const(kc) => Atom::KeyConst(kc.clone()),
            ProofAtom::QuantElem => Atom::QuantElem,
            ProofAtom::QuantIdx => Atom::QuantIdx,
        };
        cache.insert(pa.clone(), atom.clone());
        Some(atom)
    }

    pub(super) fn resolve_proof_bool_pred(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
    ) -> Option<ProofPred<Atom>> {
        match pa {
            ProofAtom::Const(KeyConst::Bool(b)) => Some(if *b {
                ProofPred::True
            } else {
                ProofPred::False
            }),
            ProofAtom::QuantElem => Some(ProofPred::Bool {
                atom: Atom::QuantElem,
                negated: false,
            }),
            ProofAtom::QuantIdx => Some(ProofPred::Bool {
                atom: Atom::QuantIdx,
                negated: false,
            }),
            ProofAtom::Val(pp) => {
                let arg = arg_vals.get(pp.param_idx)?;
                match arg {
                    ProofArgVal::KeyConst(KeyConst::Bool(b)) if pp.path.is_empty() => Some(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    }),
                    ProofArgVal::Atom(a) if pp.path.is_empty() => Some(ProofPred::Bool {
                        atom: a.clone(),
                        negated: false,
                    }),
                    ProofArgVal::Place(base) => {
                        if base.path.is_empty()
                            && pp.path.is_empty()
                            && base.root != lang_hir::DefinitionId::SYNTHETIC
                            && self.hir.definition(base.root).kind
                                == lang_hir::DefinitionKind::Constant
                            && let Some(crate::Value::Bool(b)) =
                                self.static_constant_value(base.root)
                        {
                            return Some(if *b {
                                ProofPred::True
                            } else {
                                ProofPred::False
                            });
                        }
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().copied());
                        Some(ProofPred::Bool {
                            atom: Atom::Val(p),
                            negated: false,
                        })
                    }
                    ProofArgVal::Expr(e) => {
                        if pp.path.is_empty() {
                            return self.lower_expr_to_pred(env, dbm, *e);
                        }
                        if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                            return Some(ProofPred::Bool {
                                atom: Atom::Val(p),
                                negated: false,
                            });
                        }
                        let projected = self.project_expr_path(env, *e, &pp.path)?;
                        self.lower_expr_to_pred(env, dbm, projected)
                    }
                    ProofArgVal::TupleExprs(items) => {
                        let (PathStep::Tuple(idx), rest) = pp.path.split_first()? else {
                            return None;
                        };
                        let item = *items.get(*idx)?;
                        if rest.is_empty() {
                            return self.lower_expr_to_pred(env, dbm, item);
                        }
                        if let Some(p) = self.project_expr_to_place(env, item, rest) {
                            return Some(ProofPred::Bool {
                                atom: Atom::Val(p),
                                negated: false,
                            });
                        }
                        let projected = self.project_expr_path(env, item, rest)?;
                        self.lower_expr_to_pred(env, dbm, projected)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn resolve_proof_membership_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        match pa {
            ProofAtom::Const(kc) => Some(Atom::KeyConst(kc.clone())),
            ProofAtom::QuantElem => Some(Atom::QuantElem),
            ProofAtom::QuantIdx => Some(Atom::QuantIdx),
            ProofAtom::Len(pp) => self.resolve_proof_len_atom(env, dbm, pp, arg_vals),
            ProofAtom::Val(pp) => {
                let arg = arg_vals.get(pp.param_idx)?;
                match arg {
                    ProofArgVal::Const(c) if pp.path.is_empty() => {
                        Some(Atom::KeyConst(KeyConst::Int(*c)))
                    }
                    ProofArgVal::KeyConst(kc) if pp.path.is_empty() => {
                        Some(Atom::KeyConst(kc.clone()))
                    }
                    ProofArgVal::Atom(a) if pp.path.is_empty() => Some(a.clone()),
                    ProofArgVal::Place(base) => {
                        if base.path.is_empty()
                            && pp.path.is_empty()
                            && base.root != lang_hir::DefinitionId::SYNTHETIC
                            && self.hir.definition(base.root).kind
                                == lang_hir::DefinitionKind::Constant
                            && let Some(val) = self.static_constant_value(base.root)
                        {
                            match val {
                                crate::Value::Int(n) => {
                                    if let Some(c) = num_traits::ToPrimitive::to_i128(n) {
                                        return Some(Atom::KeyConst(KeyConst::Int(c)));
                                    }
                                }
                                crate::Value::Bool(b) => {
                                    return Some(Atom::KeyConst(KeyConst::Bool(*b)));
                                }
                                crate::Value::Str(s) => {
                                    return Some(Atom::KeyConst(KeyConst::Str(s.as_str().into())));
                                }
                                crate::Value::F64(f) => {
                                    return Some(Atom::KeyConst(KeyConst::F64(*f)));
                                }
                                _ => {}
                            }
                        }
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().copied());
                        Some(Atom::Val(p))
                    }
                    ProofArgVal::Expr(e) => {
                        if pp.path.is_empty()
                            && let Expr::Raw { base, safe: false } =
                                &self.ast(env.ctx.file).expr(*e).value
                            && let Some(p) = self.resolve_place(env, *base)
                        {
                            return Some(Atom::Val(p));
                        }
                        if pp.path.is_empty()
                            && let Expr::Call { callee, args } =
                                &self.ast(env.ctx.file).expr(*e).value
                            && let Expr::Path(path) = &self.ast(env.ctx.file).expr(*callee).value
                            && let Some(id) = self.resolve(path.span)
                            && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                            && let [arg] = args.as_slice()
                            && let Some(p) = self.resolve_place(env, arg.value)
                        {
                            return Some(Atom::Val(p));
                        }
                        if pp.path.is_empty()
                            && let Some(tag) = self.expr_sum_tag(env.ctx.file, *e)
                        {
                            let t = dbm.fresh_temp();
                            dbm.add_is_tag(t.clone(), tag);
                            return Some(t);
                        }
                        if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                            return Some(Atom::Val(p));
                        }
                        let projected = self.project_expr_path(env, *e, &pp.path)?;
                        self.key_expr_to_atom(env.dbm_ctx(), dbm, projected)
                    }
                    ProofArgVal::TupleExprs(items) => {
                        let (PathStep::Tuple(idx), rest) = pp.path.split_first()? else {
                            return None;
                        };
                        let item = *items.get(*idx)?;
                        if let Some(p) = self.project_expr_to_place(env, item, rest) {
                            return Some(Atom::Val(p));
                        }
                        let projected = self.project_expr_path(env, item, rest)?;
                        self.key_expr_to_atom(env.dbm_ctx(), dbm, projected)
                    }
                    _ => None,
                }
            }
        }
    }

    pub(super) fn resolve_proof_val_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pp: &ProofPlace,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        let arg = arg_vals.get(pp.param_idx)?;
        match arg {
            ProofArgVal::Len(e) if pp.path.is_empty() => {
                let length = ProofPlace {
                    param_idx: 0,
                    ..pp.clone()
                };
                self.resolve_proof_len_atom(env, dbm, &length, &[ProofArgVal::Expr(*e)])
            }
            ProofArgVal::Const(0) if pp.path.is_empty() => Some(Atom::Zero),
            ProofArgVal::Const(c) if pp.path.is_empty() => {
                let t = dbm.fresh_temp();
                dbm.add_eq(t.clone(), Atom::Zero, *c);
                Some(t)
            }
            ProofArgVal::Atom(a) if pp.path.is_empty() => {
                dbm.ensure_atom(a.clone());
                Some(a.clone())
            }
            ProofArgVal::Place(base) => {
                if base.path.is_empty()
                    && pp.path.is_empty()
                    && base.root != lang_hir::DefinitionId::SYNTHETIC
                    && self.hir.definition(base.root).kind == lang_hir::DefinitionKind::Constant
                    && let Some(crate::Value::Int(n)) = self.static_constant_value(base.root)
                    && let Some(c) = num_traits::ToPrimitive::to_i128(n)
                {
                    if c == 0 {
                        return Some(Atom::Zero);
                    }
                    let t = dbm.fresh_temp();
                    dbm.add_eq(t.clone(), Atom::Zero, c);
                    return Some(t);
                }
                let mut p = base.clone();
                p.path.extend(pp.path.iter().copied());
                let atom = if pp.is_entry {
                    Atom::EntryVal(p)
                } else {
                    Atom::Val(p)
                };
                dbm.ensure_atom(atom.clone());
                Some(atom)
            }
            ProofArgVal::Expr(e) => {
                if pp.path.is_empty()
                    && let Some((_, Intrinsic::ProofLen, val_args)) =
                        self.erased_type_fn_call(env.ctx.file, *e)
                    && let [arg] = val_args.as_slice()
                    && let Some(p) = self.resolve_place(env, *arg)
                {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                if pp.path.is_empty()
                    && let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(*e).value
                    && let Ok(crate::Value::Int(n)) = crate::literal(lit)
                    && n == 0.into()
                {
                    return Some(Atom::Zero);
                }
                if pp.path.is_empty()
                    && let Some((_, Intrinsic::Pre, val_args)) =
                        self.erased_type_fn_call(env.ctx.file, *e)
                    && let [arg] = val_args.as_slice()
                    && let Some(p) = self.resolve_place(env, *arg)
                {
                    dbm.ensure_atom(Atom::EntryVal(p.clone()));
                    return Some(Atom::EntryVal(p));
                }
                if pp.path.is_empty()
                    && let Expr::Call { callee, args } = &self.ast(env.ctx.file).expr(*e).value
                    && let Expr::Path(path) = &self.ast(env.ctx.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.resolve_place(env, arg.value)
                {
                    dbm.ensure_atom(Atom::EntryVal(p.clone()));
                    return Some(Atom::EntryVal(p));
                }
                if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                    if p.path.is_empty()
                        && pp.path.is_empty()
                        && !pp.is_entry
                        && p.root != lang_hir::DefinitionId::SYNTHETIC
                        && self.hir.definition(p.root).kind == lang_hir::DefinitionKind::Constant
                        && let Some(crate::Value::Int(n)) = self.static_constant_value(p.root)
                        && let Some(c) = num_traits::ToPrimitive::to_i128(n)
                    {
                        if c == 0 {
                            return Some(Atom::Zero);
                        }
                        let t = dbm.fresh_temp();
                        dbm.add_eq(t.clone(), Atom::Zero, c);
                        return Some(t);
                    }
                    let atom = if pp.is_entry {
                        Atom::EntryVal(p)
                    } else {
                        Atom::Val(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    if pp.path.is_empty() && !pp.is_entry {
                        self.seed_expr_ty_refinements_on_atom(env.dbm_ctx(), dbm, &atom, *e);
                    }
                    return Some(atom);
                }
                let projected = self.project_expr_path(env, *e, &pp.path)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    let atom = if pp.is_entry {
                        Atom::EntryVal(p)
                    } else {
                        Atom::Val(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    if !pp.is_entry {
                        self.seed_expr_ty_refinements_on_atom(env.dbm_ctx(), dbm, &atom, projected);
                    }
                    return Some(atom);
                }
                let t = dbm.fresh_temp();
                self.constrain_expr(env.dbm_ctx(), dbm, &t, projected);
                self.seed_expr_ty_refinements_on_atom(env.dbm_ctx(), dbm, &t, projected);
                Some(t)
            }
            ProofArgVal::TupleExprs(items) => {
                let (PathStep::Tuple(idx), rest) = pp.path.split_first()? else {
                    return None;
                };
                let item = *items.get(*idx)?;
                if let Some(p) = self.project_expr_to_place(env, item, rest) {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(Atom::Val(p));
                }
                let projected = self.project_expr_path(env, item, rest)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(Atom::Val(p));
                }
                let t = dbm.fresh_temp();
                self.constrain_expr(env.dbm_ctx(), dbm, &t, projected);
                Some(t)
            }
            _ => None,
        }
    }

    pub(super) fn resolve_proof_len_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pp: &ProofPlace,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        let arg = arg_vals.get(pp.param_idx)?;
        match arg {
            ProofArgVal::LenAtom(a) | ProofArgVal::Atom(a) if pp.path.is_empty() => {
                dbm.ensure_atom(a.clone());
                Some(a.clone())
            }
            ProofArgVal::Place(base) => {
                let mut p = base.clone();
                p.path.extend(pp.path.iter().copied());
                let atom = if pp.is_entry {
                    Atom::EntryLen(p)
                } else {
                    Atom::Len(p)
                };
                dbm.ensure_atom(atom.clone());
                Some(atom)
            }
            ProofArgVal::Expr(e) => {
                if pp.path.is_empty()
                    && let Some((_, Intrinsic::ProofLen, val_args)) =
                        self.erased_type_fn_call(env.ctx.file, *e)
                    && let [arg] = val_args.as_slice()
                    && let Some(p) = self.resolve_place(env, *arg)
                {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                if pp.path.is_empty()
                    && let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(*e).value
                    && let Ok(crate::Value::Int(n)) = crate::literal(lit)
                    && n == 0.into()
                {
                    return Some(Atom::Zero);
                }
                if pp.path.is_empty()
                    && let Some((_, Intrinsic::Pre, val_args)) =
                        self.erased_type_fn_call(env.ctx.file, *e)
                    && let [arg] = val_args.as_slice()
                    && let Some(p) = self.resolve_place(env, *arg)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(Atom::EntryLen(p));
                }
                if pp.path.is_empty()
                    && let Expr::Call { callee, args } = &self.ast(env.ctx.file).expr(*e).value
                    && let Expr::Path(path) = &self.ast(env.ctx.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.resolve_place(env, arg.value)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(Atom::EntryLen(p));
                }
                if pp.path.is_empty()
                    && let Expr::Raw { base, safe: false } = &self.ast(env.ctx.file).expr(*e).value
                    && let Some(p) = self.resolve_place(env, *base)
                {
                    let atom = if pp.is_entry {
                        Atom::EntryLen(p)
                    } else {
                        Atom::Len(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    return Some(atom);
                }
                if pp.path.is_empty()
                    && let Expr::Call { callee, args } = &self.ast(env.ctx.file).expr(*e).value
                    && let Expr::Path(path) = &self.ast(env.ctx.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.resolve_place(env, arg.value)
                {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                    let atom = if pp.is_entry {
                        Atom::EntryLen(p)
                    } else {
                        Atom::Len(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    return Some(atom);
                }
                let projected = self.project_expr_path(env, *e, &pp.path)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    let atom = if pp.is_entry {
                        Atom::EntryLen(p)
                    } else {
                        Atom::Len(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    return Some(atom);
                }
                let t = dbm.fresh_temp();
                self.constrain_len_expr(env.dbm_ctx(), dbm, &t, projected);
                Some(t)
            }
            ProofArgVal::TupleExprs(items) => {
                let (PathStep::Tuple(idx), rest) = pp.path.split_first()? else {
                    return None;
                };
                let item = *items.get(*idx)?;
                if let Some(p) = self.project_expr_to_place(env, item, rest) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let projected = self.project_expr_path(env, item, rest)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let t = dbm.fresh_temp();
                self.constrain_len_expr(env.dbm_ctx(), dbm, &t, projected);
                Some(t)
            }
            _ => None,
        }
    }

    /// Resolves `expr` + `path` to a `Place` when `expr` is itself a `Place` (e.g. `s` + `["rows"]` -> `s.rows`)
    /// or a record constructor with shorthand field `{ rows }`!
    pub(super) fn project_expr_to_place(
        &self,
        env: &Env,
        expr: ExprId,
        path: &[PathStep],
    ) -> Option<Place> {
        if let Some(mut base) = self.resolve_place(env, expr) {
            base.path.extend(path.iter().copied());
            return Some(base);
        }
        let (first_seg, rest_path) = path.split_first()?;
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            Expr::Record { fields, spread, .. } => {
                let PathStep::Field(name) = first_seg else {
                    return None;
                };
                let Some(field) = fields.iter().find(|f| f.name.value == name.as_str()) else {
                    let source = (*spread)?;
                    if self
                        .types
                        .get(&ast.expr(source).span)
                        .is_some_and(|ty| matches!(ty.base_ty(), crate::Ty::Adt(_)))
                    {
                        let mut inner_path = vec![PathStep::Inner];
                        inner_path.extend_from_slice(path);
                        return self.project_expr_to_place(env, source, &inner_path);
                    }
                    return self.project_expr_to_place(env, source, path);
                };
                if let Some(val) = field.explicit_value() {
                    self.project_expr_to_place(env, val, rest_path)
                } else {
                    let id = self.resolve(field.name.span)?;
                    let mut p = Place::local(id);
                    p.path.extend(rest_path.iter().copied());
                    Some(p)
                }
            }
            Expr::Wrap { args, .. } => {
                let [only] = args.as_slice() else {
                    return None;
                };
                let rest = if *first_seg == PathStep::Inner {
                    rest_path
                } else {
                    path
                };
                self.project_expr_to_place(env, only.value, rest)
            }
            Expr::Tuple(items) => {
                let PathStep::Tuple(idx) = first_seg else {
                    return None;
                };
                self.project_expr_to_place(env, *items.get(*idx)?, rest_path)
            }
            Expr::Block { statements, .. } => {
                let tail = Self::block_tail_expr_if_direct(ast, statements)?;
                self.project_expr_to_place(env, tail, path)
            }
            _ => None,
        }
    }

    /// Structural projection through `Record`, `Tuple`, `Wrap::(...)`, `Block` tail, and shorthand fields!
    /// Enables `Shelf.{ rows: [r] }` or `let mut rows = []; Array::push(mut rows, r); Shelf.{ rows }`
    /// to directly satisfy `type HasRows = \s: Shelf -> if len(s.rows) > 0 { <()> } else { <never> }`.
    pub(super) fn project_expr_path(
        &self,
        env: &Env,
        mut expr: ExprId,
        path: &[PathStep],
    ) -> Option<ExprId> {
        let ast = self.ast(env.ctx.file);
        for seg in path {
            loop {
                match &ast.expr(expr).value {
                    Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                        expr = *value;
                    }
                    Expr::Block { statements, .. } => {
                        expr = Self::block_tail_expr_if_direct(ast, statements)?;
                    }
                    _ => break,
                }
            }
            if *seg == PathStep::Inner {
                match &ast.expr(expr).value {
                    Expr::Wrap { args, .. } => {
                        let [only] = args.as_slice() else {
                            return None;
                        };
                        expr = only.value;
                        continue;
                    }
                    _ => return None,
                }
            }
            match &ast.expr(expr).value {
                Expr::Wrap { args, .. } => {
                    let [only] = args.as_slice() else {
                        return None;
                    };
                    // Transparently step inside single-arg nominal wrap for field projection.
                    if let Some(inner) =
                        self.project_expr_path(env, only.value, std::slice::from_ref(seg))
                    {
                        expr = inner;
                        continue;
                    }
                    return None;
                }
                Expr::Record { fields, spread, .. } => {
                    let PathStep::Field(name) = seg else {
                        return None;
                    };
                    expr = if let Some(field) =
                        fields.iter().find(|f| f.name.value == name.as_str())
                    {
                        field.explicit_value()?
                    } else {
                        self.project_expr_path(env, (*spread)?, std::slice::from_ref(seg))?
                    };
                }
                Expr::Tuple(items) => {
                    let PathStep::Tuple(idx) = seg else {
                        return None;
                    };
                    expr = *items.get(*idx)?;
                }
                _ => return None,
            }
        }
        Some(expr)
    }
}
