use std::collections::HashMap;

use lang_hir::DefinitionId;
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::Checker,
    solver::{KeyConst, PathStep, ProofAtom, ProofPlace, ProofPred},
};

use super::{ExportProof, LinExpr, TfLocal};

impl Checker<'_> {
    pub(super) fn export_bound_to_lin(
        bound: &crate::BoundExpr,
        subject: &ProofPlace,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<LinExpr<ProofAtom>> {
        match bound {
            crate::BoundExpr::Const(c) => Some(LinExpr::Const(*c)),
            crate::BoundExpr::Place(p, off) => {
                let TfLocal::Place(pp) = locals.get(&p.root)? else {
                    return None;
                };
                let mut full = pp.clone();
                full.path.extend(p.path.iter().copied());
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
                full.path.extend(p.path.iter().copied());
                Some(LinExpr::Pos {
                    atom: ProofAtom::Len(full),
                    offset: *off,
                })
            }
            crate::BoundExpr::SelfField(name, off) | crate::BoundExpr::SelfFieldLen(name, off) => {
                let mut sibling = subject.clone();
                let step @ PathStep::Field(_) = sibling.path.last_mut()? else {
                    return None;
                };
                *step = PathStep::field(name);
                let atom = match bound {
                    crate::BoundExpr::SelfField(..) => ProofAtom::Val(sibling),
                    _ => ProofAtom::Len(sibling),
                };
                Some(LinExpr::Pos { atom, offset: *off })
            }
            _ => None,
        }
    }

    pub(crate) fn export_ty_refinements(
        &mut self,
        ty: &Ty,
        subject: &ProofPlace,
        locals: &HashMap<DefinitionId, TfLocal>,
        is_payload: bool,
        out: &mut Vec<ExportProof>,
    ) {
        let norm = self.normalize(ty);
        match norm {
            Ty::Record(ref fields, _) if norm.is_sigma_record() => {
                for (name, member) in fields {
                    if member.ty.mentions_self_fields() {
                        let mut projected = subject.clone();
                        projected.path.push(PathStep::field(name));
                        self.export_ty_refinements(&member.ty, &projected, locals, is_payload, out);
                    }
                }
            }
            Ty::Adt(ref adt)
                if !is_payload && (norm.is_option(self.hir) || norm.is_result(self.hir)) =>
            {
                if let Some(crate::GenericValue::Type(inner)) = adt.arguments.first() {
                    self.export_ty_refinements(inner, subject, locals, true, out);
                }
            }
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
                                && let Some(lo_lin) =
                                    Self::export_bound_to_lin(lo_b, subject, locals)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_val.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    Self::export_bound_to_lin(hi_b, subject, locals)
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
                                        merged.path.extend(p.path.iter().copied());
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
                                    constraint: crate::solver::FloatConstraint::Ge,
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
                                        crate::solver::FloatConstraint::Le
                                    } else {
                                        crate::solver::FloatConstraint::Lt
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
                                && let Some(lo_lin) =
                                    Self::export_bound_to_lin(lo_b, subject, locals)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_len.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    Self::export_bound_to_lin(hi_b, subject, locals)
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
                            if let Some(rhs) = Self::export_bound_to_lin(b, subject, locals)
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
                                                Self::export_bound_to_lin(lo_b, subject, locals)
                                            && let Some(p) =
                                                LinExpr::compare("<=", lo_lin, subj_val.clone())
                                        {
                                            parts.push(p);
                                        }
                                        if let Some(hi_b) = hi
                                            && let Some(hi_lin) =
                                                Self::export_bound_to_lin(hi_b, subject, locals)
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
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            span,
                        } => {
                            let mut tf_args = Vec::with_capacity(1 + value_args.len());
                            tf_args.push(TfLocal::Place(subject.clone()));
                            let mut all_lowered = true;
                            for opt in value_args {
                                if let Some(arg) = opt
                                    && let Some(val) =
                                        self.lower_export_arg_ast(*file, *arg, locals)
                                {
                                    tf_args.push(val);
                                } else {
                                    all_lowered = false;
                                    break;
                                }
                            }
                            if all_lowered
                                && let Ok(pred) = self.lower_type_fn_with_tf_args(
                                    *tf_id,
                                    &tf_args,
                                    &mut std::collections::HashSet::new(),
                                )
                            {
                                out.push(ExportProof {
                                    pred: Some(pred),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            } else {
                                let head = self.hir.export_name(*tf_id);
                                let tokens: Vec<_> =
                                    self.hir.file(*file).token_text(*span).collect();
                                out.push(ExportProof {
                                    pred: None,
                                    fallback: format!("{head}:{}", tokens.join(" ")),
                                    is_payload,
                                });
                            }
                        }
                        crate::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let pred = self
                                .lower_tf_bool(
                                    *file,
                                    *expr,
                                    locals,
                                    &mut std::collections::HashSet::new(),
                                )
                                .ok();
                            let fallback = if pred.is_none() {
                                self.ast_expr_fingerprint(*file, *expr)
                            } else {
                                String::new()
                            };
                            out.push(ExportProof {
                                pred,
                                fallback,
                                is_payload,
                            });
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            let mapped = pred.map_atoms(&mut |a| match a {
                                crate::RefinementAtom::SelfVal(steps) => {
                                    let mut full = subject.clone();
                                    full.path.extend(steps.iter().copied());
                                    Some(ProofAtom::Val(full))
                                }
                                crate::RefinementAtom::SelfLen(steps) => {
                                    let mut full = subject.clone();
                                    full.path.extend(steps.iter().copied());
                                    Some(ProofAtom::Len(full))
                                }
                                crate::RefinementAtom::Const(kc) => {
                                    Some(ProofAtom::Const(kc.clone()))
                                }
                                crate::RefinementAtom::Bound(b) => match b {
                                    crate::BoundExpr::Place(p, 0) => {
                                        let TfLocal::Place(pp) = locals.get(&p.root)? else {
                                            return None;
                                        };
                                        let mut full = pp.clone();
                                        full.path.extend(p.path.iter().copied());
                                        Some(ProofAtom::Val(full))
                                    }
                                    crate::BoundExpr::Len(p, 0) => {
                                        let TfLocal::Place(pp) = locals.get(&p.root)? else {
                                            return None;
                                        };
                                        let mut full = pp.clone();
                                        full.path.extend(p.path.iter().copied());
                                        Some(ProofAtom::Len(full))
                                    }
                                    crate::BoundExpr::Const(c) => {
                                        Some(ProofAtom::Const(KeyConst::Int(*c)))
                                    }
                                    _ => None,
                                },
                            });
                            if let Some(p) = mapped {
                                out.push(ExportProof {
                                    pred: Some(p),
                                    fallback: String::new(),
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
}
