use std::collections::{HashMap, HashSet};

use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind, Type};

use crate::{
    ProofAstArg, Ty,
    check::{Checker, Env},
    solver::{Atom, Dbm, PathStep, Place, ProofAtom, ProofPlace, ProofPred},
};

use super::{
    CallReturnProof, ExportProof, LinExpr, ProofArgVal, ReturnAtom, ReturnPredExt, TfLocal,
    ast_arg_to_proof_val, remap_pre_to_post_entry,
};

/// Semantic length transition proved by a callable's `where ->` / return postconditions
/// for a specific `mut` formal parameter `formal_idx`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PostLenEffect {
    /// Postcondition proves `Len<p> == Len<Pre<p>>`.
    PreservesLen,
    /// Postcondition proves `Len<p> == Len<Pre<p>> + delta` (`delta != 0`).
    ExactDelta(i128),
    /// Postcondition proves `Len<p> == c` (e.g., `c == 0` for `clear`).
    ConstLen(i128),
    /// Postcondition proves: if `Len<Pre<p>> == 0` then `Len<p> == 0`, and
    /// if `Len<Pre<p>> >= 1` then `Len<p> == Len<Pre<p>> - 1`.
    PopWhenNonEmpty { returns_some_when_nonempty: bool },
    /// Postcondition proves `min_delta <= Len<p> - Len<Pre<p>> <= max_delta`.
    BoundedDelta {
        min_delta: Option<i128>,
        max_delta: Option<i128>,
    },
}

impl PostLenEffect {
    /// Returns `true` when the operation can strictly decrease the container's length
    /// (qualifying the container for loop-termination ghost-length tracking).
    pub(crate) fn may_decrease(self) -> bool {
        match self {
            Self::PreservesLen => false,
            Self::ExactDelta(d) => d < 0,
            Self::ConstLen(c) => c == 0,
            Self::PopWhenNonEmpty { .. } => true,
            Self::BoundedDelta { min_delta, .. } => min_delta.is_none_or(|d| d < 0),
        }
    }
}

/// Semantic key-membership transition proved by a callable's `where ->` postconditions
/// for a specific `mut` container parameter `formal_idx`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PostKeyEffect {
    /// Postcondition proves `In<param(key_formal_idx), param(formal_idx)>`.
    InsertsKey(usize),
    /// Postcondition proves `!In<param(key_formal_idx), param(formal_idx)>`.
    RemovesKey(usize),
}

impl Checker<'_> {
    /// Infers key insertion or removal membership transitions on `formal_idx` directly from
    /// `call.postconditions`, with zero stdlib hardcoding.
    pub(crate) fn analyze_postcondition_key_effect(
        call: &crate::Callable,
        formal_idx: usize,
    ) -> Option<PostKeyEffect> {
        if call.postconditions.is_empty() {
            return None;
        }
        let target_param = formal_idx + 1;
        let container_atom = ProofAtom::Val(ProofPlace {
            param_idx: target_param,
            path: Vec::new(),
            is_entry: false,
        });
        let pool: Vec<ProofPred<ProofAtom>> = call
            .postconditions
            .iter()
            .filter(|p| !p.is_payload)
            .filter_map(|p| p.pred.clone())
            .collect();
        if pool.is_empty() {
            return None;
        }
        for key_idx in 0..call.parameters.len() {
            if key_idx == formal_idx {
                continue;
            }
            let key_atom = ProofAtom::Val(ProofPlace {
                param_idx: key_idx + 1,
                path: Vec::new(),
                is_entry: false,
            });
            let ins_goal = ProofPred::Contains {
                container: container_atom.clone(),
                key: key_atom.clone(),
                negated: false,
            };
            if lang_solver::preds_entail(&pool, &ins_goal) {
                return Some(PostKeyEffect::InsertsKey(key_idx));
            }
            let rem_goal = ProofPred::Contains {
                container: container_atom.clone(),
                key: key_atom,
                negated: true,
            };
            if lang_solver::preds_entail(&pool, &rem_goal) {
                return Some(PostKeyEffect::RemovesKey(key_idx));
            }
        }
        None
    }

    /// Infers the provable length transition on formal parameter `formal_idx` directly from
    /// `call.postconditions` (conditioned on `call.preconditions`), with zero stdlib hardcoding.
    pub(crate) fn analyze_postcondition_len_effect(
        call: &crate::Callable,
        formal_idx: usize,
    ) -> Option<PostLenEffect> {
        if call.postconditions.is_empty() {
            return None;
        }
        let target_param = formal_idx + 1;
        let post_len = ProofAtom::Len(ProofPlace {
            param_idx: target_param,
            path: Vec::new(),
            is_entry: false,
        });
        let pre_len = ProofAtom::Len(ProofPlace {
            param_idx: target_param,
            path: Vec::new(),
            is_entry: true,
        });
        let mentions_target = call.postconditions.iter().any(|p| {
            !p.is_payload
                && p.pred.as_ref().is_some_and(|pred| {
                    pred.any_atom(&mut |a| matches!(a, ProofAtom::Len(pp) if pp.param_idx == target_param && pp.path.is_empty()))
                })
        });
        if !mentions_target {
            return None;
        }
        let mut assumptions =
            Vec::with_capacity(call.preconditions.len() + call.postconditions.len() + 2);
        assumptions.push(ProofPred::diff_le(None, Some(post_len.clone()), 0));
        assumptions.push(ProofPred::diff_le(None, Some(pre_len.clone()), 0));
        for pre in &call.preconditions {
            if let Some(ref pred) = pre.pred
                && let Some(remapped) = remap_pre_to_post_entry(pred)
            {
                assumptions.push(remapped);
            }
        }
        for post in &call.postconditions {
            if !post.is_payload
                && let Some(ref pred) = post.pred
            {
                assumptions.push(pred.clone());
            }
        }
        let bounds = lang_solver::extract_post_len_bounds(&assumptions, &post_len, &pre_len)?;
        if let (Some(lo), Some(hi)) = (bounds.const_lo, bounds.const_hi)
            && lo == hi
        {
            return Some(PostLenEffect::ConstLen(lo));
        }
        if bounds.delta_lo == Some(0) && bounds.delta_hi == Some(0) {
            return Some(PostLenEffect::PreservesLen);
        }
        if let (Some(lo), Some(hi)) = (bounds.delta_lo, bounds.delta_hi)
            && lo == hi
        {
            return Some(PostLenEffect::ExactDelta(lo));
        }
        // Check pop-like conditional decrement:
        //   (Pre >= 1 => Post == Pre - 1) && (Pre == 0 => Post == 0).
        let mut nonempty_assumptions = assumptions.clone();
        nonempty_assumptions.push(ProofPred::diff_le(None, Some(pre_len.clone()), -1));
        let mut empty_assumptions = assumptions.clone();
        empty_assumptions.push(ProofPred::diff_le(Some(pre_len.clone()), None, 0));
        if let Some(ne_bounds) =
            lang_solver::extract_post_len_bounds(&nonempty_assumptions, &post_len, &pre_len)
            && ne_bounds.delta_lo == Some(-1)
            && ne_bounds.delta_hi == Some(-1)
            && let Some(em_bounds) =
                lang_solver::extract_post_len_bounds(&empty_assumptions, &post_len, &pre_len)
            && em_bounds.const_lo == Some(0)
            && em_bounds.const_hi == Some(0)
        {
            let some_goal = ProofPred::IsTag {
                target: ProofAtom::Val(ProofPlace {
                    param_idx: 0,
                    path: Vec::new(),
                    is_entry: false,
                }),
                tag: "Some".into(),
                negated: false,
            };
            let returns_some_when_nonempty =
                lang_solver::preds_entail(&nonempty_assumptions, &some_goal);
            return Some(PostLenEffect::PopWhenNonEmpty {
                returns_some_when_nonempty,
            });
        }
        if bounds.delta_lo.is_some() || bounds.delta_hi.is_some() {
            return Some(PostLenEffect::BoundedDelta {
                min_delta: bounds.delta_lo,
                max_delta: bounds.delta_hi,
            });
        }
        None
    }
}

impl Checker<'_> {
    /// Collects canonical `.rili` exported parameter and return static proofs for a function.
    pub(crate) fn export_signature_proofs(
        &mut self,
        file: FileId,
        signature: &syntax::Signature,
        param_tys: &[Ty],
        result_ty: &Ty,
        checked: bool,
    ) -> (Vec<ExportProof>, Vec<ExportProof>) {
        let mut param_locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
        let mut return_locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
        for (idx, param) in signature.params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(def_id) = self.resolve(name.span)
            {
                let is_bool = param.ty.is_some_and(|ty_id| {
                    matches!(
                        &self.ast(file).ty(ty_id).value,
                        Type::Named(path)
                            if matches!(path.segments.as_slice(), [seg] if seg.name.value == "bool")
                    )
                });
                let p_place = ProofPlace {
                    param_idx: idx,
                    path: Vec::new(),
                    is_entry: false,
                };
                let r_place = ProofPlace {
                    param_idx: idx + 1,
                    path: Vec::new(),
                    is_entry: false,
                };
                if is_bool {
                    param_locals.insert(
                        def_id,
                        TfLocal::Pred(ProofPred::Bool {
                            atom: ProofAtom::Val(p_place),
                            negated: false,
                        }),
                    );
                    return_locals.insert(
                        def_id,
                        TfLocal::Pred(ProofPred::Bool {
                            atom: ProofAtom::Val(r_place),
                            negated: false,
                        }),
                    );
                } else {
                    param_locals.insert(def_id, TfLocal::Place(p_place));
                    return_locals.insert(def_id, TfLocal::Place(r_place));
                }
            }
        }

        let mut param_proofs = Vec::new();
        for idx in 0..signature.params.len() {
            let subject_place = ProofPlace {
                param_idx: idx,
                path: Vec::new(),
                is_entry: false,
            };
            let pty = param_tys.get(idx).cloned().or_else(|| {
                signature
                    .params
                    .get(idx)
                    .and_then(|p| p.name.as_ref())
                    .and_then(|n| self.resolve(n.span))
                    .and_then(|id| self.bindings.get(&id).cloned())
            });
            if let Some(pty) = pty {
                let norm_pty = self.normalize(&pty);
                // Implicit indices have no argument slot. Express an exact array
                // dimension in terms of its determining argument, including on
                // function values whose declaration is no longer available.
                if let Ty::Refined(_, refinements) = &norm_pty {
                    for refinement in refinements {
                        let crate::TypeRefinement::ArrayLen {
                            lo: Some(crate::BoundExpr::Place(lower, 0)),
                            hi: Some(crate::BoundExpr::Place(upper, 0)),
                            inclusive: true,
                        } = refinement
                        else {
                            continue;
                        };
                        if lower != upper
                            || !lower.path.is_empty()
                            || !self.hir.is_erased_index(lower.root)
                        {
                            continue;
                        }
                        let dimension = |param_idx, is_entry| {
                            TfLocal::Lin(LinExpr::Pos {
                                atom: ProofAtom::Len(ProofPlace {
                                    param_idx,
                                    path: Vec::new(),
                                    is_entry,
                                }),
                                offset: 0,
                            })
                        };
                        param_locals
                            .entry(lower.root)
                            .or_insert_with(|| dimension(idx, false));
                        return_locals
                            .entry(lower.root)
                            .or_insert_with(|| dimension(idx + 1, true));
                    }
                }
                self.export_ty_refinements(
                    &norm_pty,
                    &subject_place,
                    &param_locals,
                    false,
                    &mut param_proofs,
                );
            }
        }

        for wp in &signature.where_proofs {
            if let syntax::WhereProofKind::Entry(pred) = &wp.kind {
                match pred {
                    syntax::RefinementPred::Named(path)
                        if self.hir.resolve_static_proof_guard(path).is_some() =>
                    {
                        param_proofs.push(self.export_where_proof(file, path, &param_locals));
                    }
                    syntax::RefinementPred::Expr(expr) => {
                        param_proofs.push(self.export_where_expression(
                            file,
                            *expr,
                            &param_locals,
                            checked,
                        ));
                    }
                    _ => {}
                }
            }
        }

        let norm_res = self.normalize(result_ty);
        let mut return_proofs = Vec::new();
        let ret_place = ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        };
        self.export_ty_refinements(
            &norm_res,
            &ret_place,
            &return_locals,
            false,
            &mut return_proofs,
        );
        for wp in &signature.where_proofs {
            if let syntax::WhereProofKind::Exit(pred) = &wp.kind {
                match pred {
                    syntax::RefinementPred::Named(path)
                        if self.hir.resolve_static_proof_guard(path).is_some() =>
                    {
                        return_proofs.push(self.export_where_proof(file, path, &return_locals));
                    }
                    syntax::RefinementPred::Expr(expr) => {
                        return_proofs.push(self.export_where_expression(
                            file,
                            *expr,
                            &return_locals,
                            checked,
                        ));
                    }
                    _ => {}
                }
            }
        }
        (param_proofs, return_proofs)
    }

    fn export_where_expression(
        &mut self,
        file: FileId,
        expression: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        checked: bool,
    ) -> ExportProof {
        let predicate = self.lower_tf_bool(file, expression, locals, &mut HashSet::new());
        // A named signature is first collected before its static calls have
        // been folded. Its final contract must be usable by indirect callers.
        if checked
            && let Err(error) = &predicate
            && !self.diagnostics.iter().any(|diagnostic| {
                diagnostic.primary.is_some_and(|span| {
                    span.file == file
                        && error.span.start <= span.start
                        && span.end <= error.span.end
                })
            })
        {
            self.error(Code::E0365, error.span, error.reason);
        }
        ExportProof {
            fallback: if predicate.is_err() {
                self.ast_expr_fingerprint(file, expression)
            } else {
                String::new()
            },
            pred: predicate.ok(),
            is_payload: false,
        }
    }

    pub(crate) fn collect_export_proofs(
        &mut self,
        file: FileId,
        fn_id: DefinitionId,
        fun: &syntax::Function,
    ) {
        let (param_tys, result_ty) = self
            .callables
            .get(&fn_id)
            .map(|c| {
                (
                    c.parameters.iter().map(|p| p.ty.clone()).collect(),
                    c.result.clone(),
                )
            })
            .unwrap_or_else(|| (Vec::new(), Ty::Unknown));
        let (param_proofs, return_proofs) =
            self.export_signature_proofs(file, &fun.signature, &param_tys, &result_ty, true);
        // Static constants may have become available since the declaration pass.
        // Retain the finalized contracts on function values as well as exports.
        if !fun.signature.where_proofs.is_empty()
            && let Some(callable) = self.callables.get(&fn_id)
            && (callable.preconditions != param_proofs || callable.postconditions != return_proofs)
        {
            let mut updated = (**callable).clone();
            updated.preconditions.clone_from(&param_proofs);
            updated.postconditions.clone_from(&return_proofs);
            self.callables.insert(fn_id, std::sync::Arc::new(updated));
        }
        if !param_proofs.is_empty() {
            self.proofs
                .exported_param_proofs
                .insert(fn_id, param_proofs);
        }
        if !return_proofs.is_empty() {
            self.proofs
                .exported_return_proofs
                .insert(fn_id, return_proofs);
        }
    }

    pub(crate) fn collect_type_invariant_exports(
        &mut self,
        _file: FileId,
        type_id: DefinitionId,
        _decl: &syntax::TypeDecl,
    ) {
        let mut proofs = Vec::new();
        let empty = HashMap::new();
        let subject_place = ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        };
        if let Some(rep) = self.adts.nominal_layouts.get(&type_id).cloned() {
            self.export_ty_refinements(&rep, &subject_place, &empty, false, &mut proofs);
        }
        if !proofs.is_empty() {
            self.proofs.exported_type_invariants.insert(type_id, proofs);
        }
    }

    /// Verifies every static invariant `|> Guard` (or refined payload representation) declared on `adt` against the constructor payload.
    pub(crate) fn verify_type_invariants(
        &mut self,
        env: &mut Env,
        adt: &crate::Adt,
        subject: ProofArgVal,
        report_span: Span,
    ) {
        self.verify_type_invariants_with_msg(
            env,
            adt,
            subject,
            report_span,
            "constructor payload does not satisfy type invariant",
        );
    }

    pub(crate) fn verify_type_invariants_with_msg(
        &mut self,
        env: &mut Env,
        adt: &crate::Adt,
        subject: ProofArgVal,
        report_span: Span,
        msg_prefix: &str,
    ) {
        let mut all_ok = true;
        let record_expr_guards = self.lower_nominal_record_expr_guards(adt);
        if !record_expr_guards.is_empty() {
            env.with_dbm_scope(|env, scratch| {
                let check_subject = match &subject {
                    ProofArgVal::Expr(rec_expr) => {
                        let temp_root = adt.definition;
                        let temp_place = Place {
                            root: temp_root,
                            path: vec![PathStep::field("#ctor")],
                        };
                        self.seed_record_ctor_fields_for_invariant(
                            env,
                            scratch,
                            adt,
                            *rec_expr,
                            &temp_place,
                        );
                        ProofArgVal::Place(temp_place)
                    }
                    ProofArgVal::Place(p) if adt.kind == crate::AdtKind::Nominal => {
                        let mut inner = p.clone();
                        inner.path.push(PathStep::Inner);
                        ProofArgVal::Place(inner)
                    }
                    other => other.clone(),
                };
                for (pred, guard_span) in &record_expr_guards {
                    if let Some(goal) = self.instantiate_proof_pred(
                        env,
                        scratch,
                        pred,
                        std::slice::from_ref(&check_subject),
                    ) && !scratch.entails_mut(&goal)
                    {
                        all_ok = false;
                        let mut diag =
                            Diagnostic::error(Code::E0364, report_span, msg_prefix.to_owned());
                        if !self.hir.is_stdlib_file(guard_span.file) {
                            diag = diag.with_label(*guard_span, "required by this type invariant");
                        }
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            scratch,
                            &goal,
                        );
                        self.diagnostics.push(diag);
                    }
                }
            });
        }
        if let Some(rep) = self.representation(env, adt) {
            let norm_rep = self.normalize(&rep);
            let prev_diags = self.diagnostics.len();
            match &subject {
                ProofArgVal::Expr(expr_id) => {
                    if let Ty::Refined(base, refs) = &norm_rep {
                        let filtered = if record_expr_guards.is_empty() {
                            norm_rep.clone()
                        } else {
                            let non_expr: Vec<_> = refs
                                .iter()
                                .filter(|r| !matches!(r, crate::TypeRefinement::ExprGuard { .. }))
                                .cloned()
                                .collect();
                            Ty::with_refinements((**base).clone(), non_expr)
                        };
                        if matches!(filtered, Ty::Refined(..) | Ty::Literal(_)) {
                            self.verify_ty_refinements(
                                env,
                                *expr_id,
                                &filtered,
                                report_span,
                                msg_prefix,
                            );
                        }
                    } else if matches!(norm_rep, Ty::Literal(_)) {
                        self.verify_ty_refinements(
                            env,
                            *expr_id,
                            &norm_rep,
                            report_span,
                            msg_prefix,
                        );
                    }
                }
                ProofArgVal::TupleExprs(_) => {
                    if let Ty::Refined(_, refs) = norm_rep {
                        for r in refs {
                            if let crate::TypeRefinement::NamedGuard {
                                tf_id,
                                file,
                                value_args,
                                span,
                            } = r
                            {
                                let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                                arg_vals.push(subject.clone());
                                let mut extra_ok = true;
                                for opt in value_args {
                                    if let Some(v) = self.guard_arg_for_env(env, file, opt) {
                                        arg_vals.push(v);
                                    } else {
                                        extra_ok = false;
                                        break;
                                    }
                                }
                                if extra_ok {
                                    let ok = env.with_dbm_scope(|env, scratch| {
                                        self.verify_proof_obligation_with_scratch_code(
                                            env,
                                            scratch,
                                            tf_id,
                                            &arg_vals,
                                            super::ProofReport {
                                                report_span,
                                                guard_span: span,
                                                msg_prefix,
                                                failure_code: Code::E0364,
                                            },
                                        )
                                    });
                                    if !ok {
                                        all_ok = false;
                                    }
                                } else {
                                    all_ok = false;
                                }
                            }
                        }
                    }
                }
                ProofArgVal::Place(place) => {
                    if let Ty::Refined(_, refs) = norm_rep {
                        let mut target_place = place.clone();
                        if adt.kind == crate::AdtKind::Nominal {
                            target_place.path.push(PathStep::Inner);
                        }
                        for r in refs {
                            match r {
                                crate::TypeRefinement::NamedGuard {
                                    tf_id,
                                    file,
                                    value_args,
                                    span,
                                } => {
                                    let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                                    arg_vals.push(ProofArgVal::Place(target_place.clone()));
                                    let mut extra_ok = true;
                                    for opt in value_args {
                                        if let Some(v) = self.guard_arg_for_env(env, file, opt) {
                                            arg_vals.push(v);
                                        } else {
                                            extra_ok = false;
                                            break;
                                        }
                                    }
                                    if extra_ok {
                                        let ok = env.with_dbm_scope(|env, scratch| {
                                            self.verify_proof_obligation_with_scratch_code(
                                                env,
                                                scratch,
                                                tf_id,
                                                &arg_vals,
                                                super::ProofReport {
                                                    report_span,
                                                    guard_span: span,
                                                    msg_prefix,
                                                    failure_code: Code::E0364,
                                                },
                                            )
                                        });
                                        if !ok {
                                            all_ok = false;
                                        }
                                    } else {
                                        all_ok = false;
                                    }
                                }
                                crate::TypeRefinement::Pred(pred) => {
                                    env.with_dbm_scope(|env, scratch| {
                                        if let Some(goal) = self
                                            .instantiate_refinement_pred_on_place(
                                                env.dbm_ctx(),
                                                scratch,
                                                &target_place,
                                                &pred,
                                            )
                                            && !scratch.entails_mut(&goal)
                                        {
                                            all_ok = false;
                                            let mut diag = Diagnostic::error(
                                                Code::E0364,
                                                report_span,
                                                msg_prefix.to_owned(),
                                            );
                                            self.attach_proof_failure_notes(
                                                Some(&env.frame),
                                                &mut diag,
                                                scratch,
                                                &goal,
                                            );
                                            self.diagnostics.push(diag);
                                        }
                                    });
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
            if self.diagnostics.len() > prev_diags {
                all_ok = false;
            }
        }
        if all_ok {
            self.proofs.proved_ops.insert(report_span);
        }
    }

    pub(crate) fn lower_nominal_record_expr_guards(
        &mut self,
        adt: &crate::Adt,
    ) -> Vec<(ProofPred<ProofAtom>, Span)> {
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return Vec::new();
        };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Vec::new();
        };
        let syntax::TypeDefinition::Data(ty_id) = &decl.definition else {
            return Vec::new();
        };
        let Type::Refined(Some(base_ty_id), preds) = &self.ast(def_file).ty(*ty_id).value else {
            return Vec::new();
        };
        let Type::Record { fields, .. } = &self.ast(def_file).ty(*base_ty_id).value else {
            return Vec::new();
        };
        let field_info: Vec<(Span, String)> = fields
            .iter()
            .map(|f| (f.name.span, f.name.value.clone()))
            .collect();
        let expr_preds: Vec<(ExprId, Span)> = preds
            .iter()
            .filter_map(|p| match p {
                syntax::RefinementPred::Expr(e) => Some((*e, self.ast(def_file).expr(*e).span)),
                _ => None,
            })
            .collect();
        if expr_preds.is_empty() {
            return Vec::new();
        }
        let mut field_locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
        for (fspan, fname) in field_info {
            if let Some(fid) = self.resolve(fspan) {
                let place = ProofPlace {
                    param_idx: 0,
                    path: vec![PathStep::field(&fname)],
                    is_entry: false,
                };
                field_locals.insert(fid, TfLocal::Place(place));
            }
        }
        let mut out = Vec::new();
        let mut stack = HashSet::new();
        for (e, span) in expr_preds {
            if let Ok(pred) = self.lower_tf_bool(def_file, e, &field_locals, &mut stack) {
                out.push((pred, span));
            }
        }
        out
    }

    fn seed_record_ctor_fields_for_invariant(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        adt: &crate::Adt,
        rec_expr: ExprId,
        prefix: &Place,
    ) {
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return;
        };
        let syntax::TypeDefinition::Data(ty_id) = &decl.definition else {
            return;
        };
        let base_ty_id = match &self.ast(def_file).ty(*ty_id).value {
            Type::Refined(Some(b), _) => *b,
            _ => *ty_id,
        };
        let Type::Record { fields, .. } = &self.ast(def_file).ty(base_ty_id).value else {
            return;
        };
        let explicit_fields: HashMap<&str, (Span, Option<ExprId>)> =
            match &self.ast(env.ctx.file).expr(rec_expr).value {
                Expr::Record {
                    fields: entries, ..
                } => entries
                    .iter()
                    .map(|entry| {
                        (
                            entry.name.value.as_str(),
                            (entry.name.span, entry.explicit_value()),
                        )
                    })
                    .collect(),
                _ => HashMap::new(),
            };
        let src_place = self.resolve_place(env, rec_expr);
        for field in fields {
            let mut fplace = prefix.clone();
            fplace.path.push(PathStep::field(&field.name.value));
            if let Some(&(fspan, val_opt)) = explicit_fields.get(field.name.value.as_str()) {
                if let Some(val_expr) = val_opt {
                    let dctx = env.dbm_ctx();
                    if self.is_int_expr_in(dctx.file, val_expr) {
                        let t = dbm.fresh_temp();
                        self.constrain_expr(dctx, dbm, &t, val_expr);
                        dbm.add_eq(Atom::Val(fplace.clone()), t.clone(), 0);
                        dbm.project_out(|a| *a == t);
                    } else {
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(dctx, dbm, &t, val_expr);
                        dbm.add_eq(Atom::Len(fplace.clone()), t.clone(), 0);
                        dbm.project_out(|a| *a == t);
                    }
                } else if let Some(local_id) = self.resolve(fspan) {
                    let src = Place::local(local_id);
                    dbm.copy_atom_eq(Atom::Val(fplace.clone()), Atom::Val(src.clone()));
                    dbm.copy_atom_eq(Atom::Len(fplace), Atom::Len(src));
                }
            } else if let Some(def_expr) = field.default {
                let def_env = Env::new(def_file, def.scope);
                let dctx = def_env.dbm_ctx();
                if self.is_int_expr_in(dctx.file, def_expr) {
                    let t = dbm.fresh_temp();
                    self.constrain_expr(dctx, dbm, &t, def_expr);
                    dbm.add_eq(Atom::Val(fplace.clone()), t.clone(), 0);
                    dbm.project_out(|a| *a == t);
                } else {
                    let t = dbm.fresh_temp();
                    self.constrain_len_expr(dctx, dbm, &t, def_expr);
                    dbm.add_eq(Atom::Len(fplace.clone()), t.clone(), 0);
                    dbm.project_out(|a| *a == t);
                }
            } else if let Some(ref sp) = src_place {
                let mut src_f = sp.clone();
                src_f.path.push(PathStep::field(&field.name.value));
                dbm.copy_atom_eq(Atom::Val(fplace.clone()), Atom::Val(src_f.clone()));
                dbm.copy_atom_eq(Atom::Len(fplace), Atom::Len(src_f));
            }
        }
    }

    pub(crate) fn is_valid_sub_sealed_mutable_invariant(
        &mut self,
        env: &Env,
        id: DefinitionId,
        decl: &syntax::TypeDecl,
        rep: &Ty,
    ) -> bool {
        fn has_ref_or_shared(
            checker: &mut Checker<'_>,
            env: &Env,
            ty: &Ty,
            seen: &mut HashSet<DefinitionId>,
        ) -> bool {
            let norm = checker.normalize(ty);
            match norm {
                Ty::Refined(base, _) => has_ref_or_shared(checker, env, &base, seen),
                Ty::Array(m) | Ty::Map(_, m) => {
                    matches!(m.mode.mode, syntax::Mode::Ref | syntax::Mode::Shared)
                        || has_ref_or_shared(checker, env, &m.ty, seen)
                }
                Ty::Tuple(items) => items.iter().any(|m| {
                    matches!(m.mode.mode, syntax::Mode::Ref | syntax::Mode::Shared)
                        || has_ref_or_shared(checker, env, &m.ty, seen)
                }),
                Ty::Record(fields, _) => fields.values().any(|m| {
                    matches!(m.mode.mode, syntax::Mode::Ref | syntax::Mode::Shared)
                        || has_ref_or_shared(checker, env, &m.ty, seen)
                }),
                Ty::Adt(adt) if seen.insert(adt.definition) => {
                    if adt.kind == crate::AdtKind::Nominal
                        && let Some(inner) = checker.representation(env, &adt)
                    {
                        has_ref_or_shared(checker, env, &inner, seen)
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        if has_ref_or_shared(self, env, rep, &mut HashSet::new()) {
            return false;
        }
        let base = self.normalize(rep).erased_base();
        if self.is_composite_ty(env, &base) != Some(true) {
            return false;
        }
        if decl.rep_vis == syntax::RepVisibility::Sub {
            return true;
        }
        if let Ty::Record(fields, _) = base {
            let Some(fvis_map) = self.adts.field_visibilities.get(&id).cloned() else {
                return false;
            };
            for (fname, member) in fields {
                let needs_sub = member.mode.variable
                    || self.contains_live_member_schema_deep(env, &member.ty, &mut HashSet::new())
                    || self.is_writable_ty(env, &member.ty) == Some(true);
                if needs_sub && fvis_map.get(&fname) != Some(&syntax::RepVisibility::Sub) {
                    return false;
                }
            }
            return true;
        }
        false
    }

    pub(crate) fn is_mutable_invariant_adt(&self, def_id: DefinitionId) -> bool {
        self.adts.mutable_invariant_adts.contains(&def_id)
            || (!self.adts.nominal_layouts.contains_key(&def_id)
                && self.has_type_invariants(def_id))
    }

    pub(crate) fn place_type(&mut self, env: &Env, place: &Place) -> Option<Ty> {
        let mut cur = self.bindings.get(&place.root).cloned()?;
        for step in &place.path {
            cur = self.normalize(&cur).erased_base();
            match step {
                PathStep::Field(sym) => match cur {
                    Ty::Record(fields, _) => {
                        cur = fields.get(sym.as_str())?.ty.clone();
                    }
                    Ty::Adt(adt) if adt.kind == crate::AdtKind::Nominal => {
                        let rep = self.representation(env, &adt)?;
                        let Ty::Record(fields, _) = self.normalize(&rep).erased_base() else {
                            return None;
                        };
                        cur = fields.get(sym.as_str())?.ty.clone();
                    }
                    _ => return None,
                },
                PathStep::Tuple(idx) => match cur {
                    Ty::Tuple(items) => {
                        cur = items.get(*idx)?.ty.clone();
                    }
                    Ty::Adt(adt) if adt.kind == crate::AdtKind::Nominal => {
                        let rep = self.representation(env, &adt)?;
                        let Ty::Tuple(items) = self.normalize(&rep).erased_base() else {
                            return None;
                        };
                        cur = items.get(*idx)?.ty.clone();
                    }
                    _ => return None,
                },
                PathStep::Index(_) => match cur {
                    Ty::Array(member) => cur = member.ty,
                    _ => return None,
                },
                PathStep::Key(_) => match cur {
                    Ty::Map(_, val) => cur = val.ty,
                    _ => return None,
                },
                PathStep::Inner => match cur {
                    Ty::Adt(adt) if adt.kind == crate::AdtKind::Nominal => {
                        cur = self.representation(env, &adt)?;
                    }
                    _ => return None,
                },
                PathStep::TupleCall => {}
            }
        }
        Some(self.normalize(&cur))
    }

    pub(crate) fn mark_unpacked_prefixes_in_expr(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        include_self: bool,
    ) {
        let file = env.ctx.file;
        let mut chain = Vec::new();
        let mut cur = expr;
        loop {
            chain.push(cur);
            match &self.ast(file).expr(cur).value {
                lang_syntax::syntax::Expr::Unary { value: inner, .. } => cur = *inner,
                lang_syntax::syntax::Expr::Member { base, .. }
                | lang_syntax::syntax::Expr::Raw { base, .. }
                | lang_syntax::syntax::Expr::Index { base, .. } => cur = *base,
                _ => break,
            }
        }
        let start_idx = if include_self { 0 } else { 1 };
        for &prefix_expr in chain.iter().skip(start_idx) {
            if let Some(place) = self.resolve_place(env, prefix_expr)
                && let Some(ty) = self.place_type(env, &place)
                && let Ty::Adt(adt) = ty.erased_base()
                && self.is_mutable_invariant_adt(adt.definition)
            {
                env.flow.refinements.unpacked.insert(place);
            }
        }
    }

    pub(crate) fn remove_unpacked_subtree(&self, env: &mut Env, place: &Place) {
        if env.flow.refinements.unpacked.is_empty() {
            return;
        }
        env.flow
            .refinements
            .unpacked
            .retain(|u| !(u.root == place.root && u.path.starts_with(&place.path)));
    }

    pub(crate) fn repack_place(&mut self, env: &mut Env, place: &Place, span: Span, msg: &str) {
        if !env.flow.refinements.unpacked.remove(place) {
            return;
        }
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let Some(ty) = self.place_type(env, place) else {
            return;
        };
        let norm = self.normalize(&ty).erased_base();
        if let Ty::Adt(adt) = norm
            && self.is_mutable_invariant_adt(adt.definition)
        {
            self.verify_type_invariants_with_msg(
                env,
                &adt,
                ProofArgVal::Place(place.clone()),
                span,
                msg,
            );
            self.seed_type_invariants(env, place, &Ty::Adt(adt));
        }
    }

    pub(crate) fn repack_all_unpacked(&mut self, env: &mut Env, span: Span, msg: &str) {
        if env.flow.refinements.unpacked.is_empty() {
            return;
        }
        // Repack deepest nested mutable-invariant ADTs first so inner invariants are verified
        // and re-seeded before outer ADTs that depend on them.
        let mut places: Vec<Place> = env.flow.refinements.unpacked.iter().cloned().collect();
        places.sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.cmp(b)));
        for place in places {
            self.repack_place(env, &place, span, msg);
        }
    }

    /// Auto-seeds static type invariants into `env.flow.refinements.dbm` when a value of type `ty`
    /// is bound or received (cycle-safe, depth-bounded, atom-cap-safe).
    pub(crate) fn seed_type_invariants(&mut self, env: &mut Env, place: &Place, ty: &Ty) {
        let mut seen = HashSet::new();
        self.seed_type_invariants_rec(env, place, ty, 0, &mut seen);
    }

    pub(super) fn seed_type_invariants_rec(
        &mut self,
        env: &mut Env,
        place: &Place,
        ty: &Ty,
        depth: usize,
        seen: &mut HashSet<DefinitionId>,
    ) {
        if depth > 4
            || env.flow.refinements.dbm.unsat
            || env.flow.refinements.dbm.atom_count() >= 56
        {
            return;
        }
        let norm = self.normalize(ty);
        match norm {
            Ty::Adt(adt) => {
                if !self.is_fully_accessible_in(&adt, env.ctx.scope) {
                    return;
                }
                let rep = if adt.kind == crate::AdtKind::Nominal {
                    self.representation(env, &adt)
                } else {
                    None
                };
                if self.has_type_invariants(adt.definition) {
                    let mut inner_place = place.clone();
                    inner_place.path.push(PathStep::Inner);
                    let record_expr_guards = self.lower_nominal_record_expr_guards(&adt);
                    for (pred, _) in &record_expr_guards {
                        if env.flow.refinements.dbm.atom_count() >= 56 {
                            break;
                        }
                        let mut scratch = env.flow.refinements.dbm.clone();
                        if let Some(inst) = self.instantiate_proof_pred(
                            env,
                            &mut scratch,
                            pred,
                            std::slice::from_ref(&ProofArgVal::Place(inner_place.clone())),
                        ) {
                            scratch.assume(&inst);
                            scratch.forget_temps();
                            env.flow.refinements.dbm = scratch;
                        }
                    }
                }
                if let Some(rep_ty) = rep
                    && seen.insert(adt.definition)
                {
                    let mut inner_place = place.clone();
                    inner_place.path.push(PathStep::Inner);
                    let rep_norm = self.normalize(&rep_ty);
                    let rep_base = if let Ty::Refined(ref base, _) = rep_norm {
                        let base_norm = self.normalize(base);
                        self.seed_ty_refinements(env, &inner_place, &rep_norm);
                        base_norm
                    } else {
                        rep_norm.clone()
                    };
                    match &rep_base {
                        Ty::Record(fields, _) => {
                            for (fname, m) in fields {
                                let mut sub = inner_place.clone();
                                sub.path.push(PathStep::field(fname));
                                self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                            }
                        }
                        Ty::Tuple(items) => {
                            for (i, m) in items.iter().enumerate() {
                                let mut sub = inner_place.clone();
                                sub.path.push(PathStep::Tuple(i));
                                self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                            }
                        }
                        Ty::Adt(_) => {
                            self.seed_type_invariants_rec(
                                env,
                                &inner_place,
                                &rep_base,
                                depth + 1,
                                seen,
                            );
                        }
                        Ty::Literal(_) => {
                            self.seed_ty_refinements(env, &inner_place, &rep_base);
                        }
                        _ => {}
                    }
                    seen.remove(&adt.definition);
                }
            }
            Ty::Literal(_) => {
                self.seed_ty_refinements(env, place, &norm);
            }
            Ty::Refined(ref base, _) => {
                self.seed_ty_refinements(env, place, &norm);
                self.seed_type_invariants_rec(env, place, base, depth + 1, seen);
            }
            Ty::Record(fields, _) => {
                for (fname, m) in fields {
                    let mut sub = place.clone();
                    sub.path.push(PathStep::field(&fname));
                    let field_ty = m.ty.instantiate_self_fields(place);
                    self.seed_type_invariants_rec(env, &sub, &field_ty, depth + 1, seen);
                }
            }
            Ty::Tuple(items) => {
                for (i, m) in items.into_iter().enumerate() {
                    let mut sub = place.clone();
                    sub.path.push(PathStep::Tuple(i));
                    self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                }
            }
            _ => {}
        }
    }

    pub(super) fn ast_expr_fingerprint(&self, file: FileId, expr: ExprId) -> String {
        let span = self.ast(file).expr(expr).span;
        let tokens: Vec<_> = self.hir.file(file).token_text(span).collect();
        tokens.join(" ")
    }

    pub(super) fn export_where_proof(
        &mut self,
        file: FileId,
        path: &syntax::Path,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> ExportProof {
        if let Some((tf_id, args)) = self.extract_where_proof(path) {
            let mut tf_args = Vec::with_capacity(args.len());
            let mut all_lowered = true;
            for opt in args {
                if let Some(arg) = opt
                    && let Some(val) = self.lower_export_arg_ast(file, arg, locals)
                {
                    tf_args.push(val);
                } else {
                    all_lowered = false;
                    break;
                }
            }
            if all_lowered
                && let Ok(pred) =
                    self.lower_type_fn_with_tf_args(tf_id, &tf_args, &mut HashSet::new())
            {
                return ExportProof {
                    pred: Some(pred),
                    fallback: String::new(),
                    is_payload: false,
                };
            }
        }
        let span = path.span;
        let head = self
            .extract_where_proof(path)
            .map(|(tf_id, _)| self.hir.export_name(tf_id))
            .unwrap_or_default();
        let tokens: Vec<_> = self.hir.file(file).token_text(span).collect();
        ExportProof {
            pred: None,
            fallback: format!("{head}:{}", tokens.join(" ")),
            is_payload: false,
        }
    }

    /// Verifies first-class `Callable::preconditions` at an indirect call site (`fn(...)` / `ctl(...)`).
    pub(crate) fn verify_callable_preconditions(
        &mut self,
        env: &Env,
        call: &crate::Callable,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) {
        if env.flags.shadow || call.preconditions.is_empty() {
            return;
        }
        for (param, arg) in call.parameters.iter().zip(arg_by_formal) {
            if let Some(expr) = arg
                && param.ty.is_sigma_record()
            {
                let span = self.ast(env.ctx.file).expr(*expr).span;
                let actual = self.types.get(&span).cloned();
                if !actual
                    .as_ref()
                    .is_some_and(|ty| self.equiv(env, ty, &param.ty))
                    && !self.verify_record_dependencies(env, *expr, &param.ty, span, Code::E0364)
                {
                    return;
                }
            }
        }
        let arg_vals: Vec<ProofArgVal> = arg_by_formal
            .iter()
            .map(|opt| opt.map_or(ProofArgVal::Unbound, ProofArgVal::Expr))
            .collect();
        for pre in &call.preconditions {
            let Some(ref pred) = pre.pred else { continue };
            let mut scratch = env.flow.refinements.dbm.clone();
            let goal = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals);
            if !goal.is_some_and(|goal| scratch.entails(&goal)) {
                self.error(
                    Code::E0364,
                    call_span,
                    "call arguments do not satisfy callable static precondition",
                );
            }
        }
    }

    /// Snapshots call-entry values/lengths for all `(formal_idx, path)` entry places referenced
    /// by `call.postconditions` BEFORE call-site mutation invalidation, using `Atom::CallSnap`
    /// so deferred postcondition clauses survive `forget_temps()`.
    pub(crate) fn snapshot_call_entry_atoms(
        &self,
        env: &mut Env,
        call: &crate::Callable,
        arg_by_formal: &[Option<ExprId>],
    ) -> HashMap<(usize, Vec<PathStep>), (Atom, Atom)> {
        let mut needed: Vec<(usize, Vec<PathStep>)> = Vec::new();
        for post in &call.postconditions {
            if let Some(ref pred) = post.pred {
                pred.any_atom(&mut |a| {
                    if let ProofAtom::Val(pp) | ProofAtom::Len(pp) = a
                        && pp.is_entry
                        && let Some(formal) = pp.param_idx.checked_sub(1)
                    {
                        let key = (formal, pp.path.clone());
                        if !needed.contains(&key) {
                            needed.push(key);
                        }
                    }
                    false
                });
            }
        }
        let mut snaps = HashMap::new();
        for (formal, path) in needed {
            let Some(Some(expr)) = arg_by_formal.get(formal) else {
                continue;
            };
            if let Some(p) = self.project_expr_to_place(env, *expr, &path) {
                let tv = env.flow.refinements.dbm.fresh_call_snap();
                let tl = env.flow.refinements.dbm.fresh_call_snap();
                env.flow
                    .refinements
                    .dbm
                    .add_eq(tv.clone(), Atom::Val(p.clone()), 0);
                env.flow.refinements.dbm.add_eq(tl.clone(), Atom::Len(p), 0);
                snaps.insert((formal, path), (tv, tl));
            }
        }
        snaps
    }

    /// Seeds first-class `Callable::postconditions` after call-site invalidation and records
    /// return-value proofs on `call_span` for downstream `let r = cb(...)` bindings.
    pub(crate) fn apply_callable_postconditions(
        &mut self,
        env: &mut Env,
        call: &crate::Callable,
        arg_by_formal: &[Option<ExprId>],
        entry_snaps: &HashMap<(usize, Vec<PathStep>), (Atom, Atom)>,
        call_expr: ExprId,
    ) {
        if env.flags.shadow || call.postconditions.is_empty() {
            return;
        }
        let mut return_proofs = Vec::new();
        for post in &call.postconditions {
            let Some(ref pred) = post.pred else { continue };
            // Instantiate `Param(i + 1)` -> caller arg, `Entry(i + 1)` -> entry `CallSnap`,
            // and `Return(0)` -> `ReturnAtom::SubjectVal/SubjectLen`.
            let ret_pred = pred.map_atoms(&mut |a| match a {
                ProofAtom::Const(c) => Some(ReturnAtom::Caller(Atom::KeyConst(c.clone()))),
                ProofAtom::Val(pp) if pp.param_idx == 0 => {
                    Some(ReturnAtom::SubjectVal(pp.path.clone()))
                }
                ProofAtom::Len(pp) if pp.param_idx == 0 => {
                    Some(ReturnAtom::SubjectLen(pp.path.clone()))
                }
                ProofAtom::Val(pp) => {
                    let formal = pp.param_idx.checked_sub(1)?;
                    if pp.is_entry {
                        return entry_snaps
                            .get(&(formal, pp.path.clone()))
                            .map(|(tv, _)| ReturnAtom::Caller(tv.clone()));
                    }
                    let expr = (*arg_by_formal.get(formal)?)?;
                    if let Some(p) = self.project_expr_to_place(env, expr, &pp.path) {
                        return Some(ReturnAtom::Caller(Atom::Val(p)));
                    }
                    // Literal arguments have no place. Retain their value in
                    // a call snapshot, just as for direct return proofs.
                    if !pp.path.is_empty() {
                        return None;
                    }
                    let value =
                        i128::try_from(self.eval_const_int_bound(env.ctx.file, expr)?).ok()?;
                    let dbm = &mut env.flow.refinements.dbm;
                    let snapshot = dbm.fresh_call_snap();
                    dbm.add_eq(snapshot.clone(), Atom::Zero, value);
                    Some(ReturnAtom::Caller(snapshot))
                }
                ProofAtom::Len(pp) => {
                    let formal = pp.param_idx.checked_sub(1)?;
                    if pp.is_entry {
                        return entry_snaps
                            .get(&(formal, pp.path.clone()))
                            .map(|(_, tl)| ReturnAtom::Caller(tl.clone()));
                    }
                    let expr = (*arg_by_formal.get(formal)?)?;
                    let p = self.project_expr_to_place(env, expr, &pp.path)?;
                    Some(ReturnAtom::Caller(Atom::Len(p)))
                }
                ProofAtom::QuantElem => Some(ReturnAtom::Caller(Atom::QuantElem)),
                ProofAtom::QuantIdx => Some(ReturnAtom::Caller(Atom::QuantIdx)),
            });
            if let Some(rp) = ret_pred {
                if !rp.mentions_subject() {
                    if let Some(caller_pred) = rp.map_atoms(&mut |ra| match ra {
                        ReturnAtom::Caller(a) => Some(a.clone()),
                        _ => None,
                    }) {
                        env.flow.refinements.dbm.assume(&caller_pred);
                    }
                } else {
                    return_proofs.push(CallReturnProof {
                        pred: rp,
                        is_payload: post.is_payload,
                    });
                }
            }
        }
        if !return_proofs.is_empty() {
            env.flow
                .refinements
                .call_proofs
                .entry(call_expr)
                .or_default()
                .extend(return_proofs);
        }
    }

    /// Seeds contextual `Callable::preconditions` into an anonymous closure body's DBM.
    pub(crate) fn seed_closure_expected_preconditions(
        &mut self,
        env: &mut Env,
        expected: &crate::Callable,
        param_ids: &[Option<DefinitionId>],
    ) {
        if expected.preconditions.is_empty() {
            return;
        }
        let arg_vals: Vec<ProofArgVal> = param_ids
            .iter()
            .map(|opt| {
                opt.map_or_else(
                    || ProofArgVal::Atom(env.flow.refinements.dbm.fresh_temp()),
                    |id| ProofArgVal::Place(Place::local(id)),
                )
            })
            .collect();
        for pre in &expected.preconditions {
            let Some(ref pred) = pre.pred else { continue };
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Some(inst) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals) {
                scratch.assume(&inst);
                scratch.forget_temps();
                env.flow.refinements.dbm = scratch;
            }
        }
    }

    /// Verifies contextual `Callable::postconditions` at an anonymous closure's body exit.
    pub(crate) fn verify_closure_expected_postconditions(
        &mut self,
        env: &Env,
        expected: &crate::Callable,
        param_ids: &[Option<DefinitionId>],
        body_expr: ExprId,
    ) {
        if env.flags.shadow || expected.postconditions.is_empty() {
            return;
        }
        // Split `if cond { yes } else { no }` so each branch is checked under its narrowed DBM.
        if let Expr::If {
            condition,
            yes,
            no: Some(no),
            ..
        } = self.ast(env.ctx.file).expr(body_expr).value.clone()
            && let Some(cond) = condition.as_single_expr()
        {
            let mut yes_env = env.clone();
            self.relate(&mut yes_env, cond, true);
            if !yes_env.flow.refinements.dbm.unsat {
                self.verify_closure_expected_postconditions(&yes_env, expected, param_ids, yes);
            }
            let mut no_env = env.clone();
            self.relate(&mut no_env, cond, false);
            if !no_env.flow.refinements.dbm.unsat {
                self.verify_closure_expected_postconditions(&no_env, expected, param_ids, no);
            }
            return;
        }
        if let Expr::Block { statements, .. } = self.ast(env.ctx.file).expr(body_expr).value.clone()
            && let Some(tail) = Self::block_tail_expr_if_direct(self.ast(env.ctx.file), &statements)
        {
            self.verify_closure_expected_postconditions(env, expected, param_ids, tail);
            return;
        }
        let body_span = self.ast(env.ctx.file).expr(body_expr).span;
        let mut base = env.flow.refinements.dbm.clone();
        let mut arg_vals = Vec::with_capacity(1 + param_ids.len());
        arg_vals.push(ProofArgVal::Expr(body_expr));
        for opt in param_ids {
            arg_vals.push(opt.map_or_else(
                || ProofArgVal::Atom(base.fresh_temp()),
                |id| ProofArgVal::Place(Place::local(id)),
            ));
        }
        for post in &expected.postconditions {
            // Ok/Some payloads are checked at each return edge, while
            // branch-local facts and the unwrapped payload are available.
            if post.is_payload {
                continue;
            }
            let Some(ref pred) = post.pred else { continue };
            let mut scratch = base.clone();
            if let Some(goal) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals)
                && !scratch.entails(&goal)
            {
                self.error(
                    Code::E0364,
                    body_span,
                    "closure result does not satisfy expected callable static postcondition",
                );
            }
        }
    }

    /// Summarizes simple integer lower/upper bounds on a standalone closure's return expression
    /// into `Callable::postconditions` (e.g., `\x |> Positive -> x + 1` infers `Return >= 2` and `Return == Param(0) + 1`).
    pub(crate) fn summarize_closure_postconditions(
        &self,
        env: &Env,
        param_ids: &[Option<DefinitionId>],
        body_expr: ExprId,
    ) -> Vec<ExportProof> {
        let mut out = Vec::new();
        if !self.is_int_expr(env, body_expr) {
            return out;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        let ret_t = scratch.fresh_temp();
        self.constrain_expr(env.dbm_ctx(), &mut scratch, &ret_t, body_expr);
        let mut conjuncts = Vec::new();
        let ret_atom = ProofAtom::Val(ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        });
        if let Some(lo) = scratch.lb(&ret_t)
            && let Some(neg_lo) = lo.checked_neg()
        {
            conjuncts.push(ProofPred::diff_le(None, Some(ret_atom.clone()), neg_lo));
        }
        if let Some(hi) = scratch.ub(&ret_t) {
            conjuncts.push(ProofPred::diff_le(Some(ret_atom.clone()), None, hi));
        }
        for (idx, opt) in param_ids.iter().enumerate() {
            let Some(pid) = opt else { continue };
            let p_atom = Atom::Val(Place::local(*pid));
            let pa = ProofAtom::Val(ProofPlace {
                param_idx: idx + 1,
                path: Vec::new(),
                is_entry: false,
            });
            if let Some(ub) = scratch.diff_ub(&ret_t, &p_atom) {
                conjuncts.push(ProofPred::diff_le(
                    Some(ret_atom.clone()),
                    Some(pa.clone()),
                    ub,
                ));
            }
            if let Some(lb) = scratch.diff_ub(&p_atom, &ret_t) {
                conjuncts.push(ProofPred::diff_le(Some(pa), Some(ret_atom.clone()), lb));
            }
        }
        if !conjuncts.is_empty() {
            out.push(ExportProof {
                pred: Some(ProofPred::and(conjuncts)),
                fallback: String::new(),
                is_payload: false,
            });
        }
        out
    }

    /// Verifies a list of loop-head invariants (`WhereProof`) against `dbm`, emitting `E0364` on failure.
    pub(crate) fn verify_loop_invariants(
        &mut self,
        env: &mut Env,
        invariants: &[syntax::WhereProof],
        report_span: Span,
        msg_prefix: &str,
    ) {
        if env.flags.shadow || invariants.is_empty() || env.flow.refinements.dbm.unsat {
            return;
        }
        for wp in invariants {
            let (syntax::WhereProofKind::Entry(pred) | syntax::WhereProofKind::Exit(pred)) =
                &wp.kind
            else {
                continue;
            };
            match pred {
                syntax::RefinementPred::Named(path) => {
                    let Some((tf_id, args)) = self.extract_where_proof(path) else {
                        continue;
                    };
                    let arg_vals: Vec<ProofArgVal> =
                        args.into_iter().map(ast_arg_to_proof_val).collect();
                    self.verify_proof_obligation(
                        env,
                        tf_id,
                        &arg_vals,
                        report_span,
                        wp.span,
                        msg_prefix,
                    );
                }
                syntax::RefinementPred::Expr(expr) => {
                    self.verify_expr_predicate(env, *expr, report_span, wp.span, msg_prefix);
                }
                syntax::RefinementPred::Range { .. }
                | syntax::RefinementPred::Lambda { .. }
                | syntax::RefinementPred::In { .. } => {}
            }
        }
    }

    /// Seeds explicit loop-head invariants into `dbm` (hybrid widening / loop-head seeding).
    pub(crate) fn seed_loop_invariants(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        invariants: &[syntax::WhereProof],
    ) {
        if invariants.is_empty() || dbm.unsat {
            return;
        }
        for wp in invariants {
            let (syntax::WhereProofKind::Entry(pred) | syntax::WhereProofKind::Exit(pred)) =
                &wp.kind
            else {
                continue;
            };
            match pred {
                syntax::RefinementPred::Named(path) => {
                    let Some((tf_id, args)) = self.extract_where_proof(path) else {
                        continue;
                    };
                    let arg_vals: Vec<ProofArgVal> =
                        args.into_iter().map(ast_arg_to_proof_val).collect();
                    let mut scratch = dbm.clone();
                    if let Ok(Some(pred)) =
                        self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                    {
                        scratch.assume(&pred);
                        scratch.forget_temps();
                        *dbm = scratch;
                    }
                }
                syntax::RefinementPred::Expr(expr) => {
                    let mut scratch = dbm.clone();
                    if let Some(pred) = self.lower_expr_to_pred(env, &mut scratch, *expr) {
                        scratch.assume(&pred);
                        scratch.forget_temps();
                        *dbm = scratch;
                    }
                }
                syntax::RefinementPred::Range { .. }
                | syntax::RefinementPred::Lambda { .. }
                | syntax::RefinementPred::In { .. } => {}
            }
        }
    }

    /// Detects explicit loop-head invariants that are already directly entailed by the solver
    /// state before seeding (both at loop header and, for `auto_step_unit` loops, at loop exit).
    pub(crate) fn detect_redundant_loop_invariants(
        &mut self,
        env: &Env,
        pre_dbm: &Dbm,
        post_dbm: Option<&Dbm>,
        invariants: &[syntax::WhereProof],
    ) {
        if invariants.is_empty() || pre_dbm.unsat || post_dbm.is_some_and(|d| d.unsat) {
            return;
        }
        let mut probe_env = env.clone();
        probe_env.flags.shadow = true;
        let mut cur_pre = pre_dbm.clone();
        let mut cur_post = post_dbm.cloned();
        for wp in invariants {
            let (syntax::WhereProofKind::Entry(pred) | syntax::WhereProofKind::Exit(pred)) =
                &wp.kind
            else {
                continue;
            };
            let mut scratch_pre = cur_pre.clone();
            let lowered_pre = match pred {
                syntax::RefinementPred::Named(path) => {
                    self.extract_where_proof(path).and_then(|(tf_id, args)| {
                        let arg_vals: Vec<ProofArgVal> =
                            args.into_iter().map(ast_arg_to_proof_val).collect();
                        self.lower_and_instantiate_proof(
                            &probe_env,
                            &mut scratch_pre,
                            tf_id,
                            &arg_vals,
                        )
                        .ok()
                        .flatten()
                    })
                }
                syntax::RefinementPred::Expr(expr) => {
                    self.lower_expr_to_pred(&probe_env, &mut scratch_pre, *expr)
                }
                syntax::RefinementPred::Range { .. }
                | syntax::RefinementPred::Lambda { .. }
                | syntax::RefinementPred::In { .. } => None,
            };
            let Some(p_pre) = lowered_pre else {
                continue;
            };
            let pre_entailed = scratch_pre.entails_direct(&p_pre);
            let mut post_entailed = true;
            if let Some(ref mut cp) = cur_post {
                let mut scratch_post = cp.clone();
                let lowered_post = match pred {
                    syntax::RefinementPred::Named(path) => {
                        self.extract_where_proof(path).and_then(|(tf_id, args)| {
                            let arg_vals: Vec<ProofArgVal> =
                                args.into_iter().map(ast_arg_to_proof_val).collect();
                            self.lower_and_instantiate_proof(
                                &probe_env,
                                &mut scratch_post,
                                tf_id,
                                &arg_vals,
                            )
                            .ok()
                            .flatten()
                        })
                    }
                    syntax::RefinementPred::Expr(expr) => {
                        self.lower_expr_to_pred(&probe_env, &mut scratch_post, *expr)
                    }
                    syntax::RefinementPred::Range { .. }
                    | syntax::RefinementPred::Lambda { .. }
                    | syntax::RefinementPred::In { .. } => None,
                };
                if let Some(p_post) = lowered_post {
                    if !scratch_post.entails_direct(&p_post) {
                        post_entailed = false;
                        scratch_post.assume(&p_post);
                        scratch_post.forget_temps();
                        *cp = scratch_post;
                    }
                } else {
                    post_entailed = false;
                }
            }
            if pre_entailed && post_entailed {
                self.proofs.redundant_loop_invariants.insert(wp.span);
            } else if !pre_entailed {
                scratch_pre.assume(&p_pre);
                scratch_pre.forget_temps();
                cur_pre = scratch_pre;
            }
        }
    }

    pub(crate) fn format_dbm_atom(&self, atom: &Atom) -> Option<String> {
        let fmt_place = |p: &Place| {
            let root = if p.root == DefinitionId::SYNTHETIC {
                "value"
            } else {
                self.hir.definition(p.root).name.value.as_str()
            };
            p.format_with(root)
        };
        match atom {
            Atom::Val(p) => Some(fmt_place(p)),
            Atom::Len(p) => Some(format!("len({})", fmt_place(p))),
            Atom::EntryVal(p) => Some(format!("pre({})", fmt_place(p))),
            Atom::EntryLen(p) => Some(format!("len(pre({}))", fmt_place(p))),
            _ => None,
        }
    }

    pub(crate) fn attach_proof_failure_notes(
        &self,
        frame: Option<&crate::env::ScopeState>,
        diag: &mut Diagnostic,
        dbm: &Dbm,
        goal: &ProofPred<Atom>,
    ) {
        if dbm.at_atom_budget() {
            *diag = diag.clone().with_note(format!(
                "solver atom budget reached ({}/{}); extract a helper or add a `let x |> ...` checkpoint",
                dbm.atom_count(),
                crate::solver::MAX_DBM_ATOMS,
            ));
            return;
        }
        if let Some(ce) = dbm.extract_counterexample(goal) {
            let parts: Vec<String> = ce
                .iter()
                .filter_map(|(a, v)| self.format_dbm_atom(a).map(|name| format!("{name} = {v}")))
                .collect();
            if !parts.is_empty() {
                *diag = diag
                    .clone()
                    .with_note(format!("counterexample: {}", parts.join(", ")));
            }
        }
        let known = dbm.relevant_facts(goal, |a| self.format_dbm_atom(a));
        if !known.is_empty() {
            *diag = diag
                .clone()
                .with_note(format!("known here: {}", known.join(", ")));
        }
        if let Some(frame) = frame
            && (!frame.loop_invalidated_lens.is_empty() || !frame.loop_invalidated_vals.is_empty())
        {
            use crate::env::LoopInvalidationReason;
            let mut noted_lens = std::collections::HashSet::new();
            let mut noted_vals = std::collections::HashSet::new();
            for atom in dbm.goal_visible_atoms(goal) {
                match atom {
                    Atom::Len(p) => {
                        if let Some(&reason) = frame.loop_invalidated_lens.get(&p.root)
                            && noted_lens.insert(p.root)
                            && p.root != DefinitionId::SYNTHETIC
                        {
                            let name = &self.hir.definition(p.root).name.value;
                            let note = match reason {
                                LoopInvalidationReason::Mutated => format!(
                                    "len({name}) may change in enclosing loop; preserve it with a loop `where` invariant or re-check bounds"
                                ),
                                LoopInvalidationReason::OpenCall => format!(
                                    "len({name}) was invalidated by an effectful or opaque call in enclosing loop"
                                ),
                            };
                            *diag = diag.clone().with_note(note);
                        }
                    }
                    Atom::Val(p) => {
                        if let Some(&reason) = frame.loop_invalidated_vals.get(&p.root)
                            && noted_vals.insert(p.root)
                            && p.root != DefinitionId::SYNTHETIC
                        {
                            let name = &self.hir.definition(p.root).name.value;
                            let note = match reason {
                                LoopInvalidationReason::Mutated => format!(
                                    "`{name}` is mutated in enclosing loop; preserve its bound with a loop `where` invariant"
                                ),
                                LoopInvalidationReason::OpenCall => format!(
                                    "`{name}` was invalidated by an effectful or opaque call in enclosing loop"
                                ),
                            };
                            *diag = diag.clone().with_note(note);
                        }
                    }
                    _ => {}
                }
            }
        }
        if diag.code == Some(lang_source::diag::Code::E0364) && diag.help().is_empty() {
            *diag = diag.clone().with_help(
                "strengthen parameter refinements or signature `where` preconditions instead of inserting ad-hoc fallback branches",
            );
        }
    }

    pub(super) fn lower_export_arg_ast(
        &mut self,
        file: FileId,
        arg: ProofAstArg,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<TfLocal> {
        match arg {
            ProofAstArg::ConstDef(id) => self.static_constant_value(id).and_then(|v| match v {
                crate::Value::Int(n) => num_traits::ToPrimitive::to_i128(n)
                    .map(|c| TfLocal::Lin(super::LinExpr::Const(c))),
                crate::Value::Bool(b) => Some(TfLocal::Pred(if *b {
                    ProofPred::True
                } else {
                    ProofPred::False
                })),
                crate::Value::Str(s) => Some(TfLocal::Const(crate::solver::KeyConst::Str(
                    s.as_str().into(),
                ))),
                crate::Value::F64(f) => Some(TfLocal::Const(crate::solver::KeyConst::F64(*f))),
                _ => None,
            }),
            ProofAstArg::Int(value) => Some(TfLocal::Lin(super::LinExpr::Const(value))),
            ProofAstArg::Len(expr) => {
                let p = self.lower_tf_place(file, expr, locals)?;
                Some(TfLocal::Lin(super::LinExpr::Pos {
                    atom: ProofAtom::Len(p),
                    offset: 0,
                }))
            }
            ProofAstArg::TypeFnRef(id) => Some(TfLocal::TypeFnRef(id)),
            ProofAstArg::Type(tfile, ty_id) => {
                let mut tenv = Env::new(tfile, self.hir.module_scope(tfile));
                tenv.ctx.phase = crate::check::Phase::TypeEval;
                tenv.flags.shadow = true;
                let resolved = self.type_expr(&mut tenv, ty_id);
                Some(TfLocal::Type(self.normalize(&resolved)))
            }
            ProofAstArg::Range { lo, hi, inclusive } => {
                let is_float = lo.into_iter().chain(hi).any(|b| {
                    self.types
                        .get(&self.ast(file).expr(b).span)
                        .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                });
                let lo_tf = lo
                    .and_then(|e| self.lower_export_arg_ast(file, ProofAstArg::Expr(e), locals))
                    .map(Box::new);
                let hi_tf = hi
                    .and_then(|e| self.lower_export_arg_ast(file, ProofAstArg::Expr(e), locals))
                    .map(Box::new);
                Some(TfLocal::Range {
                    lo: lo_tf,
                    hi: hi_tf,
                    inclusive,
                    is_float,
                })
            }
            ProofAstArg::Expr(expr) => {
                if matches!(
                    self.ast(file).expr(expr).value,
                    Expr::Closure { .. } | Expr::Block { .. }
                ) {
                    return self
                        .lower_tf_arg_with_types(
                            file,
                            expr,
                            locals,
                            &HashMap::new(),
                            &mut std::collections::HashSet::new(),
                        )
                        .ok();
                }
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = self.ast(file).expr(expr).value
                {
                    let is_float = start.into_iter().chain(end).any(|b| {
                        self.types
                            .get(&self.ast(file).expr(b).span)
                            .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                    });
                    let lo = match start {
                        Some(e) => Some(Box::new(self.lower_export_arg(file, e, locals)?)),
                        None => None,
                    };
                    let hi = match end {
                        Some(e) => Some(Box::new(self.lower_export_arg(file, e, locals)?)),
                        None => None,
                    };
                    return Some(TfLocal::Range {
                        lo,
                        hi,
                        inclusive,
                        is_float,
                    });
                }
                self.lower_export_arg(file, expr, locals)
            }
        }
    }

    pub(super) fn lower_export_arg(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<TfLocal> {
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Some(TfLocal::Place(place));
        }
        if let Ok(lin) = self.lower_tf_lin(file, expr, locals) {
            return Some(TfLocal::Lin(lin));
        }
        let mut stack = HashSet::new();
        if let Ok(pred) = self.lower_tf_bool(file, expr, locals, &mut stack) {
            return Some(TfLocal::Pred(pred));
        }
        self.lower_tf_key_const(file, expr).map(TfLocal::Const)
    }
}
