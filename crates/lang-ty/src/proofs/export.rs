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
    dbm::{Atom, Dbm, PathStep, Place, ProofAtom, ProofPlace, ProofPred},
};

use super::{
    CallReturnProof, ExportProof, ProofArgVal, ReturnAtom, ReturnPredExt, TfLocal,
    ast_arg_to_proof_val,
};

impl Checker<'_> {
    /// Collects canonical `.rili` exported parameter and return static proofs for a function.
    pub(crate) fn export_signature_proofs(
        &mut self,
        file: FileId,
        signature: &syntax::Signature,
        result_ty: &Ty,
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
        let resolved_params = signature
            .params
            .iter()
            .map(|p| {
                p.name
                    .as_ref()
                    .and_then(|n| self.resolve(n.span))
                    .and_then(|id| self.bindings.get(&id).cloned())
            })
            .collect::<Vec<_>>();
        for (idx, param) in signature.params.iter().enumerate() {
            let subject_place = ProofPlace {
                param_idx: idx,
                path: Vec::new(),
                is_entry: false,
            };
            let subject = TfLocal::Place(subject_place.clone());
            for guard in &param.guards {
                if self.hir.resolve_static_proof_guard(guard).is_none() {
                    continue;
                }
                param_proofs.push(self.export_single_guard(
                    file,
                    guard,
                    subject.clone(),
                    &param_locals,
                    false,
                ));
            }
            if let Some(Some(pty)) = resolved_params.get(idx) {
                self.export_ty_refinements(
                    pty,
                    &subject_place,
                    &param_locals,
                    false,
                    &mut param_proofs,
                );
            }
        }

        for wp in &signature.where_proofs {
            if !wp.is_exit {
                match &wp.pred {
                    syntax::RefinementPred::Named(path)
                        if self.hir.resolve_static_proof_guard(path).is_some() =>
                    {
                        param_proofs.push(self.export_where_proof(file, path, &param_locals));
                    }
                    syntax::RefinementPred::Expr(expr) => {
                        let pred = self
                            .lower_tf_bool(file, *expr, &param_locals, &mut HashSet::new())
                            .ok();
                        let fallback = if pred.is_none() {
                            self.ast_expr_fingerprint(file, *expr)
                        } else {
                            String::new()
                        };
                        param_proofs.push(ExportProof {
                            pred,
                            fallback,
                            is_payload: false,
                        });
                    }
                    _ => {}
                }
            }
        }

        let norm_res = self.normalize(result_ty);
        let is_fallible_return = norm_res.is_option(self.hir)
            || norm_res.is_result(self.hir)
            || signature.result.is_some_and(|res| {
                matches!(
                    &self.ast(file).ty(res).value,
                    Type::Option(_) | Type::Result(_, _)
                )
            });

        let mut return_proofs = Vec::new();
        let ret_place = ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        };
        let ret_subject = TfLocal::Place(ret_place.clone());
        for guard in &signature.guards {
            if self.hir.resolve_static_proof_guard(guard).is_none() {
                continue;
            }
            return_proofs.push(self.export_single_guard(
                file,
                guard,
                ret_subject.clone(),
                &return_locals,
                is_fallible_return,
            ));
        }
        self.export_ty_refinements(
            &norm_res,
            &ret_place,
            &return_locals,
            false,
            &mut return_proofs,
        );
        for wp in &signature.where_proofs {
            if wp.is_exit {
                match &wp.pred {
                    syntax::RefinementPred::Named(path)
                        if self.hir.resolve_static_proof_guard(path).is_some() =>
                    {
                        return_proofs.push(self.export_where_proof(file, path, &return_locals));
                    }
                    syntax::RefinementPred::Expr(expr) => {
                        let pred = self
                            .lower_tf_bool(file, *expr, &return_locals, &mut HashSet::new())
                            .ok();
                        let fallback = if pred.is_none() {
                            self.ast_expr_fingerprint(file, *expr)
                        } else {
                            String::new()
                        };
                        return_proofs.push(ExportProof {
                            pred,
                            fallback,
                            is_payload: false,
                        });
                    }
                    _ => {}
                }
            }
        }
        (param_proofs, return_proofs)
    }

    pub(crate) fn collect_export_proofs(
        &mut self,
        file: FileId,
        fn_id: DefinitionId,
        fun: &syntax::Function,
    ) {
        let result_ty = self
            .callables
            .get(&fn_id)
            .map(|c| c.result.clone())
            .unwrap_or(Ty::Unknown);
        let (param_proofs, return_proofs) =
            self.export_signature_proofs(file, &fun.signature, &result_ty);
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
        file: FileId,
        type_id: DefinitionId,
        decl: &syntax::TypeDecl,
    ) {
        let mut proofs = Vec::new();
        let empty = HashMap::new();
        let subject_place = ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        };
        for guard in &decl.guards {
            if self.hir.resolve_static_proof_guard(guard).is_none() {
                continue;
            }
            let subject = TfLocal::Place(subject_place.clone());
            proofs.push(self.export_single_guard(file, guard, subject, &empty, false));
        }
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
        if let ProofArgVal::Expr(expr_id) = subject
            && let Some(rep) = self.representation(env, adt)
            && matches!(self.normalize(&rep), Ty::Refined(..) | Ty::Literal(_))
        {
            self.verify_ty_refinements(
                env,
                expr_id,
                &rep,
                report_span,
                "constructor payload does not satisfy type invariant",
            );
        }
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return;
        };
        if decl.guards.is_empty() {
            return;
        }
        let guards = decl.guards.clone();
        let empty_formals = HashMap::new();
        let mut all_ok = true;
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(&guard) else {
                continue;
            };
            let guard_span = guard.span;
            let mut scratch = env.flow.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(subject.clone());
            let mut extra_ok = true;
            for opt in extra {
                let Some(guard_arg_expr) = opt else {
                    arg_vals.push(ProofArgVal::Const(0));
                    continue;
                };
                match self.eval_callee_guard_arg(env, def_file, guard_arg_expr, &empty_formals) {
                    Some(val) => arg_vals.push(val),
                    None => {
                        extra_ok = false;
                        break;
                    }
                }
            }
            if !extra_ok {
                all_ok = false;
                let diag = Diagnostic::error(
                    Code::E0323,
                    report_span,
                    format!(
                        "constructor payload does not satisfy type invariant '{}'",
                        self.hir.definition(tf_id).name.value
                    ),
                )
                .with_label(guard_span, "required by this type invariant");
                self.diagnostics.push(diag);
                continue;
            }
            let ok = self.verify_proof_obligation_with_scratch_code(
                env,
                &mut scratch,
                tf_id,
                &arg_vals,
                super::ProofReport {
                    report_span,
                    guard_span,
                    msg_prefix: "constructor payload does not satisfy type invariant",
                    failure_code: Code::E0323,
                },
            );
            if !ok {
                all_ok = false;
            }
        }
        if all_ok {
            self.proofs.proved_ops.insert(report_span);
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
                if adt.kind == crate::AdtKind::Opaque
                    && !adt.is_transparent_in(self.hir, env.ctx.scope)
                {
                    return;
                }
                let rep = if matches!(adt.kind, crate::AdtKind::Nominal | crate::AdtKind::Opaque) {
                    self.representation(env, &adt)
                } else {
                    None
                };
                if self.has_type_invariants(adt.definition) {
                    let is_composite_rep = matches!(
                        rep.as_ref().map(|r| self.normalize(r)),
                        Some(Ty::Record(..) | Ty::Tuple(_))
                    );
                    let mut inner_place = place.clone();
                    inner_place.path.push(PathStep::Inner);
                    let targets: Vec<Place> = if is_composite_rep {
                        vec![place.clone(), inner_place.clone()]
                    } else {
                        vec![inner_place.clone()]
                    };
                    let def = self.hir.definition(adt.definition);
                    if let Some(stmt) = def.stmt {
                        let def_file = def.name.span.file;
                        let guards = match &self.ast(def_file).stmt(stmt).value.kind {
                            StmtKind::Type(decl) => decl.guards.clone(),
                            _ => Vec::new(),
                        };
                        let empty_formals = HashMap::new();
                        for guard in guards {
                            let Some((tf_id, extra)) = self.extract_static_proof_guard(&guard)
                            else {
                                continue;
                            };
                            for target in &targets {
                                if env.flow.refinements.dbm.atom_count() >= 56 {
                                    break;
                                }
                                let mut scratch = env.flow.refinements.dbm.clone();
                                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                                arg_vals.push(ProofArgVal::Place(target.clone()));
                                let mut ok = true;
                                for opt in &extra {
                                    if let Some(e) = opt {
                                        if let Some(v) = self.eval_callee_guard_arg(
                                            env,
                                            def_file,
                                            *e,
                                            &empty_formals,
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
                                if ok
                                    && let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                        env,
                                        &mut scratch,
                                        tf_id,
                                        &arg_vals,
                                    )
                                {
                                    scratch.assume(&pred);
                                    scratch.forget_temps();
                                    env.flow.refinements.dbm = scratch;
                                }
                            }
                        }
                    }
                }
                if let Some(rep_ty) = rep
                    && seen.insert(adt.definition)
                {
                    let rep_norm = self.normalize(&rep_ty);
                    match &rep_norm {
                        Ty::Record(fields, _) => {
                            for (fname, m) in fields {
                                let mut sub = place.clone();
                                sub.path.push(PathStep::Field(fname.clone()));
                                self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                            }
                        }
                        Ty::Tuple(items) => {
                            for (i, m) in items.iter().enumerate() {
                                let mut sub = place.clone();
                                sub.path.push(PathStep::Tuple(i));
                                self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                            }
                        }
                        Ty::Adt(_) => {
                            let mut sub = place.clone();
                            sub.path.push(PathStep::Inner);
                            self.seed_type_invariants_rec(env, &sub, &rep_norm, depth + 1, seen);
                        }
                        Ty::Refined(..) | Ty::Literal(_) => {
                            let mut sub = place.clone();
                            sub.path.push(PathStep::Inner);
                            self.seed_ty_refinements(env, &sub, &rep_norm);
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
                    sub.path.push(PathStep::Field(fname));
                    self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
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

    fn ast_expr_fingerprint(&self, file: FileId, expr: ExprId) -> String {
        let span = self.ast(file).expr(expr).span;
        let tokens: Vec<_> = self.hir.file(file).token_text(span).collect();
        tokens.join(" ")
    }

    pub(crate) fn export_single_guard(
        &mut self,
        file: FileId,
        guard: &syntax::Path,
        subject: TfLocal,
        locals: &HashMap<DefinitionId, TfLocal>,
        is_fallible_return: bool,
    ) -> ExportProof {
        if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) {
            let mut tf_args = Vec::with_capacity(1 + extra.len());
            tf_args.push(subject);
            let mut all_lowered = true;
            for opt in extra {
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
                let is_payload = is_fallible_return && pred.mentions_param0();
                return ExportProof {
                    pred: Some(pred),
                    fallback: String::new(),
                    is_payload,
                };
            }
        }
        let span = guard.span;
        let head = self
            .extract_static_proof_guard(guard)
            .map(|(tf_id, _)| self.hir.export_name(tf_id))
            .unwrap_or_default();
        let tokens: Vec<_> = self.hir.file(file).token_text(span).collect();
        ExportProof {
            pred: None,
            fallback: format!("{head}:{}", tokens.join(" ")),
            is_payload: is_fallible_return,
        }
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
        let arg_vals: Vec<ProofArgVal> = arg_by_formal
            .iter()
            .map(|opt| opt.map_or(ProofArgVal::Const(0), ProofArgVal::Expr))
            .collect();
        for pre in &call.preconditions {
            let Some(ref pred) = pre.pred else { continue };
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Some(goal) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals)
                && !scratch.entails(&goal)
            {
                self.error(
                    Code::E0323,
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
                    let p = self.project_expr_to_place(env, expr, &pp.path)?;
                    Some(ReturnAtom::Caller(Atom::Val(p)))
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
                .insert(call_expr, return_proofs);
        }
    }

    /// Seeds contextual `Callable::preconditions` into an anonymous closure body's DBM.
    pub(crate) fn seed_closure_expected_preconditions(
        &self,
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
                opt.map_or(ProofArgVal::Const(0), |id| {
                    ProofArgVal::Place(Place::local(id))
                })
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
            && let Some(&last) = statements.last()
            && let StmtKind::Expr(tail) = self.ast(env.ctx.file).stmt(last).value.kind
        {
            self.verify_closure_expected_postconditions(env, expected, param_ids, tail);
            return;
        }
        let body_span = self.ast(env.ctx.file).expr(body_expr).span;
        let mut arg_vals = Vec::with_capacity(1 + param_ids.len());
        arg_vals.push(ProofArgVal::Expr(body_expr));
        for opt in param_ids {
            arg_vals.push(opt.map_or(ProofArgVal::Const(0), |id| {
                ProofArgVal::Place(Place::local(id))
            }));
        }
        for post in &expected.postconditions {
            if post.is_payload {
                continue;
            }
            let Some(ref pred) = post.pred else { continue };
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Some(goal) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals)
                && !scratch.entails(&goal)
            {
                self.error(
                    Code::E0323,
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

    /// Verifies a list of loop-head invariants (`WhereProof`) against `dbm`, emitting `E0323` on failure.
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
            match &wp.pred {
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
                syntax::RefinementPred::Range { .. } => {}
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
            match &wp.pred {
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
                    if let Some(pred) = self.lower_expr_to_pred(env.dbm_ctx(), &mut scratch, *expr)
                    {
                        scratch.assume(&pred);
                        scratch.forget_temps();
                        *dbm = scratch;
                    }
                }
                syntax::RefinementPred::Range { .. } => {}
            }
        }
    }

    pub(super) fn format_dbm_atom(&self, atom: &Atom) -> Option<String> {
        let fmt_place = |p: &Place| p.format_with(&self.hir.definition(p.root).name.value);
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
        diag: &mut Diagnostic,
        dbm: &Dbm,
        goal: &ProofPred<Atom>,
    ) {
        if dbm.at_atom_budget() {
            *diag = diag.clone().with_note(format!(
                "solver atom budget reached ({}/{}); extract a helper or add a `let x |> ...` checkpoint",
                dbm.atom_count(),
                crate::dbm::MAX_DBM_ATOMS,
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
    }

    pub(super) fn lower_export_arg_ast(
        &mut self,
        file: FileId,
        arg: ProofAstArg,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<TfLocal> {
        match arg {
            ProofAstArg::TypeFnRef(id) => Some(TfLocal::TypeFnRef(id)),
            ProofAstArg::Expr(expr) => {
                if matches!(self.ast(file).expr(expr).value, Expr::Closure { .. }) {
                    return Some(TfLocal::Closure(file, expr));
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
                            .is_some_and(|t| t.erased_base() == Ty::F64)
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
