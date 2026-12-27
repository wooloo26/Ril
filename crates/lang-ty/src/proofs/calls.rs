use std::collections::{HashMap, HashSet};

use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind};

use crate::{
    ProofAstArg, Ty,
    check::{Checker, Env},
    solver::{Atom, Place, ProofPlace, ProofPred},
};

use super::{
    CallReturnProof, CallerArgRef, FalliblePayload, ProofArgVal, ReturnAtom, ReturnPredExt,
    TfLocal, ast_arg_to_proof_val, instantiate_call_return_pred, instantiate_return_proof_pred,
};

impl Checker<'_> {
    pub(crate) fn verify_fn_return_proofs(
        &mut self,
        env: &mut Env,
        expr: Option<ExprId>,
        report_span: Span,
    ) {
        if env.flags.shadow {
            return;
        }
        if let Some(handler_ret) = env.fn_ctx.active_handler_return_proofs.clone() {
            if let Some(e) = expr {
                let e_span = self.ast(env.ctx.file).expr(e).span;
                if self.types.get(&e_span).is_some_and(|t| *t == Ty::Never) {
                    return;
                }
                self.verify_op_return_proof_expr(
                    env,
                    &handler_ret,
                    e,
                    report_span,
                    "effect handler return value does not satisfy static proof",
                );
            }
            return;
        }
        let refined_return_ty = env.fn_ctx.expected_return.as_ref().and_then(|r| {
            let norm = self.normalize(r);
            matches!(norm, Ty::Refined(..) | Ty::Literal(_)).then_some(norm)
        });
        if env.fn_ctx.return_proofs.is_empty()
            && env.fn_ctx.exit_where_proofs.is_empty()
            && refined_return_ty.is_none()
        {
            return;
        }
        if let Some(e) = expr {
            let e_span = self.ast(env.ctx.file).expr(e).span;
            if self.types.get(&e_span).is_some_and(|t| *t == Ty::Never) {
                return;
            }
        }
        // Apply active `defer` mutations onto a copy of `env` BEFORE checking return proofs,
        // because `defer` blocks execute after evaluating the return expression and before
        // returning to the caller.
        let mut exit_env = env.clone();
        let defers = exit_env.frame.active_defers.clone();
        for defer_expr in defers {
            self.invalidate_loop_mutations(&mut exit_env, defer_expr);
        }

        let is_fallible_return = exit_env.fn_ctx.expected_return.as_ref().is_some_and(|r| {
            let norm = self.normalize(r);
            norm.is_option(self.hir) || norm.is_result(self.hir)
        });

        let return_proofs = exit_env.fn_ctx.return_proofs.clone();
        for guard in return_proofs {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(&guard) else {
                continue;
            };
            let guard_span = guard.span;
            let lowered_opt = if !self.tf_needs_call_specialization(tf_id) {
                self.lower_type_fn(tf_id).ok()
            } else {
                None
            };
            // Case 1: Subject-independent unconditional postcondition (e.g. `Always<cond>`).
            // Checked unconditionally on every return path (including `None` / `Err` / implicit `()`).
            if let Some(ref lowered) = lowered_opt
                && !lowered.pred.mentions_param0()
            {
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Const(0));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
                let mut scratch = exit_env.flow.refinements.dbm.clone();
                let ok = self
                    .instantiate_proof_pred(&exit_env, &mut scratch, &lowered.pred, &arg_vals)
                    .is_some_and(|goal| scratch.entails(&goal));
                if !ok {
                    let tf_name = self.hir.definition(tf_id).name.value.clone();
                    let mut diag = Diagnostic::error(
                        Code::E0323,
                        report_span,
                        format!("function exit does not satisfy static proof '{tf_name}'"),
                    );
                    if !self.hir.is_stdlib_file(guard_span.file) {
                        diag = diag.with_label(guard_span, "required by this static proof");
                    }
                    self.diagnostics.push(diag);
                }
                continue;
            }
            let Some(ret_expr) = expr else { continue };
            // Case 2: Boolean-subject return proof (e.g. `Implies<cond>`, `Iff<cond>`, custom bool TFs).
            if let Some(ref lowered) = lowered_opt
                && lowered.pred.mentions_param0_as_bool()
            {
                let goal_true = lowered.pred.subst_param0_bool(true);
                let goal_false = lowered.pred.subst_param0_bool(false);
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Const(0));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
                let tf_name = self.hir.definition(tf_id).name.value.clone();
                if goal_true != ProofPred::True {
                    let mut true_env = exit_env.clone();
                    self.relate(&mut true_env, ret_expr, true);
                    let mut true_scratch = true_env.flow.refinements.dbm.clone();
                    let direct_true_ok = self
                        .instantiate_proof_pred(&true_env, &mut true_scratch, &goal_true, &arg_vals)
                        .is_some_and(|p| true_scratch.entails(&p));
                    let true_ok = if direct_true_ok {
                        true
                    } else {
                        let mut cp_scratch = exit_env.flow.refinements.dbm.clone();
                        if let Some(inst_ret) =
                            self.lower_expr_to_pred(&exit_env, &mut cp_scratch, ret_expr)
                            && let Some(inst_true) = self.instantiate_proof_pred(
                                &exit_env,
                                &mut cp_scratch,
                                &goal_true,
                                &arg_vals,
                            )
                        {
                            cp_scratch.entails_under(&inst_ret, &inst_true)
                        } else {
                            false
                        }
                    };
                    if !true_ok {
                        let mut diag = Diagnostic::error(
                            Code::E0323,
                            report_span,
                            format!("true return path does not satisfy static proof '{tf_name}'"),
                        );
                        if !self.hir.is_stdlib_file(guard_span.file) {
                            diag = diag.with_label(guard_span, "required by this static proof");
                        }
                        self.diagnostics.push(diag);
                    }
                }
                if goal_false != ProofPred::True {
                    let mut false_env = exit_env.clone();
                    self.relate(&mut false_env, ret_expr, false);
                    let mut false_scratch = false_env.flow.refinements.dbm.clone();
                    let direct_false_ok = self
                        .instantiate_proof_pred(
                            &false_env,
                            &mut false_scratch,
                            &goal_false,
                            &arg_vals,
                        )
                        .is_some_and(|p| false_scratch.entails(&p));
                    // Contrapositive check: `!ret => goal_false` is equivalent to `!goal_false => ret`,
                    // preserving conjunctive `&&` facts without lossy negation join.
                    let false_ok = if direct_false_ok {
                        true
                    } else {
                        let mut cp_scratch = exit_env.flow.refinements.dbm.clone();
                        if let Some(inst_ret) =
                            self.lower_expr_to_pred(&exit_env, &mut cp_scratch, ret_expr)
                            && let Some(inst_false) = self.instantiate_proof_pred(
                                &exit_env,
                                &mut cp_scratch,
                                &goal_false,
                                &arg_vals,
                            )
                        {
                            cp_scratch.entails_under(&inst_false.negate(), &inst_ret)
                        } else {
                            false
                        }
                    };
                    if !false_ok {
                        let mut diag = Diagnostic::error(
                            Code::E0323,
                            report_span,
                            format!("false return path does not satisfy static proof '{tf_name}'"),
                        );
                        if !self.hir.is_stdlib_file(guard_span.file) {
                            diag = diag.with_label(guard_span, "required by this static proof");
                        }
                        self.diagnostics.push(diag);
                    }
                }
                continue;
            }
            let subject_expr = if is_fallible_return {
                match self.extract_fallible_return_payload(&exit_env, ret_expr) {
                    FalliblePayload::Vacuous => continue, // `None` / `Err(...)` satisfies payload proof vacuously
                    FalliblePayload::Payload(inner) => inner,
                    FalliblePayload::PassThrough(whole) => {
                        // Returning a fallible expression directly (e.g., `return other_fn()`):
                        // check if `whole` already carries the payload proof!
                        if self.fallible_expr_entails_return_proof(
                            &mut exit_env,
                            whole,
                            tf_id,
                            &extra,
                        ) {
                            continue;
                        }
                        whole
                    }
                }
            } else {
                ret_expr
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(subject_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                &mut exit_env,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                "return value does not satisfy static proof",
            );
        }

        if let Some(expected_ret) = exit_env.fn_ctx.expected_return.clone()
            && let Some(ret_expr) = expr
        {
            self.verify_ty_refinements(
                &mut exit_env,
                ret_expr,
                &expected_ret,
                report_span,
                "return value does not satisfy refined type",
            );
        }

        let exit_where_proofs = exit_env.fn_ctx.exit_where_proofs.clone();
        for pred in exit_where_proofs {
            match pred {
                syntax::RefinementPred::Named(guard) => {
                    let Some((tf_id, args)) = self.extract_where_proof(&guard) else {
                        continue;
                    };
                    let arg_vals: Vec<ProofArgVal> =
                        args.into_iter().map(ast_arg_to_proof_val).collect();
                    self.verify_proof_obligation(
                        &mut exit_env,
                        tf_id,
                        &arg_vals,
                        report_span,
                        guard.span,
                        "function exit does not satisfy static proof",
                    );
                }
                syntax::RefinementPred::Expr(pred_expr) => {
                    let pred_span = self.ast(exit_env.ctx.file).expr(pred_expr).span;
                    self.verify_expr_predicate(
                        &mut exit_env,
                        pred_expr,
                        report_span,
                        pred_span,
                        "function exit does not satisfy where predicate",
                    );
                }
                syntax::RefinementPred::Range { .. } | syntax::RefinementPred::Lambda { .. } => {}
            }
        }
    }

    pub(super) fn extract_fallible_return_payload(
        &self,
        env: &Env,
        expr: ExprId,
    ) -> FalliblePayload {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            Expr::Path(path) if path.segments.last().is_some_and(|s| s.name.value == "None") => {
                FalliblePayload::Vacuous
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(seg) = path.segments.last()
                {
                    match seg.name.value.as_str() {
                        "Err" => return FalliblePayload::Vacuous,
                        "Some" | "Ok" => {
                            if let [arg] = args.as_slice() {
                                return FalliblePayload::Payload(arg.value);
                            }
                        }
                        _ => {}
                    }
                }
                FalliblePayload::PassThrough(expr)
            }
            _ => FalliblePayload::PassThrough(expr),
        }
    }

    pub(super) fn fallible_expr_entails_return_proof(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        tf_id: DefinitionId,
        extra: &[Option<ProofAstArg>],
    ) -> bool {
        let Some(call_proofs) = env.flow.refinements.call_proofs.get(&expr).cloned() else {
            return false;
        };
        let mut scratch = env.flow.refinements.dbm.clone();
        let temp_atom = scratch.fresh_temp();
        for cp in &call_proofs {
            if !cp.is_payload {
                continue;
            }
            if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                ReturnAtom::SubjectVal(p) if p.is_empty() => Some(temp_atom.clone()),
                ReturnAtom::SubjectLen(p) if p.is_empty() => Some(temp_atom.clone()),
                ReturnAtom::Caller(a) => Some(a.clone()),
                _ => None,
            }) {
                scratch.assume(&pred);
            }
        }
        let mut arg_vals = Vec::with_capacity(1 + extra.len());
        arg_vals.push(ProofArgVal::Atom(temp_atom));
        for opt in extra {
            arg_vals.push(ast_arg_to_proof_val(*opt));
        }
        self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            .ok()
            .flatten()
            .is_some_and(|goal| scratch.entails(&goal))
    }

    // -------------------------------------------------------------------------
    // 5. Call-Site Precondition Checking & Postcondition Seeding
    // -------------------------------------------------------------------------

    fn resolve_callee_proof_ty(
        &mut self,
        tfile: FileId,
        ty_id: syntax::TypeId,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
    ) -> Ty {
        let mut tenv = Env::new(tfile, self.hir.module_scope(tfile));
        tenv.ctx.phase = crate::check::Phase::TypeEval;
        tenv.flags.shadow = true;
        tenv.generics_mut()
            .values
            .extend(generics.iter().map(|(&k, v)| (k, v.clone())));
        let resolved = self.type_expr(&mut tenv, ty_id);
        self.normalize(&resolved)
    }

    pub(crate) fn check_call_param_proofs(
        &mut self,
        env: &mut Env,
        callee_id: DefinitionId,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) {
        if env.flags.shadow {
            return;
        }
        let def = self.hir.definition(callee_id);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return;
        };
        let params = fun.signature.params.clone();
        let entry_where_proofs = self.where_proofs_of(&fun.signature, false);

        // Build formal DefinitionId -> caller ExprId mapping (handles named arg reordering!).
        let mut formal_to_caller: HashMap<DefinitionId, ExprId> = HashMap::new();
        for (idx, param) in params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(fid) = self.resolve(name.span)
                && let Some(Some(arg_expr)) = arg_by_formal.get(idx)
            {
                formal_to_caller.insert(fid, *arg_expr);
            }
        }

        let failure_code = Code::E0323;
        let mut all_ok = true;
        let mut had_static_proof = false;
        for (idx, param) in params.iter().enumerate() {
            if param.is_meta {
                continue;
            }
            let Some(Some(subject_expr)) = arg_by_formal.get(idx) else {
                continue;
            };
            for (tf_id, extra, guard_span) in self.param_static_proofs(def_file, param) {
                had_static_proof = true;
                let arg_span = self.ast(env.ctx.file).expr(*subject_expr).span;
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Expr(*subject_expr));
                // Lower extra guard expressions in `def_file` context, mapping formal params to caller exprs!
                let mut scratch = env.flow.refinements.dbm.clone();
                let mut extra_ok = true;
                for opt in extra {
                    let Some(guard_arg_expr) = opt else {
                        arg_vals.push(ProofArgVal::Const(0));
                        continue;
                    };
                    if let ProofAstArg::Type(tfile, ty_id) = guard_arg_expr {
                        arg_vals.push(ProofArgVal::ResolvedType(
                            self.resolve_callee_proof_ty(tfile, ty_id, generics),
                        ));
                        continue;
                    }
                    match self.eval_callee_guard_arg(
                        env,
                        def_file,
                        guard_arg_expr,
                        &formal_to_caller,
                    ) {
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
                        failure_code,
                        arg_span,
                        format!(
                            "argument does not satisfy static proof '{}'",
                            self.hir.definition(tf_id).name.value
                        ),
                    )
                    .with_label(guard_span, "required by this static proof");
                    self.diagnostics.push(diag);
                    continue;
                }
                let ok = self.verify_proof_obligation_with_scratch_code(
                    env,
                    &mut scratch,
                    tf_id,
                    &arg_vals,
                    super::ProofReport {
                        report_span: arg_span,
                        guard_span,
                        msg_prefix: "argument does not satisfy static proof",
                        failure_code,
                    },
                );
                if !ok {
                    all_ok = false;
                }
            }
        }
        for (tf_id, args, guard_span) in entry_where_proofs {
            had_static_proof = true;
            let mut scratch = env.flow.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut args_ok = true;
            for opt in args {
                let Some(guard_arg_expr) = opt else {
                    arg_vals.push(ProofArgVal::Const(0));
                    continue;
                };
                if let ProofAstArg::Type(tfile, ty_id) = guard_arg_expr {
                    arg_vals.push(ProofArgVal::ResolvedType(
                        self.resolve_callee_proof_ty(tfile, ty_id, generics),
                    ));
                    continue;
                }
                match self.eval_callee_guard_arg(env, def_file, guard_arg_expr, &formal_to_caller) {
                    Some(val) => arg_vals.push(val),
                    None => {
                        args_ok = false;
                        break;
                    }
                }
            }
            if !args_ok {
                all_ok = false;
                let diag = Diagnostic::error(
                    failure_code,
                    call_span,
                    format!(
                        "call does not satisfy static proof '{}'",
                        self.hir.definition(tf_id).name.value
                    ),
                )
                .with_label(guard_span, "required by this static proof");
                self.diagnostics.push(diag);
                continue;
            }
            let ok = self.verify_proof_obligation_with_scratch_code(
                env,
                &mut scratch,
                tf_id,
                &arg_vals,
                super::ProofReport {
                    report_span: call_span,
                    guard_span,
                    msg_prefix: "call does not satisfy static proof",
                    failure_code,
                },
            );
            if !ok {
                all_ok = false;
            }
        }
        if had_static_proof && all_ok {
            self.proofs.proved_ops.insert(call_span);
        }
        // Check first-class `Ty::Refined` / `Ty::Literal` on parameters & `RefinementPred::Expr` in `where`.
        if let Some(call_sig) = self.callables.get(&callee_id).cloned() {
            let mut param_bound_subst: HashMap<DefinitionId, crate::BoundExpr> = HashMap::new();
            // 1. Bind formal parameters to caller expressions/places.
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            // 2. Bind implicit 0-quantity indices from determining parameter positions (e.g., `xs: [n]T` -> `n = Len(caller_xs)`).
            for (idx, param) in call_sig.parameters.iter().enumerate() {
                let Some(Some(caller_expr)) = arg_by_formal.get(idx) else {
                    continue;
                };
                let inst_param = crate::subst::substitute(&param.ty, generics);
                self.extract_implicit_index_bindings(
                    env,
                    &inst_param,
                    *caller_expr,
                    &mut param_bound_subst,
                );
            }
            // 3. Verify each refined/literal parameter type (post-generic-substitution!) against its caller argument!
            let mut ref_all_ok = true;
            let mut had_ref = false;
            for (idx, param) in call_sig.parameters.iter().enumerate() {
                let Some(Some(caller_expr)) = arg_by_formal.get(idx) else {
                    continue;
                };
                let inst_param = crate::subst::substitute(&param.ty, generics);
                let norm_param = self.normalize(&inst_param);
                if Self::ty_contains_refinement(&norm_param) {
                    had_ref = true;
                    let arg_span = self.ast(env.ctx.file).expr(*caller_expr).span;
                    let subst_ty = self.substitute_ty_bounds(&norm_param, &param_bound_subst);
                    let prev_diags = self.diagnostics.len();
                    self.verify_ty_refinements_with_code(
                        env,
                        *caller_expr,
                        &subst_ty,
                        arg_span,
                        "argument does not satisfy refined type",
                        failure_code,
                    );
                    if self.diagnostics.len() > prev_diags {
                        ref_all_ok = false;
                    }
                }
            }
            // 4. Verify `where (expr)` entry predicates!
            for wp in &fun.signature.where_proofs {
                if let syntax::WhereProofKind::Entry(syntax::RefinementPred::Expr(pred_expr)) =
                    &wp.kind
                {
                    had_ref = true;
                    let mut scratch = env.flow.refinements.dbm.clone();
                    if let Some(pred) = self.lower_callee_expr_pred(
                        env,
                        &mut scratch,
                        def_file,
                        *pred_expr,
                        &formal_to_caller,
                        &param_bound_subst,
                    ) && !scratch.entails(&pred)
                    {
                        ref_all_ok = false;
                        let mut diag = Diagnostic::error(
                            failure_code,
                            call_span,
                            "call does not satisfy static refinement predicate",
                        );
                        if !self.hir.is_stdlib_file(wp.span.file) {
                            diag = diag.with_label(wp.span, "required by this where clause");
                        }
                        self.attach_proof_failure_notes(&mut diag, &scratch, &pred);
                        self.diagnostics.push(diag);
                    }
                }
            }
            if had_ref && ref_all_ok {
                self.proofs.proved_ops.insert(call_span);
            }
        }
        self.record_fn_sct_call(env, callee_id, def_file, arg_by_formal, call_span);
    }

    pub(crate) fn finalize_fn_sct(&mut self) {
        let proved = crate::sct::solve_fn_sct(
            &self.proof_scratch.fn_sct_edges,
            &self.proof_scratch.fn_has_rank,
            &self.proof_scratch.fn_rank_invalid,
        );
        self.proofs.proved_terminating_fns.extend(proved);
    }

    fn fn_sct_params_for(&mut self, fn_id: DefinitionId) -> Vec<crate::sct::FnSctParam> {
        if let Some(cached) = self.proof_scratch.fn_sct_params.get(&fn_id) {
            return cached.clone();
        }
        let def = self.hir.definition(fn_id);
        let Some(stmt) = def.stmt else {
            return Vec::new();
        };
        let def_file = def.name.span.file;
        let scope = def.scope;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Vec::new();
        };
        let ast_params: Vec<syntax::Parameter> = fun
            .signature
            .params
            .iter()
            .filter(|p| !p.is_meta)
            .cloned()
            .collect();
        let Some(call_sig) = self.callables.get(&fn_id).cloned() else {
            return Vec::new();
        };
        let tenv = Env::new(def_file, scope);
        let mut out = Vec::with_capacity(ast_params.len());
        for (ast_p, sig_p) in ast_params.iter().zip(call_sig.parameters.iter()) {
            let Some(name) = &ast_p.name else { continue };
            let Some(pdef) = self.resolve(name.span) else {
                continue;
            };
            let norm = self.normalize(&sig_p.ty);
            let base = norm.erased_base();
            let is_int = base == Ty::Int;
            let is_len = matches!(base, Ty::Array(_) | Ty::Str | Ty::Bytes | Ty::Map(..))
                || base.as_set(self.hir).is_some();
            let acyclic_structural =
                ast_p.mode == syntax::Mode::Plain && self.is_inductively_acyclic(&tenv, &norm);
            out.push(crate::sct::FnSctParam {
                def: pdef,
                is_int,
                is_len,
                acyclic_structural,
            });
        }
        self.proof_scratch.fn_sct_params.insert(fn_id, out.clone());
        out
    }

    fn fn_rank_measures_for(&self, fn_id: DefinitionId) -> Vec<(Vec<ExprId>, Span)> {
        let def = self.hir.definition(fn_id);
        let Some(stmt) = def.stmt else {
            return Vec::new();
        };
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Vec::new();
        };
        self.where_proofs_rank_measures(&fun.signature.where_proofs)
    }

    fn record_fn_sct_call(
        &mut self,
        env: &Env,
        callee_id: DefinitionId,
        def_file: FileId,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) {
        use crate::sct::{FnSctEdge, RectSctMatrix, SctRel};

        let Some(caller_id) = env.fn_ctx.current_fn else {
            return;
        };
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        if self.hir.definition(callee_id).kind != lang_hir::DefinitionKind::Function {
            return;
        }
        let caller_params = self.fn_sct_params_for(caller_id);
        let callee_params = self.fn_sct_params_for(callee_id);

        // Map `arg_by_formal` (which aligns with all `fun.signature.params`, including meta params)
        // to non-meta parameter indices.
        let callee_non_meta_args: Vec<Option<ExprId>> = {
            let def = self.hir.definition(callee_id);
            if let Some(stmt) = def.stmt
                && let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind
            {
                fun.signature
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| !p.is_meta)
                    .map(|(idx, _)| arg_by_formal.get(idx).copied().flatten())
                    .collect()
            } else {
                Vec::new()
            }
        };

        let mut mat = RectSctMatrix::new(caller_params.len(), callee_params.len());
        let mut arg_dbm = env.flow.refinements.dbm.clone();
        for (dst_idx, dst_p) in callee_params.iter().enumerate() {
            let Some(Some(arg_expr)) = callee_non_meta_args.get(dst_idx) else {
                continue;
            };
            if dst_p.is_int {
                let next_atom = self.expr_to_atom(env.dbm_ctx(), &mut arg_dbm, *arg_expr);
                for (src_idx, src_p) in caller_params.iter().enumerate() {
                    if src_p.is_int {
                        let src_atom = Atom::Val(Place::local(src_p.def));
                        if arg_dbm.entails_le(&Atom::Zero, &src_atom, 0) {
                            if arg_dbm.entails_le(&next_atom, &src_atom, -1) {
                                mat.set(src_idx, dst_idx, SctRel::Lt);
                            } else if arg_dbm.entails_le(&next_atom, &src_atom, 0) {
                                mat.set(src_idx, dst_idx, SctRel::Le);
                            }
                        }
                    }
                }
            }
            if dst_p.is_len {
                let next_len = if let Some(p) = self.resolve_place(env, *arg_expr) {
                    Atom::Len(p)
                } else {
                    let t = arg_dbm.fresh_temp();
                    self.constrain_len_expr(env.dbm_ctx(), &mut arg_dbm, &t, *arg_expr);
                    t
                };
                for (src_idx, src_p) in caller_params.iter().enumerate() {
                    if src_p.is_len {
                        let src_len = Atom::Len(Place::local(src_p.def));
                        if arg_dbm.entails_le(&next_len, &src_len, -1) {
                            mat.set(src_idx, dst_idx, SctRel::Lt);
                        } else if arg_dbm.entails_le(&next_len, &src_len, 0) {
                            mat.set(src_idx, dst_idx, SctRel::Le);
                        }
                    }
                }
            }
            if dst_p.acyclic_structural {
                let direct_ref = match &self.ast(env.ctx.file).expr(*arg_expr).value {
                    Expr::Path(p) => self.resolve(p.span),
                    _ => None,
                };
                for (src_idx, src_p) in caller_params.iter().enumerate() {
                    if src_p.acyclic_structural {
                        if self.is_structural_subterm_of(env, *arg_expr, src_p.def) {
                            mat.set(src_idx, dst_idx, SctRel::Lt);
                        } else if direct_ref == Some(src_p.def) {
                            mat.set(src_idx, dst_idx, SctRel::Le);
                        }
                    }
                }
            }
        }

        let mut rank_rel = SctRel::None;
        let caller_ranks = self.fn_rank_measures_for(caller_id);
        let callee_ranks = self.fn_rank_measures_for(callee_id);
        if let (Some((caller_ms, caller_rspan)), Some((callee_ms, _))) =
            (caller_ranks.first(), callee_ranks.first())
            && caller_ms.len() == callee_ms.len()
        {
            let mut rank_dbm = env.flow.refinements.dbm.clone();
            let cur_temps: Vec<Atom> = caller_ms
                .iter()
                .map(|&m_expr| {
                    let a = self.expr_to_atom(env.dbm_ctx(), &mut rank_dbm, m_expr);
                    let tmp = rank_dbm.fresh_temp();
                    rank_dbm.add_le(tmp.clone(), a.clone(), 0);
                    rank_dbm.add_le(a, tmp.clone(), 0);
                    tmp
                })
                .collect();
            let mut val_temps = Vec::new();
            let mut len_temps = Vec::new();
            let mut callee_defs = HashSet::new();
            for (dst_idx, dst_p) in callee_params.iter().enumerate() {
                callee_defs.insert(dst_p.def);
                let Some(Some(arg_expr)) = callee_non_meta_args.get(dst_idx) else {
                    continue;
                };
                if dst_p.is_int {
                    let a = self.expr_to_atom(env.dbm_ctx(), &mut rank_dbm, *arg_expr);
                    let tmp = rank_dbm.fresh_temp();
                    rank_dbm.add_le(tmp.clone(), a.clone(), 0);
                    rank_dbm.add_le(a, tmp.clone(), 0);
                    val_temps.push((dst_p.def, tmp));
                }
                if dst_p.is_len {
                    let a = if let Some(p) = self.resolve_place(env, *arg_expr) {
                        Atom::Len(p)
                    } else {
                        let t = rank_dbm.fresh_temp();
                        self.constrain_len_expr(env.dbm_ctx(), &mut rank_dbm, &t, *arg_expr);
                        t
                    };
                    let tmp = rank_dbm.fresh_temp();
                    rank_dbm.add_le(tmp.clone(), a.clone(), 0);
                    rank_dbm.add_le(a, tmp.clone(), 0);
                    len_temps.push((dst_p.def, tmp));
                }
            }
            rank_dbm.project_out(|a| match a {
                Atom::Val(p) | Atom::Len(p) => callee_defs.contains(&p.root),
                _ => false,
            });
            for (def_id, tmp) in val_temps {
                let p = Atom::Val(Place::local(def_id));
                rank_dbm.add_le(p.clone(), tmp.clone(), 0);
                rank_dbm.add_le(tmp, p, 0);
            }
            for (def_id, tmp) in len_temps {
                let p = Atom::Len(Place::local(def_id));
                rank_dbm.add_le(p.clone(), tmp.clone(), 0);
                rank_dbm.add_le(tmp, p, 0);
            }
            let callee_env = Env::new(def_file, self.hir.definition(callee_id).scope);
            let next_atoms: Vec<Atom> = callee_ms
                .iter()
                .map(|&m_expr| self.expr_to_atom(callee_env.dbm_ctx(), &mut rank_dbm, m_expr))
                .collect();
            let all_nonneg = next_atoms
                .iter()
                .all(|a| rank_dbm.entails_le(&Atom::Zero, a, 0));
            let mut lex_lt = false;
            if all_nonneg {
                for k in 0..next_atoms.len() {
                    let prefix_le = (0..k).all(|j| match (next_atoms.get(j), cur_temps.get(j)) {
                        (Some(na), Some(ca)) => rank_dbm.entails_le(na, ca, 0),
                        _ => false,
                    });
                    if prefix_le
                        && let (Some(na), Some(ca)) = (next_atoms.get(k), cur_temps.get(k))
                        && rank_dbm.entails_le(na, ca, -1)
                    {
                        lex_lt = true;
                        break;
                    }
                }
            }
            let lex_le = all_nonneg
                && next_atoms
                    .iter()
                    .zip(cur_temps.iter())
                    .all(|(na, ca)| rank_dbm.entails_le(na, ca, 0));
            rank_rel = if lex_lt {
                SctRel::Lt
            } else if lex_le {
                SctRel::Le
            } else {
                SctRel::None
            };
            if caller_id == callee_id && rank_rel != SctRel::Lt {
                self.proof_scratch.fn_rank_invalid.insert(caller_id);
                let mut diag = Diagnostic::error(
                    Code::E0323,
                    call_span,
                    "recursive call does not strictly decrease non-negative termination measure",
                );
                if !self.hir.is_stdlib_file(caller_rspan.file) {
                    diag = diag
                        .with_label(*caller_rspan, "required by this 'where recur(...)' clause");
                }
                self.diagnostics.push(diag);
            } else if caller_id != callee_id && rank_rel == SctRel::None {
                self.proof_scratch.fn_rank_invalid.insert(caller_id);
                let mut diag = Diagnostic::error(
                    Code::E0323,
                    call_span,
                    "mutually recursive call does not preserve non-negative termination measure",
                );
                if !self.hir.is_stdlib_file(caller_rspan.file) {
                    diag = diag
                        .with_label(*caller_rspan, "required by this 'where recur(...)' clause");
                }
                self.diagnostics.push(diag);
            }
        }

        self.proof_scratch.fn_sct_edges.push(FnSctEdge {
            caller: caller_id,
            callee: callee_id,
            mat,
            rank_rel,
        });
    }

    pub(crate) fn seed_call_return_proofs(
        &mut self,
        env: &mut Env,
        callee_id: DefinitionId,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        arg_by_formal: &[Option<ExprId>],
        call_expr: ExprId,
    ) -> Option<Ty> {
        if env.flags.shadow {
            return None;
        }
        let mut substituted_return_ty: Option<Ty> = None;
        let def = self.hir.definition(callee_id);
        let stmt = def.stmt?;
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return None;
        };
        let ret_proofs = self.return_static_proofs(def_file, &fun.signature);
        let exit_where_proofs = self.where_proofs_of(&fun.signature, true);
        let exit_where_exprs: Vec<ExprId> = fun
            .signature
            .where_proofs
            .iter()
            .filter_map(|wp| {
                if let syntax::WhereProofKind::Exit(syntax::RefinementPred::Expr(e)) = &wp.kind {
                    Some(*e)
                } else {
                    None
                }
            })
            .collect();
        let call_sig = self.callables.get(&callee_id).cloned();
        let ret_ty = call_sig
            .as_ref()
            .map(|c| self.normalize(&crate::subst::substitute(&c.result, generics)));
        let ret_has_refinement = ret_ty.as_ref().is_some_and(Self::ty_contains_refinement);
        if ret_proofs.is_empty()
            && exit_where_proofs.is_empty()
            && exit_where_exprs.is_empty()
            && !ret_has_refinement
        {
            return None;
        }
        let params = fun.signature.params.clone();

        let is_fallible = ret_ty
            .as_ref()
            .is_some_and(|r| r.is_option(self.hir) || r.is_result(self.hir));

        let mut formal_to_caller: HashMap<DefinitionId, ExprId> = HashMap::new();
        for (idx, param) in params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(fid) = self.resolve(name.span)
                && let Some(Some(arg_expr)) = arg_by_formal.get(idx)
            {
                formal_to_caller.insert(fid, *arg_expr);
            }
        }

        let mut instantiated = Vec::new();
        // Seed first-class return `Ty::Refined` / `Ty::Literal` (including `BoolSingleton` & `SingletonExpr`!).
        if let Some(ref sig) = call_sig
            && let Some(ref norm_ret) = ret_ty
            && ret_has_refinement
        {
            let mut param_bound_subst: HashMap<DefinitionId, crate::BoundExpr> = HashMap::new();
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            for (idx, param) in sig.parameters.iter().enumerate() {
                if let Some(Some(caller_expr)) = arg_by_formal.get(idx) {
                    self.extract_implicit_index_bindings(
                        env,
                        &param.ty,
                        *caller_expr,
                        &mut param_bound_subst,
                    );
                }
            }
            substituted_return_ty = Some(self.substitute_ty_bounds(norm_ret, &param_bound_subst));
            self.collect_return_ty_call_proofs(
                env,
                def_file,
                norm_ret,
                &formal_to_caller,
                &param_bound_subst,
                &mut instantiated,
            );
        }
        for e in exit_where_exprs {
            if let Expr::Path(p) = &self.ast(def_file).expr(e).value
                && let Some(fid) = self.resolve(p.span)
                && let Some(&caller_arg_expr) = formal_to_caller.get(&fid)
            {
                self.relate(env, caller_arg_expr, true);
                continue;
            }
            let mut param_bound_subst: HashMap<DefinitionId, crate::BoundExpr> = HashMap::new();
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            if let Some(ref sig) = call_sig {
                for (idx, param) in sig.parameters.iter().enumerate() {
                    if let Some(Some(caller_expr)) = arg_by_formal.get(idx) {
                        self.extract_implicit_index_bindings(
                            env,
                            &param.ty,
                            *caller_expr,
                            &mut param_bound_subst,
                        );
                    }
                }
            }
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Some(pred) = self.lower_callee_expr_pred(
                env,
                &mut scratch,
                def_file,
                e,
                &formal_to_caller,
                &param_bound_subst,
            ) {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.flow.refinements.dbm = scratch;
            }
        }
        for (tf_id, extra, _) in ret_proofs {
            let mut extra_resolved: Vec<Option<CallerArgRef>> = Vec::new();
            let mut tf_args: Vec<TfLocal> = Vec::with_capacity(1 + extra.len());
            let ret_is_f64 = self
                .types
                .get(&self.ast(env.ctx.file).expr(call_expr).span)
                .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64));
            let subj_place = ProofPlace {
                param_idx: 0,
                path: Vec::new(),
                is_entry: false,
            };
            tf_args.push(if ret_is_f64 {
                TfLocal::FloatPlace(subj_place)
            } else {
                TfLocal::Place(subj_place)
            });
            for opt in extra {
                match opt {
                    Some(ProofAstArg::ConstDef(cid)) => {
                        let resolved = self.static_constant_value(cid).and_then(|v| match v {
                            crate::Value::Int(n) => {
                                num_traits::ToPrimitive::to_i128(n).map(CallerArgRef::Const)
                            }
                            crate::Value::Bool(b) => {
                                Some(CallerArgRef::KeyConst(crate::solver::KeyConst::Bool(*b)))
                            }
                            crate::Value::Str(s) => Some(CallerArgRef::KeyConst(
                                crate::solver::KeyConst::Str(s.as_str().into()),
                            )),
                            crate::Value::F64(f) => {
                                Some(CallerArgRef::KeyConst(crate::solver::KeyConst::F64(*f)))
                            }
                            _ => None,
                        });
                        let slot = 1 + extra_resolved.len();
                        extra_resolved.push(resolved);
                        tf_args.push(TfLocal::Place(ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                    }
                    Some(ProofAstArg::TypeFnRef(pred_id)) => {
                        tf_args.push(TfLocal::TypeFnRef(pred_id));
                    }
                    Some(ProofAstArg::Type(tfile, ty_id)) => {
                        tf_args.push(TfLocal::Type(
                            self.resolve_callee_proof_ty(tfile, ty_id, generics),
                        ));
                    }
                    Some(ProofAstArg::Expr(e))
                        if matches!(self.ast(def_file).expr(e).value, Expr::Closure { .. }) =>
                    {
                        tf_args.push(TfLocal::Closure(def_file, e));
                    }
                    Some(ProofAstArg::Range {
                        lo: start,
                        hi: end,
                        inclusive,
                    }) => {
                        let is_float = ret_is_f64
                            || start.into_iter().chain(end).any(|b| {
                                self.types
                                    .get(&self.ast(def_file).expr(b).span)
                                    .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                            });
                        let lo_tf = start.map(|lo_e| {
                            let resolved = self.resolve_callee_guard_arg_for_return(
                                env,
                                def_file,
                                lo_e,
                                &formal_to_caller,
                            );
                            let slot = 1 + extra_resolved.len();
                            extra_resolved.push(resolved);
                            let place = ProofPlace {
                                param_idx: slot,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            Box::new(if is_float {
                                TfLocal::FloatPlace(place)
                            } else {
                                TfLocal::Place(place)
                            })
                        });
                        let hi_tf = end.map(|hi_e| {
                            let resolved = self.resolve_callee_guard_arg_for_return(
                                env,
                                def_file,
                                hi_e,
                                &formal_to_caller,
                            );
                            let slot = 1 + extra_resolved.len();
                            extra_resolved.push(resolved);
                            let place = ProofPlace {
                                param_idx: slot,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            Box::new(if is_float {
                                TfLocal::FloatPlace(place)
                            } else {
                                TfLocal::Place(place)
                            })
                        });
                        tf_args.push(TfLocal::Range {
                            lo: lo_tf,
                            hi: hi_tf,
                            inclusive,
                            is_float,
                        });
                    }
                    Some(ProofAstArg::Expr(e))
                        if let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = self.ast(def_file).expr(e).value =>
                    {
                        let is_float = ret_is_f64
                            || start.into_iter().chain(end).any(|b| {
                                self.types
                                    .get(&self.ast(def_file).expr(b).span)
                                    .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                            });
                        let lo_tf = start.map(|lo_e| {
                            let resolved = self.resolve_callee_guard_arg_for_return(
                                env,
                                def_file,
                                lo_e,
                                &formal_to_caller,
                            );
                            let slot = 1 + extra_resolved.len();
                            extra_resolved.push(resolved);
                            let place = ProofPlace {
                                param_idx: slot,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            Box::new(if is_float {
                                TfLocal::FloatPlace(place)
                            } else {
                                TfLocal::Place(place)
                            })
                        });
                        let hi_tf = end.map(|hi_e| {
                            let resolved = self.resolve_callee_guard_arg_for_return(
                                env,
                                def_file,
                                hi_e,
                                &formal_to_caller,
                            );
                            let slot = 1 + extra_resolved.len();
                            extra_resolved.push(resolved);
                            let place = ProofPlace {
                                param_idx: slot,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            Box::new(if is_float {
                                TfLocal::FloatPlace(place)
                            } else {
                                TfLocal::Place(place)
                            })
                        });
                        tf_args.push(TfLocal::Range {
                            lo: lo_tf,
                            hi: hi_tf,
                            inclusive,
                            is_float,
                        });
                    }
                    Some(ProofAstArg::Expr(e)) => {
                        let resolved = self.resolve_callee_guard_arg_for_return(
                            env,
                            def_file,
                            e,
                            &formal_to_caller,
                        );
                        let slot = 1 + extra_resolved.len();
                        extra_resolved.push(resolved);
                        tf_args.push(TfLocal::Place(ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                    }
                    None => {
                        let slot = 1 + extra_resolved.len();
                        extra_resolved.push(None);
                        tf_args.push(TfLocal::Place(ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                    }
                }
            }
            let Ok(lowered_pred) =
                self.lower_type_fn_with_tf_args(tf_id, &tf_args, &mut HashSet::new())
            else {
                continue;
            };
            if let Some(pred) = instantiate_return_proof_pred(
                &mut env.flow.refinements.dbm,
                &lowered_pred,
                &extra_resolved,
            ) {
                if !pred.mentions_subject() {
                    if let Some(caller_pred) = pred.map_atoms(&mut |ra| match ra {
                        ReturnAtom::Caller(a) => Some(a.clone()),
                        _ => None,
                    }) {
                        env.flow.refinements.dbm.assume(&caller_pred);
                        env.flow.refinements.dbm.forget_temps();
                    }
                } else {
                    instantiated.push(CallReturnProof {
                        pred,
                        is_payload: is_fallible,
                    });
                }
            }
        }
        if !instantiated.is_empty() {
            env.flow
                .refinements
                .call_proofs
                .insert(call_expr, instantiated);
        }
        for (tf_id, args, _) in exit_where_proofs {
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut ok = true;
            for opt in args {
                if let Some(ProofAstArg::Type(tfile, ty_id)) = opt {
                    arg_vals.push(ProofArgVal::ResolvedType(
                        self.resolve_callee_proof_ty(tfile, ty_id, generics),
                    ));
                } else if let Some(e) = opt {
                    if let Some(val) =
                        self.eval_callee_guard_arg(env, def_file, e, &formal_to_caller)
                    {
                        arg_vals.push(val);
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
                if let Ok(Some(pred)) =
                    self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    env.flow.refinements.dbm = scratch;
                }
            }
        }
        substituted_return_ty
    }

    pub(crate) fn apply_call_proof_to_place(
        &self,
        env: &mut Env,
        target: &Place,
        expr: ExprId,
        unwrapped_payload: bool,
    ) {
        let Some(proofs) = env.flow.refinements.call_proofs.get(&expr).cloned() else {
            return;
        };
        for cp in proofs {
            if cp.is_payload != unwrapped_payload || cp.pred.mentions_subject_as_bool() {
                continue;
            }
            if let Some(pred) = instantiate_call_return_pred(&cp.pred, target) {
                env.flow.refinements.dbm.assume(&pred);
            }
        }
    }

    // -------------------------------------------------------------------------
    // 6. Dual-Mode Verification Core
    // -------------------------------------------------------------------------
}
