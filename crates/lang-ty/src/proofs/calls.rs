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
    solver::{Atom, Place},
};

use super::{
    FalliblePayload, ProofArgVal, ReturnPredExt, ast_arg_to_proof_val, instantiate_call_return_pred,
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
            Self::ty_contains_refinement(&norm).then_some(norm)
        });
        let recording_summary_fn = env
            .fn_ctx
            .current_fn
            .filter(|id| self.proof_scratch.private_exit_accum.contains_key(id));
        if env.fn_ctx.exit_where_proofs.is_empty()
            && refined_return_ty.is_none()
            && recording_summary_fn.is_none()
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

        if let Some(fn_id) = recording_summary_fn
            && !exit_env.flow.refinements.dbm.unsat
        {
            self.record_private_summary_exit(&exit_env, fn_id, expr);
        }

        if env.fn_ctx.exit_where_proofs.is_empty() && refined_return_ty.is_none() {
            return;
        }

        if let Some(expected_ret) = exit_env.fn_ctx.expected_return.clone() {
            if let Some(ret_expr) = expr {
                self.verify_ty_refinements(
                    &mut exit_env,
                    ret_expr,
                    &expected_ret,
                    report_span,
                    "return value does not satisfy refined type",
                );
            } else if let Ty::Refined(_, refs) = self.normalize(&expected_ret) {
                // Implicit `()` exit: still check subject-independent postconditions (`!mentions_param0()`).
                for r in refs {
                    if let crate::TypeRefinement::NamedGuard {
                        tf_id,
                        file,
                        value_args,
                        span: guard_span,
                    } = r
                        && !self.tf_needs_call_specialization(tf_id)
                        && let Ok(lowered) = self.lower_type_fn(tf_id)
                        && !lowered.pred.mentions_param0()
                    {
                        let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                        arg_vals.push(ProofArgVal::Unbound);
                        let mut ok = true;
                        for opt in value_args {
                            if let Some(v) = self.guard_arg_for_env(&exit_env, file, opt) {
                                arg_vals.push(v);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            let mut scratch = exit_env.flow.refinements.dbm.clone();
                            let entailed = self
                                .instantiate_proof_pred(
                                    &exit_env,
                                    &mut scratch,
                                    &lowered.pred,
                                    &arg_vals,
                                )
                                .is_some_and(|goal| scratch.entails(&goal));
                            if !entailed {
                                let tf_name = self.hir.definition(tf_id).name.value.clone();
                                let mut diag = Diagnostic::error(
                                    Code::E0364,
                                    report_span,
                                    format!(
                                        "function exit does not satisfy static proof '{tf_name}'"
                                    ),
                                );
                                if !self.hir.is_stdlib_file(guard_span.file) {
                                    diag = diag
                                        .with_label(guard_span, "required by this static proof");
                                }
                                self.diagnostics.push(diag);
                            }
                        }
                    }
                }
            }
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
                syntax::RefinementPred::Range { .. }
                | syntax::RefinementPred::Lambda { .. }
                | syntax::RefinementPred::In { .. } => {}
            }
        }
    }

    pub(super) fn extract_fallible_return_payload(
        &self,
        env: &Env,
        expr: ExprId,
    ) -> FalliblePayload {
        let ast = self.ast(env.ctx.file);
        let is_std_variant = |path: &syntax::Path, expected_std: lang_hir::StdType| {
            self.resolve(path.span).is_some_and(|def_id| {
                matches!(
                    self.hir.definition(def_id).kind,
                    lang_hir::DefinitionKind::Variant(parent)
                        if self.hir.std_type(parent) == Some(expected_std)
                )
            })
        };
        match &ast.expr(expr).value {
            Expr::Path(path)
                if path.segments.last().is_some_and(|s| s.name.value == "None")
                    && is_std_variant(path, lang_hir::StdType::Option) =>
            {
                FalliblePayload::Vacuous
            }
            Expr::Call { .. }
            | Expr::Pipeline {
                propagate: None, ..
            } => {
                if let Some((callee, args, false)) = self.desugar_call_like(env.ctx.file, expr)
                    && let Expr::Path(path) = &ast.expr(callee).value
                    && let Some(seg) = path.segments.last()
                {
                    match seg.name.value.as_str() {
                        "Err" if is_std_variant(path, lang_hir::StdType::Result) => {
                            return FalliblePayload::Vacuous;
                        }
                        "Some" if is_std_variant(path, lang_hir::StdType::Option) => {
                            if let [arg] = args.as_slice() {
                                return FalliblePayload::Payload(*arg);
                            }
                        }
                        "Ok" if is_std_variant(path, lang_hir::StdType::Result) => {
                            if let [arg] = args.as_slice() {
                                return FalliblePayload::Payload(*arg);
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

    // -------------------------------------------------------------------------
    // 5. Call-Site Precondition Checking & Postcondition Seeding
    // -------------------------------------------------------------------------

    pub(super) fn resolve_callee_proof_ty(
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

        let failure_code = Code::E0364;
        let mut all_ok = true;
        let mut had_static_proof = false;
        let mut checked_param_guards: HashSet<Span> = HashSet::new();
        for (idx, param) in params.iter().enumerate() {
            if param.is_meta {
                continue;
            }
            let Some(Some(subject_expr)) = arg_by_formal.get(idx) else {
                continue;
            };
            for (tf_id, extra, guard_span) in self.param_static_proofs(def_file, param) {
                if fun.is_meta
                    && (self.tf_needs_call_specialization(tf_id)
                        || self.lower_type_fn(tf_id).is_err())
                {
                    checked_param_guards.insert(guard_span);
                    continue;
                }
                checked_param_guards.insert(guard_span);
                had_static_proof = true;
                let arg_span = self.ast(env.ctx.file).expr(*subject_expr).span;
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Expr(*subject_expr));
                // Lower extra guard expressions in `def_file` context, mapping formal params to caller exprs!
                let mut scratch = env.flow.refinements.dbm.clone();
                let mut extra_ok = true;
                for opt in extra {
                    let Some(guard_arg_expr) = opt else {
                        arg_vals.push(ProofArgVal::Unbound);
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
                        generics,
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
                    arg_vals.push(ProofArgVal::Unbound);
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
                    generics,
                ) {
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
            let mut param_bound_subst = self.static_bound_substitutions(generics);
            // 1. Bind formal parameters to caller expressions/places.
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            // 2. Bind implicit 0-quantity indices from determining parameter positions (e.g., `xs: [n]T` -> `n = Len(caller_xs)`).
            for (idx, param) in call_sig.parameters.iter().enumerate() {
                if param.is_meta {
                    continue;
                }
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
                if param.is_meta {
                    continue;
                }
                let Some(Some(caller_expr)) = arg_by_formal.get(idx) else {
                    continue;
                };
                let inst_param = crate::subst::substitute(&param.ty, generics);
                let norm_param = self.normalize(&inst_param);
                let norm_param = self.resolve_meta_bounds(norm_param, generics);
                let remaining_param = if checked_param_guards.is_empty() {
                    norm_param
                } else {
                    fn strip_checked_top_guards(ty: Ty, checked: &HashSet<Span>) -> Ty {
                        match ty {
                            Ty::Refined(base, refs) => {
                                let inner = strip_checked_top_guards(*base, checked);
                                let kept: Vec<_> = refs
                                    .into_iter()
                                    .filter(|r| {
                                        !matches!(
                                            r,
                                            crate::TypeRefinement::NamedGuard { span, .. }
                                                if checked.contains(span)
                                        )
                                    })
                                    .collect();
                                if kept.is_empty() {
                                    inner
                                } else {
                                    Ty::Refined(Box::new(inner), kept)
                                }
                            }
                            other => other,
                        }
                    }
                    strip_checked_top_guards(norm_param, &checked_param_guards)
                };
                if Self::ty_contains_refinement(&remaining_param) {
                    had_ref = true;
                    let arg_span = self.ast(env.ctx.file).expr(*caller_expr).span;
                    let subst_ty = self.substitute_ty_bounds(&remaining_param, &param_bound_subst);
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
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            &scratch,
                            &pred,
                        );
                        self.diagnostics.push(diag);
                    }
                }
            }
            if had_ref && ref_all_ok {
                self.proofs.proved_ops.insert(call_span);
            }
        }
        self.record_fn_sct_call(env, callee_id, def_file, generics, arg_by_formal, call_span);
    }

    pub(crate) fn finalize_fn_sct(&mut self) {
        let proved = crate::sct::solve_fn_sct(
            &self.proof_scratch.fn_sct_edges,
            &self.proof_scratch.fn_has_rank,
            &self.proof_scratch.fn_rank_invalid,
        );
        self.proofs.proved_terminating_fns.extend(proved);
        let empty = HashSet::new();
        let type_acyclic =
            crate::sct::solve_fn_sct(&self.proof_scratch.fn_type_sct_edges, &empty, &empty);
        self.proofs.proved_terminating_fns.extend(&type_acyclic);
        self.proofs.proved_type_acyclic_fns.extend(type_acyclic);
    }

    fn fn_flat_type_params_for(&self, fn_id: DefinitionId) -> Vec<DefinitionId> {
        let def = self.hir.definition(fn_id);
        let Some(stmt) = def.stmt else {
            return Vec::new();
        };
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Vec::new();
        };
        let ast = self.ast(def_file);
        let mut out = Vec::new();
        for gparam in &fun.generics {
            if gparam.is_effect {
                continue;
            }
            let Some(gid) = self.resolve(gparam.name.span) else {
                continue;
            };
            let has_flat = ast
                .generic_param_named_guards(gparam)
                .into_iter()
                .any(|gp| {
                    gp.segments.last().is_some_and(|s| s.arguments.is_empty())
                        && self
                            .resolve(gp.span)
                            .is_some_and(|gdef| self.is_flat_guard_def(gdef))
                });
            if has_flat {
                out.push(gid);
            }
        }
        out
    }

    fn contains_strict_sub_param(ty: &Ty, target: DefinitionId, strict: bool) -> bool {
        match ty {
            Ty::Param(id) => strict && *id == target,
            Ty::Refined(inner, _) => Self::contains_strict_sub_param(inner, target, strict),
            Ty::Array(elem) => Self::contains_strict_sub_param(&elem.ty, target, true),
            Ty::Tuple(items) => items
                .iter()
                .any(|m| Self::contains_strict_sub_param(&m.ty, target, true)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|m| Self::contains_strict_sub_param(&m.ty, target, true)),
            Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                crate::GenericValue::Type(t) => Self::contains_strict_sub_param(t, target, true),
                _ => false,
            }),
            _ => false,
        }
    }

    fn flat_type_rel(
        &self,
        env: &Env,
        ty: &Ty,
        caller_t: DefinitionId,
        depth: usize,
    ) -> crate::sct::SctRel {
        use crate::sct::SctRel;
        if depth > 8 {
            return SctRel::None;
        }
        let norm = self.normalize(ty);
        match norm {
            Ty::Param(p) if p == caller_t => SctRel::Le,
            Ty::Projection(base, _) => {
                if self.flat_type_rel(env, &base, caller_t, depth + 1) != SctRel::None {
                    SctRel::Lt
                } else {
                    SctRel::None
                }
            }
            Ty::Refined(inner, _) => self.flat_type_rel(env, &inner, caller_t, depth + 1),
            Ty::Param(p) => {
                if let Some(nom) = &env.generics.nominal_inner {
                    if nom.get(&caller_t).is_some_and(|inner| {
                        self.normalize(inner) == Ty::Param(p)
                            || Self::contains_strict_sub_param(&self.normalize(inner), p, true)
                    }) {
                        return SctRel::Lt;
                    }
                    for (&outer_id, inner) in nom.iter() {
                        if outer_id != caller_t
                            && (self.normalize(inner) == Ty::Param(p)
                                || Self::contains_strict_sub_param(&self.normalize(inner), p, true))
                            && self.flat_type_rel(env, &Ty::Param(outer_id), caller_t, depth + 1)
                                != SctRel::None
                        {
                            return SctRel::Lt;
                        }
                    }
                }
                if let Some(crate::GenericValue::Type(refined)) = env.generics.values.get(&caller_t)
                    && Self::contains_strict_sub_param(&self.normalize(refined), p, true)
                {
                    return SctRel::Lt;
                }
                for (&outer_id, gval) in &env.generics.values {
                    if outer_id != caller_t
                        && let crate::GenericValue::Type(refined) = gval
                        && Self::contains_strict_sub_param(&self.normalize(refined), p, true)
                        && self.flat_type_rel(env, &Ty::Param(outer_id), caller_t, depth + 1)
                            != SctRel::None
                    {
                        return SctRel::Lt;
                    }
                }
                SctRel::None
            }
            _ => SctRel::None,
        }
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

    fn ast_flat_type_rel(
        &self,
        file: FileId,
        ty_id: syntax::TypeId,
        caller_t: DefinitionId,
        depth: usize,
    ) -> crate::sct::SctRel {
        use crate::sct::SctRel;
        if depth > 8 {
            return SctRel::None;
        }
        match &self.ast(file).ty(ty_id).value {
            syntax::Type::Named(path) if path.segments.len() == 1 => {
                if self.resolve(path.span) == Some(caller_t) {
                    SctRel::Le
                } else {
                    SctRel::None
                }
            }
            syntax::Type::Project { base, .. } | syntax::Type::Raw(base) => {
                if self.ast_flat_type_rel(file, *base, caller_t, depth + 1) != SctRel::None {
                    SctRel::Lt
                } else {
                    SctRel::None
                }
            }
            syntax::Type::Refined(Some(inner), _) => {
                self.ast_flat_type_rel(file, *inner, caller_t, depth + 1)
            }
            _ => SctRel::None,
        }
    }

    fn call_explicit_type_args_by_param(
        &self,
        caller_file: FileId,
        call_span: Span,
        callee_id: DefinitionId,
    ) -> HashMap<DefinitionId, syntax::TypeId> {
        let mut out = HashMap::new();
        let def = self.hir.definition(callee_id);
        let Some(stmt) = def.stmt else {
            return out;
        };
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return out;
        };
        let caller_ast = self.ast(caller_file);
        let Some(call_node) = caller_ast.expressions().find(|n| n.span == call_span) else {
            return out;
        };
        let syntax::Expr::Call { callee, .. } = &call_node.value else {
            return out;
        };
        let syntax::Expr::Path(path) = &caller_ast.expr(*callee).value else {
            return out;
        };
        let Some(seg) = path.segments.last() else {
            return out;
        };
        let explicit_tys: Vec<syntax::TypeId> = seg
            .arguments
            .iter()
            .filter_map(syntax::GenericArg::as_type_id)
            .collect();
        let type_params: Vec<DefinitionId> = fun
            .generics
            .iter()
            .filter(|g| !g.is_effect)
            .filter_map(|g| self.resolve(g.name.span))
            .collect();
        for (param_id, ty_id) in type_params.into_iter().zip(explicit_tys) {
            out.insert(param_id, ty_id);
        }
        out
    }

    fn record_fn_sct_call(
        &mut self,
        env: &Env,
        callee_id: DefinitionId,
        def_file: FileId,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) {
        use crate::sct::{FnSctEdge, RectSctMatrix, SctRel};

        let Some(caller_id) = env.fn_ctx.enclosing_fn else {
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
        let caller_flat_tys = self.fn_flat_type_params_for(caller_id);
        let callee_flat_tys = self.fn_flat_type_params_for(callee_id);

        if !env.fn_ctx.inline_sct_safe {
            if !self.fn_rank_measures_for(caller_id).is_empty()
                && (caller_id == callee_id || !self.fn_rank_measures_for(callee_id).is_empty())
            {
                self.proof_scratch.fn_rank_invalid.insert(caller_id);
            }
            self.proof_scratch.fn_sct_edges.push(FnSctEdge {
                caller: caller_id,
                callee: callee_id,
                mat: RectSctMatrix::new(caller_params.len(), callee_params.len()),
                rank_rel: SctRel::None,
            });
            self.proof_scratch.fn_type_sct_edges.push(FnSctEdge {
                caller: caller_id,
                callee: callee_id,
                mat: RectSctMatrix::new(caller_flat_tys.len(), callee_flat_tys.len()),
                rank_rel: SctRel::None,
            });
            return;
        }

        let explicit_ast_tys = if env.flags.checking_mapped_dependent
            && !caller_flat_tys.is_empty()
            && !callee_flat_tys.is_empty()
        {
            self.call_explicit_type_args_by_param(env.ctx.file, call_span, callee_id)
        } else {
            HashMap::new()
        };
        let mut flat_type_mat = RectSctMatrix::new(caller_flat_tys.len(), callee_flat_tys.len());
        for (dst_idx, &dst_t) in callee_flat_tys.iter().enumerate() {
            let callee_ty_opt = match generics.get(&dst_t) {
                Some(crate::GenericValue::Type(ty)) => Some(ty),
                _ => None,
            };
            for (src_idx, &src_t) in caller_flat_tys.iter().enumerate() {
                let mut rel = callee_ty_opt.map_or(SctRel::None, |callee_ty| {
                    self.flat_type_rel(env, callee_ty, src_t, 0)
                });
                if rel == SctRel::None
                    && let Some(&ast_ty_id) = explicit_ast_tys.get(&dst_t)
                {
                    rel = self.ast_flat_type_rel(env.ctx.file, ast_ty_id, src_t, 0);
                }
                if rel != SctRel::None {
                    flat_type_mat.set(src_idx, dst_idx, rel);
                }
            }
        }
        self.proof_scratch.fn_type_sct_edges.push(FnSctEdge {
            caller: caller_id,
            callee: callee_id,
            mat: flat_type_mat,
            rank_rel: SctRel::None,
        });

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
                    Code::E0710,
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
                    Code::E0710,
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
            .map(|c| self.normalize(&crate::subst::substitute(&c.result, generics)))
            .map(|ty| self.resolve_meta_bounds(ty, generics));
        let ret_has_refinement = ret_ty.as_ref().is_some_and(Self::ty_contains_refinement);
        // Mark recursion if calling any function currently on the private summary stack.
        if let Some(pos) = self
            .proof_scratch
            .active_summary_fns
            .iter()
            .position(|&fid| fid == callee_id)
        {
            for &cyc_id in self
                .proof_scratch
                .active_summary_fns
                .get(pos..)
                .unwrap_or(&[])
            {
                if let Some(acc) = self.proof_scratch.private_exit_accum.get_mut(&cyc_id) {
                    acc.saw_recursion = true;
                }
            }
        }
        let private_summary = self
            .proof_scratch
            .private_fn_summaries
            .get(&callee_id)
            .cloned();
        if exit_where_proofs.is_empty()
            && exit_where_exprs.is_empty()
            && !ret_has_refinement
            && private_summary.is_none()
        {
            return None;
        }
        let params = fun.signature.params.clone();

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
        // Seed first-class return `Ty::Refined` / `Ty::Literal` (including `NamedGuard`, `BoolSingleton`,
        // `SingletonExpr`, and `?` / `!<...>` payload refinements).
        if let Some(ref sig) = call_sig
            && let Some(ref norm_ret) = ret_ty
            && ret_has_refinement
        {
            let mut param_bound_subst = self.static_bound_substitutions(generics);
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
                generics,
                norm_ret,
                &formal_to_caller,
                &param_bound_subst,
                false,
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
            let mut param_bound_subst = self.static_bound_substitutions(generics);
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
        if let Some(ref summary) = private_summary {
            if let Some((lo, hi)) = summary.ret_int_bounds {
                if let Some(neg_lo) = lo.checked_neg() {
                    instantiated.push(super::CallReturnProof {
                        pred: crate::solver::ProofPred::diff_le(
                            None,
                            Some(super::ReturnAtom::SubjectVal(Vec::new())),
                            neg_lo,
                        ),
                        is_payload: false,
                    });
                }
                instantiated.push(super::CallReturnProof {
                    pred: crate::solver::ProofPred::diff_le(
                        Some(super::ReturnAtom::SubjectVal(Vec::new())),
                        None,
                        hi,
                    ),
                    is_payload: false,
                });
            }
            if let Some((lo, hi)) = summary.ret_len_bounds {
                if let Some(neg_lo) = lo.checked_neg() {
                    instantiated.push(super::CallReturnProof {
                        pred: crate::solver::ProofPred::diff_le(
                            None,
                            Some(super::ReturnAtom::SubjectLen(Vec::new())),
                            neg_lo,
                        ),
                        is_payload: false,
                    });
                }
                instantiated.push(super::CallReturnProof {
                    pred: crate::solver::ProofPred::diff_le(
                        Some(super::ReturnAtom::SubjectLen(Vec::new())),
                        None,
                        hi,
                    ),
                    is_payload: false,
                });
            }
            for &crate::check::RetParamOffset {
                formal_idx: p_idx,
                param_is_len,
                ret_is_len,
                ret_minus_param_ub: hi_opt,
                param_minus_ret_ub: lo_opt,
            } in &summary.ret_param_offsets
            {
                let Some(Some(caller_arg)) = arg_by_formal.get(p_idx) else {
                    continue;
                };
                let Some(arg_place) = self.resolve_place_in(env.ctx.file, *caller_arg) else {
                    continue;
                };
                let caller_atom = if param_is_len {
                    Atom::Len(arg_place)
                } else {
                    Atom::Val(arg_place)
                };
                let subj = if ret_is_len {
                    super::ReturnAtom::SubjectLen(Vec::new())
                } else {
                    super::ReturnAtom::SubjectVal(Vec::new())
                };
                if let Some(hi) = hi_opt {
                    instantiated.push(super::CallReturnProof {
                        pred: crate::solver::ProofPred::diff_le(
                            Some(subj.clone()),
                            Some(super::ReturnAtom::Caller(caller_atom.clone())),
                            hi,
                        ),
                        is_payload: false,
                    });
                }
                if let Some(lo) = lo_opt {
                    instantiated.push(super::CallReturnProof {
                        pred: crate::solver::ProofPred::diff_le(
                            Some(super::ReturnAtom::Caller(caller_atom)),
                            Some(subj),
                            lo,
                        ),
                        is_payload: false,
                    });
                }
            }
        }
        if !instantiated.is_empty() {
            env.flow
                .refinements
                .call_proofs
                .entry(call_expr)
                .or_default()
                .extend(instantiated);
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
                        self.eval_callee_guard_arg(env, def_file, e, &formal_to_caller, generics)
                    {
                        arg_vals.push(val);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Unbound);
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

    fn record_private_summary_exit(
        &mut self,
        exit_env: &Env,
        fn_id: DefinitionId,
        ret_expr: Option<ExprId>,
    ) {
        let Some(mut accum) = self.proof_scratch.private_exit_accum.remove(&fn_id) else {
            return;
        };
        let mut scratch = exit_env.flow.refinements.dbm.clone();
        let ret_val_atom = if accum.ret_is_int
            && let Some(re) = ret_expr
        {
            Some(self.expr_to_atom(exit_env.dbm_ctx(), &mut scratch, re))
        } else {
            None
        };
        let ret_len_atom = if accum.ret_has_len
            && let Some(re) = ret_expr
        {
            let t = scratch.fresh_temp();
            self.constrain_len_expr(exit_env.dbm_ctx(), &mut scratch, &t, re);
            Some(t)
        } else {
            None
        };
        if let Some(ref ra) = ret_val_atom {
            let cur = match (scratch.lb(ra), scratch.ub(ra)) {
                (Some(l), Some(h)) if l <= h => Some((l, h)),
                _ => None,
            };
            accum.ret_int_bounds = if !accum.saw_normal_exit {
                cur
            } else {
                match (accum.ret_int_bounds, cur) {
                    (Some((al, ah)), Some((cl, ch))) => Some((al.min(cl), ah.max(ch))),
                    _ => None,
                }
            };
        }
        if let Some(ref rl) = ret_len_atom {
            let cur = match (scratch.lb(rl), scratch.ub(rl)) {
                (Some(l), Some(h)) if l <= h => Some((l, h)),
                _ => None,
            };
            accum.ret_len_bounds = if !accum.saw_normal_exit {
                cur
            } else {
                match (accum.ret_len_bounds, cur) {
                    (Some((al, ah)), Some((cl, ch))) => Some((al.min(cl), ah.max(ch))),
                    _ => None,
                }
            };
        }
        let subject_atom = ret_val_atom.as_ref().or(ret_len_atom.as_ref());
        if let Some(sa) = subject_atom {
            for (idx, &(_, param_id, is_len)) in accum.scalar_params.iter().enumerate() {
                let p_atom = if is_len {
                    Atom::Len(Place::local(param_id))
                } else {
                    Atom::Val(Place::local(param_id))
                };
                let hi = scratch.diff_ub(sa, &p_atom);
                let lo = scratch.diff_ub(&p_atom, sa);
                let cur_pair = (hi.is_some() || lo.is_some()).then_some((hi, lo));
                if let Some(slot) = accum.param_offsets.get_mut(idx) {
                    *slot = if !accum.saw_normal_exit {
                        cur_pair
                    } else {
                        match (*slot, cur_pair) {
                            (Some((ahi, alo)), Some((chi, clo))) => {
                                let mhi = ahi.zip(chi).map(|(a, b)| a.max(b));
                                let mlo = alo.zip(clo).map(|(a, b)| a.max(b));
                                (mhi.is_some() || mlo.is_some()).then_some((mhi, mlo))
                            }
                            _ => None,
                        }
                    };
                }
            }
        }
        for (idx, &(_, param_id)) in accum.mut_coll_params.iter().enumerate() {
            let cur_len = Atom::Len(Place::local(param_id));
            let entry_len = Atom::EntryLen(Place::local(param_id));
            let max_d = scratch.diff_ub(&cur_len, &entry_len);
            let min_d = scratch
                .diff_ub(&entry_len, &cur_len)
                .and_then(i128::checked_neg);
            let cur_delta = (min_d.is_some() || max_d.is_some()).then_some((min_d, max_d));
            if let Some(slot) = accum.mut_len_deltas.get_mut(idx) {
                *slot = if !accum.saw_normal_exit {
                    cur_delta
                } else {
                    match (*slot, cur_delta) {
                        (Some((amin, amax)), Some((cmin, cmax))) => {
                            let mmin = amin.zip(cmin).map(|(a, b)| a.min(b));
                            let mmax = amax.zip(cmax).map(|(a, b)| a.max(b));
                            (mmin.is_some() || mmax.is_some()).then_some((mmin, mmax))
                        }
                        _ => None,
                    }
                };
            }
        }
        accum.saw_normal_exit = true;
        self.proof_scratch.private_exit_accum.insert(fn_id, accum);
    }

    // -------------------------------------------------------------------------
    // 6. Dual-Mode Verification Core
    // -------------------------------------------------------------------------
}
