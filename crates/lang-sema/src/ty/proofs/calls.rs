use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Expr, ExprId, Member, Pattern, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;

use crate::ty::{
    GenericValue, ProofAstArg, Ty, Value,
    check::{Checker, Env, Phase},
    dbm::{
        Atom, Dbm, FloatConstraint, KeyConst, PathStep, Place, ProofAtom, ProofPlace, ProofPred,
    },
    forms::partition_type_fn_params,
};

use super::{
    CallReturnProof, CallerArgRef, FalliblePayload, LinExpr, ProofArgVal, ReturnAtom,
    ReturnPredExt, TfLocal, ast_arg_to_proof_val, export_proofs_entail,
    instantiate_call_return_pred, instantiate_return_proof_pred,
};

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // 2. Guard Extraction & Instantiation Helpers
    // -------------------------------------------------------------------------

    pub(in crate::ty) fn extract_static_proof_angle_args(
        &self,
        file: FileId,
        tf_id: DefinitionId,
        angle_args: &[syntax::GenericArg],
    ) -> Option<Vec<Option<ProofAstArg>>> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def.name.span.file).ty(*ty_id).value,
                Type::Range { .. } | Type::Refined(..)
            )
        {
            return Some(Vec::new());
        }
        let (TypeDefinition::Function(tf_params, _)
        | TypeDefinition::BuiltinFunction(tf_params, _)) = &decl.definition
        else {
            return None;
        };
        let (_, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let mut bound: Vec<Option<ProofAstArg>> = vec![None; trailing.len()];
        for (idx, slot) in bound.iter_mut().enumerate() {
            match angle_args.get(idx) {
                Some(syntax::GenericArg::Value(expr)) => {
                    *slot = Some(ProofAstArg::Expr(*expr));
                }
                Some(syntax::GenericArg::Type(ty_id)) => {
                    if let Some((sub_id, _)) = self.unapplied_type_fn_in_type_arg(file, *ty_id) {
                        *slot = Some(ProofAstArg::TypeFnRef(sub_id));
                    }
                }
                _ => {}
            }
        }
        Some(bound)
    }

    /// Extract `(tf_id, extra_args_by_trailing_param_idx)` from a static proof guard AST node.
    pub(in crate::ty) fn extract_static_proof_guard(
        &self,
        guard: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ProofAstArg>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(guard)?;
        let angle_args = guard
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let bound = self.extract_static_proof_angle_args(guard.span.file, tf_id, angle_args)?;
        Some((tf_id, bound))
    }

    /// Extract `(tf_id, all_value_args)` from a standalone `where` static proof `Proof<arg0, arg1, ...>`.
    pub(in crate::ty) fn extract_where_proof(
        &self,
        path: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ProofAstArg>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(path)?;
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        let file = path.span.file;
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def.name.span.file).ty(*ty_id).value,
                Type::Range { .. } | Type::Refined(..)
            )
        {
            let angle_args = path
                .segments
                .last()
                .map(|s| s.arguments.as_slice())
                .unwrap_or(&[]);
            let arg0 = match angle_args.first() {
                Some(syntax::GenericArg::Value(expr)) => Some(ProofAstArg::Expr(*expr)),
                _ => None,
            };
            return Some((tf_id, vec![arg0]));
        }
        let (TypeDefinition::Function(tf_params, _)
        | TypeDefinition::BuiltinFunction(tf_params, _)) = &decl.definition
        else {
            return None;
        };
        let (_, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let angle_args = path
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let mut bound: Vec<Option<ProofAstArg>> = vec![None; 1 + trailing.len()];
        for (idx, slot) in bound.iter_mut().enumerate() {
            match angle_args.get(idx) {
                Some(syntax::GenericArg::Value(expr)) => {
                    *slot = Some(ProofAstArg::Expr(*expr));
                }
                Some(syntax::GenericArg::Type(ty_id)) => {
                    if let Some((sub_id, _)) = self.unapplied_type_fn_in_type_arg(file, *ty_id) {
                        *slot = Some(ProofAstArg::TypeFnRef(sub_id));
                    }
                }
                _ => {}
            }
        }
        Some((tf_id, bound))
    }

    pub(super) fn where_proofs_of(
        &self,
        sig: &syntax::Signature,
        is_exit: bool,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            if wp.is_exit == is_exit
                && let syntax::RefinementPred::Named(path) = &wp.pred
                && let Some((tf_id, args)) = self.extract_where_proof(path)
            {
                out.push((tf_id, args, wp.span));
            }
        }
        out
    }

    pub(super) fn where_expr_proofs_of(
        &self,
        sig: &syntax::Signature,
        is_exit: bool,
    ) -> Vec<(ExprId, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            if wp.is_exit == is_exit
                && let syntax::RefinementPred::Expr(expr) = wp.pred
            {
                out.push((expr, wp.span));
            }
        }
        out
    }

    // -------------------------------------------------------------------------
    // 3. Callee Entry Seeding & Default Verification
    // -------------------------------------------------------------------------

    pub(in crate::ty) fn param_static_proofs(
        &self,
        file: FileId,
        param: &syntax::Parameter,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        let skip = if param.ty.is_some() {
            self.count_leading_type_pipe_guards(&param.guards)
        } else {
            0
        };
        for guard in param.guards.get(skip..).unwrap_or(&[]) {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                && !self.is_type_transformer_readonly(tf_id)
                && !self.is_type_guard_readonly(tf_id)
            {
                out.push((tf_id, extra, guard.span));
            }
        }
        if let Some(ty_id) = param.ty
            && let Type::Refined(_, preds) = &self.ast(file).ty(ty_id).value
        {
            for pred in preds {
                if let syntax::RefinementPred::Named(guard) = pred
                    && let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                {
                    if self.is_type_transformer_readonly(tf_id) {
                        out.clear();
                    } else if !self.is_type_guard_readonly(tf_id) {
                        out.push((tf_id, extra, guard.span));
                    }
                }
            }
        }
        out
    }

    pub(super) fn return_static_proofs(
        &self,
        file: FileId,
        sig: &syntax::Signature,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        let skip = if sig.result.is_some() {
            self.count_leading_type_pipe_guards(&sig.guards)
        } else {
            0
        };
        for guard in sig.guards.get(skip..).unwrap_or(&[]) {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                && !self.is_type_transformer_readonly(tf_id)
                && !self.is_type_guard_readonly(tf_id)
            {
                out.push((tf_id, extra, guard.span));
            }
        }
        if let Some(res_ty) = sig.result
            && let syntax::Type::Refined(_, preds) = &self.ast(file).ty(res_ty).value
        {
            for pred in preds {
                if let syntax::RefinementPred::Named(guard) = pred
                    && let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                {
                    if self.is_type_transformer_readonly(tf_id) {
                        out.clear();
                    } else if !self.is_type_guard_readonly(tf_id) {
                        out.push((tf_id, extra, guard.span));
                    }
                }
            }
        }
        out
    }

    pub(in crate::ty) fn seed_fn_param_proofs(&mut self, env: &mut Env, fun: &syntax::Function) {
        for p in &fun.signature.params {
            if p.is_meta {
                continue;
            }
            let Some(name) = &p.name else { continue };
            let Some(param_id) = self.resolve(name.span) else {
                continue;
            };
            if let Some(param_ty) = self.bindings.get(&param_id).cloned() {
                let param_place = Place::local(param_id);
                self.seed_ty_refinements(env, &param_place, &param_ty);
            }
            for (tf_id, extra, _) in self.param_static_proofs(env.ctx.file, p) {
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Place(Place::local(param_id)));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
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
        for (tf_id, args, _) in self.where_proofs_of(&fun.signature, false) {
            let arg_vals: Vec<ProofArgVal> = args.into_iter().map(ast_arg_to_proof_val).collect();
            let mut scratch = env.flow.refinements.dbm.clone();
            if let Ok(Some(pred)) =
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.flow.refinements.dbm = scratch;
            }
        }
        for (expr, _) in self.where_expr_proofs_of(&fun.signature, false) {
            self.relate_proofs(env, expr, true);
        }
        // Seed call-entry ghost atoms (`EntryVal` / `EntryLen`) for parameters so `pre(...)`
        // postconditions can relate exit state to call-entry state at zero runtime cost.
        if !fun.signature.guards.is_empty()
            || fun.signature.where_proofs.iter().any(|wp| wp.is_exit)
        {
            for param in &fun.signature.params {
                if param.is_meta {
                    continue;
                }
                if let Some(name) = &param.name
                    && let Some(pid) = self.resolve(name.span)
                {
                    let place = Place::local(pid);
                    env.flow.refinements.dbm.add_eq(
                        Atom::EntryVal(place.clone()),
                        Atom::Val(place.clone()),
                        0,
                    );
                    env.flow.refinements.dbm.add_eq(
                        Atom::EntryLen(place.clone()),
                        Atom::Len(place),
                        0,
                    );
                }
            }
        }
    }

    pub(in crate::ty) fn verify_binding_proofs(
        &mut self,
        env: &mut Env,
        guards: &[syntax::Path],
        value_expr: ExprId,
    ) {
        if env.flags.shadow {
            return;
        }
        let val_span = self.ast(env.ctx.file).expr(value_expr).span;
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(value_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                env,
                tf_id,
                &arg_vals,
                val_span,
                guard.span,
                "binding value does not satisfy static proof",
            );
        }
    }

    pub(in crate::ty) fn seed_binding_guard_proofs(
        &mut self,
        env: &mut Env,
        pattern: syntax::PatternId,
        guards: &[syntax::Path],
    ) {
        let Pattern::Binding(_, name) = &self.ast(env.ctx.file).pattern(pattern).value else {
            return;
        };
        let Some(local_id) = self.resolve(name.span) else {
            return;
        };
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Place(Place::local(local_id)));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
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

    pub(in crate::ty) fn check_default_param_proofs(
        &mut self,
        env: &mut Env,
        fun: &syntax::Function,
        param_idx: usize,
        default_expr: ExprId,
    ) {
        let Some(p) = fun.signature.params.get(param_idx) else {
            return;
        };
        if p.is_meta || env.flags.shadow {
            return;
        }
        let default_span = self.ast(env.ctx.file).expr(default_expr).span;
        for (tf_id, extra, guard_span) in self.param_static_proofs(env.ctx.file, p) {
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(default_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                env,
                tf_id,
                &arg_vals,
                default_span,
                guard_span,
                "default argument does not satisfy static proof",
            );
        }
    }

    // -------------------------------------------------------------------------
    // 4. Callee Exit Return Proof Verification (with active `defer` invalidation!)
    // -------------------------------------------------------------------------

    pub(in crate::ty) fn verify_fn_return_proofs(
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
                syntax::RefinementPred::Range { .. } => {}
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

    pub(in crate::ty) fn check_call_param_proofs(
        &mut self,
        env: &mut Env,
        callee_id: DefinitionId,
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

        let is_bounds_intrinsic = matches!(
            self.hir.intrinsic(callee_id),
            Some(Intrinsic::ArraySwap | Intrinsic::ArrayRemove | Intrinsic::StringAt)
        ) || self.is_array_stdlib_callee(callee_id, "insert");
        let failure_code = if is_bounds_intrinsic {
            Code::E0362
        } else {
            Code::E0323
        };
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
                    arg_span,
                    guard_span,
                    "argument does not satisfy static proof",
                    failure_code,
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
                call_span,
                guard_span,
                "call does not satisfy static proof",
                failure_code,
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
            let mut param_bound_subst: HashMap<DefinitionId, crate::ty::BoundExpr> = HashMap::new();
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
                self.extract_implicit_index_bindings(
                    env,
                    &param.ty,
                    *caller_expr,
                    &mut param_bound_subst,
                );
            }
            // 3. Verify each refined/literal parameter type against its caller argument!
            let mut ref_all_ok = true;
            let mut had_ref = false;
            for (idx, param) in call_sig.parameters.iter().enumerate() {
                let Some(Some(caller_expr)) = arg_by_formal.get(idx) else {
                    continue;
                };
                let norm_param = self.normalize(&param.ty);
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
                if !wp.is_exit
                    && let syntax::RefinementPred::Expr(pred_expr) = &wp.pred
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
    }

    pub(in crate::ty) fn seed_call_return_proofs(
        &mut self,
        env: &mut Env,
        callee_id: DefinitionId,
        arg_by_formal: &[Option<ExprId>],
        call_expr: ExprId,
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
        let ret_proofs = self.return_static_proofs(def_file, &fun.signature);
        let exit_where_proofs = self.where_proofs_of(&fun.signature, true);
        let exit_where_exprs: Vec<ExprId> = fun
            .signature
            .where_proofs
            .iter()
            .filter_map(|wp| {
                if wp.is_exit
                    && let syntax::RefinementPred::Expr(e) = &wp.pred
                {
                    Some(*e)
                } else {
                    None
                }
            })
            .collect();
        let call_sig = self.callables.get(&callee_id).cloned();
        let ret_ty = call_sig.as_ref().map(|c| self.normalize(&c.result));
        let ret_has_refinement = ret_ty.as_ref().is_some_and(Self::ty_contains_refinement);
        if ret_proofs.is_empty()
            && exit_where_proofs.is_empty()
            && exit_where_exprs.is_empty()
            && !ret_has_refinement
        {
            return;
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
            let mut param_bound_subst: HashMap<DefinitionId, crate::ty::BoundExpr> = HashMap::new();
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
            let mut param_bound_subst: HashMap<DefinitionId, crate::ty::BoundExpr> = HashMap::new();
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
                .is_some_and(|t| t.erased_base() == Ty::F64);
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
                    Some(ProofAstArg::TypeFnRef(pred_id)) => {
                        tf_args.push(TfLocal::TypeFnRef(pred_id));
                    }
                    Some(ProofAstArg::Expr(e))
                        if matches!(self.ast(def_file).expr(e).value, Expr::Closure { .. }) =>
                    {
                        tf_args.push(TfLocal::Closure(def_file, e));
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
                                    .is_some_and(|t| t.erased_base() == Ty::F64)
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
                if let Some(e) = opt {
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
    }

    pub(in crate::ty) fn apply_call_proof_to_place(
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

    pub(super) fn verify_proof_obligation(
        &mut self,
        env: &mut Env,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) -> bool {
        let mut scratch = env.flow.refinements.dbm.clone();
        self.verify_proof_obligation_with_scratch(
            env,
            &mut scratch,
            tf_id,
            arg_vals,
            report_span,
            guard_span,
            msg_prefix,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_proof_obligation_with_scratch(
        &mut self,
        env: &mut Env,
        scratch: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) -> bool {
        self.verify_proof_obligation_with_scratch_code(
            env,
            scratch,
            tf_id,
            arg_vals,
            report_span,
            guard_span,
            msg_prefix,
            Code::E0323,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::ty) fn verify_proof_obligation_with_scratch_code(
        &mut self,
        env: &mut Env,
        scratch: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) -> bool {
        // Mode A: If all arguments resolve to compile-time constants, evaluate via static evaluator!
        if let Some(const_values) = self.try_const_proof_args(env, scratch, arg_vals) {
            return self.eval_type_fn_const(
                env,
                tf_id,
                const_values,
                report_span,
                guard_span,
                msg_prefix,
                failure_code,
            );
        }
        // Mode B: Symbolic DBM verification.
        let goal = match self.lower_and_instantiate_proof(env, scratch, tf_id, arg_vals) {
            Ok(g) => g,
            Err(err) => {
                let diag = Diagnostic::error(
                    Code::E0306,
                    report_span,
                    format!(
                        "static proof '{}' cannot be checked on a runtime value: {}",
                        self.hir.definition(tf_id).name.value,
                        err.reason
                    ),
                )
                .with_label(err.span, "non-decidable construct here");
                self.diagnostics.push(diag);
                return false;
            }
        };
        let satisfied = goal.as_ref().is_some_and(|g| scratch.entails(g));
        if !satisfied {
            let tf_name = self.hir.definition(tf_id).name.value.clone();
            let mut diag = Diagnostic::error(
                failure_code,
                report_span,
                format!("{msg_prefix} '{tf_name}'"),
            );
            if !self.hir.is_stdlib_file(guard_span.file) {
                diag = diag.with_label(guard_span, "required by this static proof");
            }
            if let Some(ref g) = goal {
                self.attach_proof_failure_notes(&mut diag, scratch, g);
            }
            self.diagnostics.push(diag);
        }
        satisfied
    }

    pub(super) fn try_const_proof_args(
        &self,
        env: &Env,
        dbm: &Dbm,
        arg_vals: &[ProofArgVal],
    ) -> Option<Vec<Value>> {
        let mut out = Vec::with_capacity(arg_vals.len());
        for arg in arg_vals {
            match arg {
                ProofArgVal::Const(c) => out.push(Value::Int((*c).into())),
                ProofArgVal::KeyConst(kc) => out.push(match kc {
                    KeyConst::Int(c) => Value::Int((*c).into()),
                    KeyConst::Str(s) => Value::Str(s.clone()),
                    KeyConst::Bool(b) => Value::Bool(*b),
                    KeyConst::Bytes(b) => Value::Bytes(b.clone()),
                    KeyConst::Unit => Value::Unit,
                    KeyConst::F64(bits) => Value::F64(*bits),
                }),
                ProofArgVal::Atom(a) => {
                    let c = dbm.exact(a)?;
                    out.push(Value::Int(c.into()));
                }
                ProofArgVal::Place(p) => {
                    let c = dbm.exact(&Atom::Val(p.clone()))?;
                    out.push(Value::Int(c.into()));
                }
                ProofArgVal::TypeFnRef(id) => out.push(Value::TypeFnRef(*id)),
                ProofArgVal::Closure(..) => return None,
                ProofArgVal::Range {
                    lo, hi, inclusive, ..
                } => {
                    let lo_v = match lo.as_deref() {
                        Some(v) => Some(Box::new(
                            self.try_const_proof_args(env, dbm, std::slice::from_ref(v))?
                                .pop()?,
                        )),
                        None => None,
                    };
                    let hi_v = match hi.as_deref() {
                        Some(v) => Some(Box::new(
                            self.try_const_proof_args(env, dbm, std::slice::from_ref(v))?
                                .pop()?,
                        )),
                        None => None,
                    };
                    out.push(Value::Range {
                        lo: lo_v,
                        hi: hi_v,
                        inclusive: *inclusive,
                    });
                }
                ProofArgVal::Expr(e) => {
                    if let Expr::Range {
                        start,
                        end,
                        inclusive,
                    } = self.ast(env.ctx.file).expr(*e).value
                    {
                        let lo_v = match start {
                            Some(lo_e) => Some(Box::new(
                                self.try_const_proof_args(env, dbm, &[ProofArgVal::Expr(lo_e)])?
                                    .pop()?,
                            )),
                            None => None,
                        };
                        let hi_v = match end {
                            Some(hi_e) => Some(Box::new(
                                self.try_const_proof_args(env, dbm, &[ProofArgVal::Expr(hi_e)])?
                                    .pop()?,
                            )),
                            None => None,
                        };
                        out.push(Value::Range {
                            lo: lo_v,
                            hi: hi_v,
                            inclusive,
                        });
                    } else if let Some(c) = self.const_int_in_dbm(env, dbm, *e) {
                        out.push(Value::Int(c.into()));
                    } else if let Some(val) = self
                        .staging
                        .static_values
                        .get(&self.ast(env.ctx.file).expr(*e).span)
                    {
                        out.push(val.clone());
                    } else if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(*e).value
                        && let Ok(val) = crate::ty::literal(lit)
                    {
                        out.push(val);
                    } else {
                        return None;
                    }
                }
                ProofArgVal::TupleExprs(exprs) => {
                    let mut elems = Vec::with_capacity(exprs.len());
                    for &e in exprs {
                        if let Some(c) = self.const_int_in_dbm(env, dbm, e) {
                            elems.push(Value::Int(c.into()));
                        } else if let Some(val) = self
                            .staging
                            .static_values
                            .get(&self.ast(env.ctx.file).expr(e).span)
                        {
                            elems.push(val.clone());
                        } else if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(e).value
                            && let Ok(val) = crate::ty::literal(lit)
                        {
                            elems.push(val);
                        } else {
                            return None;
                        }
                    }
                    out.push(Value::Tuple(elems));
                }
            }
        }
        Some(out)
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::ty) fn eval_type_fn_const(
        &mut self,
        env: &Env,
        tf_id: DefinitionId,
        const_values: Vec<Value>,
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else { return true };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return true;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && let Type::Range {
                start,
                end,
                inclusive,
            } = &self.ast(def_file).ty(*ty_id).value
        {
            let start = *start;
            let end = *end;
            let inclusive = *inclusive;
            let ok = match const_values.first() {
                Some(Value::Int(val)) => {
                    let lo_ok = start
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|lo| val >= &lo);
                    let hi_ok = end
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|hi| if inclusive { val <= &hi } else { val < &hi });
                    Some(lo_ok && hi_ok)
                }
                Some(Value::F64(bits)) => {
                    let val = f64::from_bits(*bits);
                    if val.is_nan() {
                        Some(false)
                    } else {
                        let lo_ok = start
                            .and_then(|e| self.eval_const_f64_bound(def_file, e))
                            .is_none_or(|lo| val >= lo);
                        let hi_ok = end
                            .and_then(|e| self.eval_const_f64_bound(def_file, e))
                            .is_none_or(|hi| if inclusive { val <= hi } else { val < hi });
                        Some(lo_ok && hi_ok)
                    }
                }
                _ => None,
            };
            if let Some(false) = ok {
                let tf_name = self.hir.definition(tf_id).name.value.clone();
                let mut diag = Diagnostic::error(
                    failure_code,
                    report_span,
                    format!("{msg_prefix} '{tf_name}'"),
                );
                if !self.hir.is_stdlib_file(guard_span.file) {
                    diag = diag.with_label(guard_span, "required by this static proof");
                }
                self.diagnostics.push(diag);
                return false;
            }
            return true;
        }
        if matches!(decl.definition, TypeDefinition::BuiltinFunction(_, _)) {
            let Some(intrinsic @ Intrinsic::KeyIn) = self.hir.intrinsic(tf_id) else {
                return true;
            };
            return match self.eval_primitive(env, intrinsic, const_values, report_span) {
                Ok(Value::Bool(true)) => true,
                Ok(Value::Bool(false)) => {
                    let tf_name = self.hir.definition(tf_id).name.value.clone();
                    let mut diag = Diagnostic::error(
                        failure_code,
                        report_span,
                        format!("{msg_prefix} '{tf_name}'"),
                    );
                    if !self.hir.is_stdlib_file(guard_span.file) {
                        diag = diag.with_label(guard_span, "required by this static proof");
                    }
                    self.diagnostics.push(diag);
                    false
                }
                _ => true,
            };
        }
        let TypeDefinition::Function(params, body) = &decl.definition else {
            return true;
        };
        let params = params.clone();
        let body = *body;
        let (type_params, Some(subject), trailing) = partition_type_fn_params(&params) else {
            return true;
        };
        let mut local = Env::new(def_file, def.scope);
        local.ctx.phase = Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(report_span);
        let mut subst = HashMap::new();
        let mut type_param_ids = Vec::new();
        for tp in type_params {
            if let Some(pid) = self.resolve(tp.name.span) {
                let gv = GenericValue::Type(self.fresh());
                subst.insert(pid, gv.clone());
                local.generics_mut().values.insert(pid, gv);
                type_param_ids.push(pid);
            }
        }
        let mut value_params: Vec<&syntax::GenericParam> = Vec::with_capacity(1 + trailing.len());
        value_params.push(subject);
        value_params.extend(trailing.iter());
        let mut bound_params: Vec<(&syntax::GenericParam, GenericValue)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            if let Some(id) = self.resolve(param.name.span)
                && let Some(val) = const_values.get(idx)
            {
                if !type_param_ids.is_empty() {
                    let actual_ty = self.value_static_ty(env, val);
                    if actual_ty != Ty::Unknown {
                        let param_ty = self
                            .value_generic_param_type(&mut local, param)
                            .unwrap_or(Ty::Unknown);
                        let expected_ty = crate::ty::check::substitute(&param_ty, &subst);
                        let _ = self.fits(&local, &actual_ty, &expected_ty);
                    }
                }
                let gv = GenericValue::Data(val.clone());
                local.generics_mut().values.insert(id, gv.clone());
                bound_params.push((param, gv));
            }
        }
        for pid in type_param_ids {
            if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                let norm = self.normalize(actual);
                if !matches!(norm, Ty::Infer(_)) {
                    local
                        .generics_mut()
                        .values
                        .insert(pid, GenericValue::Type(norm));
                }
            }
        }
        let diags_before = self.diagnostics.len();
        for (param, val) in bound_params {
            self.validate_static_checks(&mut local, param, &val, report_span);
        }
        if self.diagnostics.len() > diags_before {
            return false;
        }
        self.guards.stack.push(tf_id);
        let result = self.evaluate_static(&local, body);
        self.guards.stack.pop();
        match result {
            Ok(Value::Bool(true)) | Err(crate::ty::eval::Signal::Return(Value::Bool(true))) => true,
            Ok(Value::Bool(false)) | Err(crate::ty::eval::Signal::Return(Value::Bool(false))) => {
                let tf_name = self.hir.definition(tf_id).name.value.clone();
                let mut diag = Diagnostic::error(
                    failure_code,
                    report_span,
                    format!("{msg_prefix} '{tf_name}'"),
                );
                if !self.hir.is_stdlib_file(guard_span.file) {
                    diag = diag.with_label(guard_span, "required by this static proof");
                }
                self.diagnostics.push(diag);
                false
            }
            Err(crate::ty::eval::Signal::Dependent(_)) => {
                // Fall back to Mode B if static eval hit a dependent type parameter.
                let mut scratch = env.flow.refinements.dbm.clone();
                let arg_vals: Vec<ProofArgVal> = const_values
                    .iter()
                    .filter_map(|v| match v {
                        Value::Int(n) => n.to_i128().map(ProofArgVal::Const),
                        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                        Value::TypeFnRef(id) => Some(ProofArgVal::TypeFnRef(*id)),
                        _ => None,
                    })
                    .collect();
                if arg_vals.len() != const_values.len() {
                    return true;
                }
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                    .ok()
                    .flatten()
                    .is_some_and(|g| scratch.entails(&g))
            }
            other => {
                self.finish_eval_unrecorded(report_span, other, true);
                false
            }
        }
    }

    pub(in crate::ty) fn instantiate_proof_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pred: &ProofPred<ProofAtom>,
        arg_vals: &[ProofArgVal],
    ) -> Option<ProofPred<Atom>> {
        let mut cache: HashMap<ProofAtom, Atom> = HashMap::new();
        self.instantiate_proof_pred_rec(env, dbm, pred, arg_vals, &mut cache)
    }

    pub(super) fn instantiate_proof_pred_rec(
        &self,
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
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => ProofPred::FloatBound {
                atom: self.resolve_proof_membership_atom(env, dbm, atom, arg_vals)?,
                constraint: *constraint,
                rhs: match rhs {
                    Some(r) => Some(self.resolve_proof_membership_atom(env, dbm, r, arg_vals)?),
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
        };
        cache.insert(pa.clone(), atom.clone());
        Some(atom)
    }

    pub(super) fn resolve_proof_bool_pred(
        &self,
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
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().cloned());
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

    pub(super) fn lower_expr_to_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<ProofPred<Atom>> {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            Expr::Literal(lit) => match crate::ty::literal(lit).ok()? {
                Value::Bool(true) => Some(ProofPred::True),
                Value::Bool(false) => Some(ProofPred::False),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "!" => {
                Some(self.lower_expr_to_pred(env, dbm, *value)?.negate())
            }
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Some(ProofPred::and(vec![
                    self.lower_expr_to_pred(env, dbm, *left)?,
                    self.lower_expr_to_pred(env, dbm, *right)?,
                ])),
                "||" => Some(ProofPred::or(vec![
                    self.lower_expr_to_pred(env, dbm, *left)?,
                    self.lower_expr_to_pred(env, dbm, *right)?,
                ])),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    if let (Some(l), Some(r)) = (
                        self.lower_proof_expr_to_lin(env, dbm, *left),
                        self.lower_proof_expr_to_lin(env, dbm, *right),
                    ) {
                        return LinExpr::compare(&op.value, l, r);
                    }
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let is_f64_zero = |e: ExprId, dbm: &mut Dbm| -> bool {
                            matches!(
                                self.key_expr_to_atom(env, dbm, e),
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
                                && let (Some(lp), Some(rp)) =
                                    (self.resolve_place(env, *sl), self.resolve_place(env, *sr))
                                && lp == rp
                            {
                                return Some(lp);
                            }
                            None
                        };
                        let finite_place = if is_f64_zero(*right, dbm) {
                            self_sub_place(*left)
                        } else if is_f64_zero(*left, dbm) {
                            self_sub_place(*right)
                        } else {
                            None
                        };
                        if let Some(fp) = finite_place {
                            return Some(ProofPred::FloatBound {
                                atom: Atom::Val(fp),
                                constraint: FloatConstraint::Finite,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                        if let (Some(lp), Some(rp)) = (
                            self.resolve_place(env, *left),
                            self.resolve_place(env, *right),
                        ) && lp == rp
                            && self
                                .types
                                .get(&ast.expr(*left).span)
                                .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::F64))
                        {
                            return Some(ProofPred::FloatBound {
                                atom: Atom::Val(lp),
                                constraint: FloatConstraint::NonNaN,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                    }
                    if matches!(op.value.as_str(), "==" | "!=")
                        && let (Some(l), Some(r)) = (
                            self.lower_expr_to_pred(env, dbm, *left),
                            self.lower_expr_to_pred(env, dbm, *right),
                        )
                    {
                        return Some(if op.value == "==" {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.negate(), r.clone()]),
                                ProofPred::or(vec![l, r.negate()]),
                            ])
                        } else {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.clone(), r.clone()]),
                                ProofPred::or(vec![l.negate(), r.negate()]),
                            ])
                        });
                    }
                    None
                }
                _ => None,
            },
            Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    if let Some(v_lin) = self.lower_proof_expr_to_lin(env, dbm, *value) {
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_lin = self.lower_proof_expr_to_lin(env, dbm, *lo)?;
                            parts.push(LinExpr::compare(">=", v_lin.clone(), lo_lin)?);
                        }
                        if let Some(hi) = end {
                            let hi_lin = self.lower_proof_expr_to_lin(env, dbm, *hi)?;
                            let op = if *inclusive { "<=" } else { "<" };
                            parts.push(LinExpr::compare(op, v_lin, hi_lin)?);
                        }
                        return Some(ProofPred::and(parts));
                    }
                    if let Some(v_place) = self.resolve_place(env, *value) {
                        let atom = Atom::Val(v_place);
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_atom = self.key_expr_to_atom(env, dbm, *lo)?;
                            parts.push(ProofPred::FloatBound {
                                atom: atom.clone(),
                                constraint: FloatConstraint::Ge,
                                rhs: Some(lo_atom),
                                negated: false,
                            });
                        }
                        if let Some(hi) = end {
                            let hi_atom = self.key_expr_to_atom(env, dbm, *hi)?;
                            parts.push(ProofPred::FloatBound {
                                atom,
                                constraint: if *inclusive {
                                    FloatConstraint::Le
                                } else {
                                    FloatConstraint::Lt
                                },
                                rhs: Some(hi_atom),
                                negated: false,
                            });
                        }
                        if !parts.is_empty() {
                            return Some(ProofPred::and(parts));
                        }
                    }
                    None
                }
                syntax::InTarget::Expr(target_expr) => {
                    let c_place = self.resolve_place(env, *target_expr)?;
                    let k_atom = self.key_expr_to_atom(env, dbm, *value)?;
                    Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    })
                }
            },
            Expr::Call { callee, args } => {
                if let Some(proofs) = env.flow.refinements.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload || !cp.pred.mentions_subject_as_bool() {
                            continue;
                        }
                        let p_true = cp.pred.subst_subject_bool(true);
                        let p_false = cp.pred.subst_subject_bool(false);
                        if p_true != ProofPred::True
                            && p_false == p_true.negate()
                            && let Some(pred) = p_true.map_atoms(&mut |ra| match ra {
                                ReturnAtom::Caller(a) => Some(a.clone()),
                                _ => None,
                            })
                        {
                            return Some(pred);
                        }
                    }
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::KeyIn)
                    && let [k_arg, c_arg] = args.as_slice()
                    && let Some(c_place) = self.resolve_place(env, c_arg.value)
                    && let Some(k_atom) = self.key_expr_to_atom(env, dbm, k_arg.value)
                {
                    return Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    });
                }
                None
            }
            Expr::Path(path) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.ctx.file, expr)
                    && intr == Intrinsic::KeyIn
                    && let [k_arg, c_arg] = val_args.as_slice()
                    && let Some(c_place) = self.resolve_place(env, *c_arg)
                    && let Some(k_atom) = self.key_expr_to_atom(env, dbm, *k_arg)
                {
                    return Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    });
                }
                if let Some(id) = self.resolve(path.span)
                    && let Some(Value::Bool(b)) = self.static_constant_value(id)
                {
                    return Some(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    });
                }
                self.resolve_place(env, expr).map(|p| ProofPred::Bool {
                    atom: Atom::Val(p),
                    negated: false,
                })
            }
            Expr::Member { safe: false, .. } => {
                self.resolve_place(env, expr).map(|p| ProofPred::Bool {
                    atom: Atom::Val(p),
                    negated: false,
                })
            }
            _ => None,
        }
    }

    pub(super) fn lower_proof_expr_to_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<LinExpr<Atom>> {
        let ast = self.ast(env.ctx.file);
        let span = ast.expr(expr).span;
        if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Some(LinExpr::Const(c));
        }
        match &ast.expr(expr).value {
            Expr::Literal(lit) => match crate::ty::literal(lit).ok()? {
                Value::Int(n) => n.to_i128().map(LinExpr::Const),
                _ => None,
            },
            Expr::Path(path) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(env.ctx.file, expr)
                    && let Some(p) = self.resolve_place(env, inner_arg)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(LinExpr::Pos {
                        atom: Atom::EntryLen(p),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.ctx.file, expr) {
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.resolve_place(env, *arg)
                    {
                        dbm.ensure_atom(Atom::EntryVal(p.clone()));
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        if let Some((_, Intrinsic::Pre, inner_args)) =
                            self.erased_type_fn_call(env.ctx.file, *arg)
                            && let [inner_arg] = inner_args.as_slice()
                            && let Some(p) = self.resolve_place(env, *inner_arg)
                        {
                            dbm.ensure_atom(Atom::EntryLen(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::EntryLen(p),
                                offset: 0,
                            });
                        }
                        if let Some(p) = self.resolve_place(env, *arg) {
                            dbm.ensure_atom(Atom::Len(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(env, dbm, &t, *arg);
                        return Some(LinExpr::Pos { atom: t, offset: 0 });
                    }
                }
                if let Some(id) = self.resolve(path.span)
                    && let Some(Value::Int(n)) = self.static_constant_value(id)
                    && let Some(c) = n.to_i128()
                {
                    return Some(LinExpr::Const(c));
                }
                if !self.is_int_expr(env, expr) {
                    return None;
                }
                let p = self.resolve_place(env, expr)?;
                dbm.ensure_atom(Atom::Val(p.clone()));
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Member { safe: false, .. } => {
                if !self.is_int_expr(env, expr) {
                    return None;
                }
                let p = self.resolve_place(env, expr)?;
                dbm.ensure_atom(Atom::Val(p.clone()));
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Call { callee, args } => {
                let call_span = ast.expr(expr).span;
                if let Some(Value::Int(n)) = self.staging.static_values.get(&call_span)
                    && let Some(c) = n.to_i128()
                {
                    return Some(LinExpr::Const(c));
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                        && let [arg] = args.as_slice()
                        && let Some(p) = self.resolve_place(env, arg.value)
                    {
                        dbm.ensure_atom(Atom::EntryVal(p.clone()));
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    ) && let [arg] = args.as_slice()
                    {
                        if let Expr::Call {
                            callee: inner_callee,
                            args: inner_args,
                        } = &ast.expr(arg.value).value
                            && let Expr::Path(inner_path) = &ast.expr(*inner_callee).value
                            && let Some(inner_id) = self.resolve(inner_path.span)
                            && self.hir.intrinsic(inner_id) == Some(Intrinsic::Pre)
                            && let [inner_arg] = inner_args.as_slice()
                            && let Some(p) = self.resolve_place(env, inner_arg.value)
                        {
                            dbm.ensure_atom(Atom::EntryLen(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::EntryLen(p),
                                offset: 0,
                            });
                        }
                        if let Some(p) = self.resolve_place(env, arg.value) {
                            dbm.ensure_atom(Atom::Len(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(env, dbm, &t, arg.value);
                        return Some(LinExpr::Pos { atom: t, offset: 0 });
                    }
                }
                None
            }
            Expr::Raw(_) => {
                if self.is_int_expr(env, expr)
                    && let Some(p) = self.resolve_place(env, expr)
                {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(LinExpr::Pos {
                        atom: Atom::Val(p),
                        offset: 0,
                    });
                }
                None
            }
            Expr::Unary { op, value } if op.value == "-" => {
                self.lower_proof_expr_to_lin(env, dbm, *value)?.neg()
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_proof_expr_to_lin(env, dbm, *left)?;
                let r = self.lower_proof_expr_to_lin(env, dbm, *right)?;
                if op.value == "+" { l.add(r) } else { l.sub(r) }
            }
            _ => None,
        }
    }

    /// Resolves container/key atoms for `ProofPred::Contains` without registering non-integer places in the DBM matrix.
    pub(super) fn resolve_proof_membership_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        match pa {
            ProofAtom::Const(kc) => Some(Atom::KeyConst(kc.clone())),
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
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().cloned());
                        Some(Atom::Val(p))
                    }
                    ProofArgVal::Expr(e) => {
                        if pp.path.is_empty()
                            && let Expr::Raw(base) = &self.ast(env.ctx.file).expr(*e).value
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
                        if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                            return Some(Atom::Val(p));
                        }
                        let projected = self.project_expr_path(env, *e, &pp.path)?;
                        self.key_expr_to_atom(env, dbm, projected)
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
                        self.key_expr_to_atom(env, dbm, projected)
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
                let mut p = base.clone();
                p.path.extend(pp.path.iter().cloned());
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
                    let atom = if pp.is_entry {
                        Atom::EntryVal(p)
                    } else {
                        Atom::Val(p)
                    };
                    dbm.ensure_atom(atom.clone());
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
                    return Some(atom);
                }
                let t = dbm.fresh_temp();
                self.constrain_expr(env, dbm, &t, projected);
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
                self.constrain_expr(env, dbm, &t, projected);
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
            ProofArgVal::Atom(a) if pp.path.is_empty() => {
                dbm.ensure_atom(a.clone());
                Some(a.clone())
            }
            ProofArgVal::Place(base) => {
                let mut p = base.clone();
                p.path.extend(pp.path.iter().cloned());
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
                    && let Expr::Raw(base) = &self.ast(env.ctx.file).expr(*e).value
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
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let projected = self.project_expr_path(env, *e, &pp.path)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let t = dbm.fresh_temp();
                self.constrain_len_expr(env, dbm, &t, projected);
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
                self.constrain_len_expr(env, dbm, &t, projected);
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
            base.path.extend(path.iter().cloned());
            return Some(base);
        }
        let (first_seg, rest_path) = path.split_first()?;
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            Expr::Record { fields, .. } => {
                let PathStep::Field(name) = first_seg else {
                    return None;
                };
                let field = fields.iter().find(|f| f.name.value == *name)?;
                if let Some(val) = field.value {
                    self.project_expr_to_place(env, val, rest_path)
                } else {
                    let id = self.resolve(field.name.span)?;
                    let mut p = Place::local(id);
                    p.path.extend(rest_path.iter().cloned());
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
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.project_expr_to_place(env, tail, path)
                } else {
                    None
                }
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
                        if let Some(&last) = statements.last()
                            && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                        {
                            expr = tail;
                        } else {
                            return None;
                        }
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
                Expr::Record { fields, .. } => {
                    let PathStep::Field(name) = seg else {
                        return None;
                    };
                    let field = fields.iter().find(|f| f.name.value == *name)?;
                    expr = field.value?;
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

    /// Evaluate a callee's whitelisted `GuardArg` expression (in `def_file`, referencing formal
    /// parameters, literals, constants, or field paths) into a caller-side `ProofArgVal`.
    pub(in crate::ty) fn eval_callee_guard_arg(
        &self,
        env: &Env,
        def_file: FileId,
        guard_arg: ProofAstArg,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<ProofArgVal> {
        let guard_arg = match guard_arg {
            ProofAstArg::TypeFnRef(id) => return Some(ProofArgVal::TypeFnRef(id)),
            ProofAstArg::Expr(e) => e,
        };
        let ast = self.ast(def_file);
        if let Some(val) = self.staging.static_values.get(&ast.expr(guard_arg).span) {
            return match val {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                _ => None,
            };
        }
        match &ast.expr(guard_arg).value {
            Expr::Closure { .. } => Some(ProofArgVal::Closure(def_file, guard_arg)),
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let is_float = (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&ast.expr(b).span)
                        .is_some_and(|t| t.erased_base() == Ty::F64)
                });
                let lo = match start {
                    Some(e) => Some(Box::new(self.eval_callee_guard_arg(
                        env,
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_caller,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.eval_callee_guard_arg(
                        env,
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_caller,
                    )?)),
                    None => None,
                };
                Some(ProofArgVal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                })
            }
            Expr::Literal(lit) => match crate::ty::literal(lit).ok()? {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(bits))),
                Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&caller_expr) = formal_to_caller.get(&id) {
                    return Some(ProofArgVal::Expr(caller_expr));
                }
                if let Some(val) = self.static_constant_value(id) {
                    return match val {
                        Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                        _ => None,
                    };
                }
                if self.hir.definition(id).kind == lang_hir::DefinitionKind::Local {
                    return Some(ProofArgVal::Place(Place::local(id)));
                }
                None
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_val = self.eval_callee_guard_arg(
                    env,
                    def_file,
                    ProofAstArg::Expr(*base),
                    formal_to_caller,
                )?;
                let seg = match member {
                    Member::Name(n) => PathStep::Field(n.value.clone()),
                    Member::Index(n) => PathStep::Tuple(n.value.parse().ok()?),
                    Member::Computed(_) => return None,
                };
                match base_val {
                    ProofArgVal::Place(mut p) => {
                        p.path.push(seg);
                        Some(ProofArgVal::Place(p))
                    }
                    ProofArgVal::Expr(e) => {
                        if let Some(mut p) = self.resolve_place(env, e) {
                            p.path.push(seg);
                            Some(ProofArgVal::Place(p))
                        } else {
                            self.project_expr_path(env, e, &[seg])
                                .map(ProofArgVal::Expr)
                        }
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let inner = self.eval_callee_guard_arg(
                    env,
                    def_file,
                    ProofAstArg::Expr(*value),
                    formal_to_caller,
                )?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
                    ProofArgVal::KeyConst(KeyConst::F64(bits)) => Some(ProofArgVal::KeyConst(
                        KeyConst::F64((-f64::from_bits(bits)).to_bits()),
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(in crate::ty) fn eval_mapped_guard_arg(
        &self,
        def_file: FileId,
        guard_arg: ProofAstArg,
        formal_to_local: &HashMap<DefinitionId, DefinitionId>,
    ) -> Option<ProofArgVal> {
        let guard_arg = match guard_arg {
            ProofAstArg::TypeFnRef(id) => return Some(ProofArgVal::TypeFnRef(id)),
            ProofAstArg::Expr(e) => e,
        };
        let ast = self.ast(def_file);
        if let Some(val) = self.staging.static_values.get(&ast.expr(guard_arg).span) {
            return match val {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                _ => None,
            };
        }
        match &ast.expr(guard_arg).value {
            Expr::Closure { .. } => Some(ProofArgVal::Closure(def_file, guard_arg)),
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let is_float = (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&ast.expr(b).span)
                        .is_some_and(|t| t.erased_base() == Ty::F64)
                });
                let lo = match start {
                    Some(e) => Some(Box::new(self.eval_mapped_guard_arg(
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_local,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.eval_mapped_guard_arg(
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_local,
                    )?)),
                    None => None,
                };
                Some(ProofArgVal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                })
            }
            Expr::Literal(lit) => match crate::ty::literal(lit).ok()? {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(bits))),
                Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&local_id) = formal_to_local.get(&id) {
                    return Some(ProofArgVal::Place(Place::local(local_id)));
                }
                match self.static_constant_value(id)? {
                    Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                    Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                    Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                    Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                    Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                    Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                    _ => None,
                }
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_val = self.eval_mapped_guard_arg(
                    def_file,
                    ProofAstArg::Expr(*base),
                    formal_to_local,
                )?;
                let seg = match member {
                    Member::Name(n) => PathStep::Field(n.value.clone()),
                    Member::Index(n) => PathStep::Tuple(n.value.parse().ok()?),
                    Member::Computed(_) => return None,
                };
                match base_val {
                    ProofArgVal::Place(mut p) => {
                        p.path.push(seg);
                        Some(ProofArgVal::Place(p))
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let inner = self.eval_mapped_guard_arg(
                    def_file,
                    ProofAstArg::Expr(*value),
                    formal_to_local,
                )?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
                    ProofArgVal::KeyConst(KeyConst::F64(bits)) => Some(ProofArgVal::KeyConst(
                        KeyConst::F64((-f64::from_bits(bits)).to_bits()),
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(in crate::ty) fn seed_handler_closure_proofs(
        &mut self,
        local: &mut Env,
        pending: &crate::ty::check::PendingHandlerProofs,
        closure_param_ids: &[Option<DefinitionId>],
    ) {
        let Some(stmt) = self.hir.definition(pending.op_id).stmt else {
            return;
        };
        let StmtKind::Function(op_fun) = &self.ast(pending.op_file).stmt(stmt).value.kind else {
            return;
        };
        let op_fun = op_fun.clone();
        let mut formal_to_local = HashMap::new();
        let op_runtime_params: Vec<_> = op_fun
            .signature
            .params
            .iter()
            .filter(|p| !p.is_meta)
            .collect();
        for (idx, op_param) in op_runtime_params.iter().enumerate() {
            if let Some(op_name) = &op_param.name
                && let Some(op_param_id) = self.resolve(op_name.span)
                && let Some(Some(cl_param_id)) = closure_param_ids.get(idx)
            {
                formal_to_local.insert(op_param_id, *cl_param_id);
            }
        }
        // Seed operation parameter static proofs into the handler closure's entry DBM.
        for (idx, op_param) in op_runtime_params.iter().enumerate() {
            let Some(Some(cl_param_id)) = closure_param_ids.get(idx) else {
                continue;
            };
            for (tf_id, extra, _) in self.param_static_proofs(pending.op_file, op_param) {
                let mut scratch = local.flow.refinements.dbm.clone();
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Place(Place::local(*cl_param_id)));
                let mut ok = true;
                for opt in extra {
                    if let Some(e) = opt {
                        if let Some(v) =
                            self.eval_mapped_guard_arg(pending.op_file, e, &formal_to_local)
                        {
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
                    && let Ok(Some(pred)) =
                        self.lower_and_instantiate_proof(local, &mut scratch, tf_id, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    local.flow.refinements.dbm = scratch;
                }
            }
        }
        for (tf_id, args, _) in self.where_proofs_of(&op_fun.signature, false) {
            let mut scratch = local.flow.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut ok = true;
            for opt in args {
                if let Some(e) = opt {
                    if let Some(v) =
                        self.eval_mapped_guard_arg(pending.op_file, e, &formal_to_local)
                    {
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
                && let Ok(Some(pred)) =
                    self.lower_and_instantiate_proof(local, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                local.flow.refinements.dbm = scratch;
            }
        }
        let ret_proofs = self.return_static_proofs(pending.op_file, &op_fun.signature);
        let exit_where_proofs = self.where_proofs_of(&op_fun.signature, true);
        if ret_proofs.is_empty() && exit_where_proofs.is_empty() {
            return;
        }
        let proof_ctx = crate::ty::check::CtlResumeProof {
            op_id: pending.op_id,
            op_file: pending.op_file,
            formal_to_local,
        };
        if pending.is_ctl {
            if let Some(Some(k_id)) = closure_param_ids.get(op_runtime_params.len()) {
                local
                    .fn_ctx_mut()
                    .ctl_resume_proofs
                    .insert(*k_id, proof_ctx);
            }
        } else {
            local.fn_ctx_mut().active_handler_return_proofs = Some(proof_ctx);
            local.flags.checking_fn_tail = true;
        }
    }

    pub(in crate::ty) fn verify_op_return_proof_expr(
        &mut self,
        env: &mut Env,
        proof_ctx: &crate::ty::check::CtlResumeProof,
        value_expr: ExprId,
        report_span: Span,
        message: &str,
    ) {
        let Some(stmt) = self.hir.definition(proof_ctx.op_id).stmt else {
            return;
        };
        let StmtKind::Function(op_fun) = &self.ast(proof_ctx.op_file).stmt(stmt).value.kind else {
            return;
        };
        let op_sig = op_fun.signature.clone();
        let ret_proofs = self.return_static_proofs(proof_ctx.op_file, &op_sig);
        let exit_where_proofs = self.where_proofs_of(&op_sig, true);
        if ret_proofs.is_empty() && exit_where_proofs.is_empty() {
            return;
        }
        let op_call = self.declare_function(proof_ctx.op_id);
        let norm_ret = self.normalize(&op_call.result);
        let is_fallible = norm_ret.is_option(self.hir) || norm_ret.is_result(self.hir);
        let mut exit_env = env.clone();
        let defers = exit_env.frame.active_defers.clone();
        for defer_expr in defers {
            self.invalidate_loop_mutations(&mut exit_env, defer_expr);
        }
        for (tf_id, extra, guard_span) in ret_proofs {
            let mentions_p0 = if self.tf_needs_call_specialization(tf_id) {
                true
            } else {
                self.lower_type_fn(tf_id)
                    .ok()
                    .is_none_or(|l| l.pred.mentions_param0())
            };
            let subject_expr = if is_fallible && mentions_p0 {
                match self.extract_fallible_return_payload(&exit_env, value_expr) {
                    FalliblePayload::Vacuous => continue,
                    FalliblePayload::Payload(inner) => inner,
                    FalliblePayload::PassThrough(whole) => whole,
                }
            } else {
                value_expr
            };
            let mut scratch = exit_env.flow.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(subject_expr));
            let mut ok = true;
            for opt in extra {
                if let Some(e) = opt {
                    if let Some(v) =
                        self.eval_mapped_guard_arg(proof_ctx.op_file, e, &proof_ctx.formal_to_local)
                    {
                        arg_vals.push(v);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            if !ok {
                let mut diag = Diagnostic::error(Code::E0323, report_span, message);
                diag =
                    diag.with_label(guard_span, "required by this effect operation static proof");
                self.diagnostics.push(diag);
                continue;
            }
            self.verify_proof_obligation_with_scratch_code(
                &mut exit_env,
                &mut scratch,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                message,
                Code::E0323,
            );
        }
        for (tf_id, args, guard_span) in exit_where_proofs {
            let mut scratch = exit_env.flow.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut ok = true;
            for opt in args {
                if let Some(e) = opt {
                    if let Some(v) =
                        self.eval_mapped_guard_arg(proof_ctx.op_file, e, &proof_ctx.formal_to_local)
                    {
                        arg_vals.push(v);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            if !ok {
                let mut diag = Diagnostic::error(Code::E0323, report_span, message);
                diag =
                    diag.with_label(guard_span, "required by this effect operation static proof");
                self.diagnostics.push(diag);
                continue;
            }
            self.verify_proof_obligation_with_scratch_code(
                &mut exit_env,
                &mut scratch,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                message,
                Code::E0323,
            );
        }
    }

    pub(in crate::ty) fn verify_non_closure_handler_proofs(
        &mut self,
        env: &Env,
        op_id: DefinitionId,
        handler_expr: ExprId,
        is_ctl: bool,
    ) {
        let op_file = self.hir.definition(op_id).name.span.file;
        if !self.proofs.exported_return_proofs.contains_key(&op_id)
            && !self.proofs.exported_param_proofs.contains_key(&op_id)
            && let Some(stmt) = self.hir.definition(op_id).stmt
            && let StmtKind::Function(op_fun) = &self.ast(op_file).stmt(stmt).value.kind
        {
            let op_fun = op_fun.clone();
            self.collect_export_proofs(op_file, op_id, &op_fun);
        }
        let op_ret_proofs = self
            .proofs
            .exported_return_proofs
            .get(&op_id)
            .cloned()
            .unwrap_or_default();
        let op_param_proofs = self
            .proofs
            .exported_param_proofs
            .get(&op_id)
            .cloned()
            .unwrap_or_default();
        let handler_span = self.ast(env.ctx.file).expr(handler_expr).span;
        if let Expr::Path(path) = &self.ast(env.ctx.file).expr(handler_expr).value
            && let Some(fn_id) = self.resolve(path.span)
            && self.hir.definition(fn_id).kind == lang_hir::DefinitionKind::Function
        {
            let fn_file = self.hir.definition(fn_id).name.span.file;
            if !self.proofs.exported_return_proofs.contains_key(&fn_id)
                && !self.proofs.exported_param_proofs.contains_key(&fn_id)
                && let Some(stmt) = self.hir.definition(fn_id).stmt
                && let StmtKind::Function(fn_decl) = &self.ast(fn_file).stmt(stmt).value.kind
            {
                let fn_decl = fn_decl.clone();
                self.collect_export_proofs(fn_file, fn_id, &fn_decl);
            }
            let fn_param_proofs = self
                .proofs
                .exported_param_proofs
                .get(&fn_id)
                .cloned()
                .unwrap_or_default();
            if !fn_param_proofs.is_empty()
                && !export_proofs_entail(&op_param_proofs, &fn_param_proofs)
            {
                self.error(
                    Code::E0323,
                    handler_span,
                    "effect operation parameters do not satisfy handler static proof",
                );
            }
            if !is_ctl && !op_ret_proofs.is_empty() {
                let fn_ret_proofs = self
                    .proofs
                    .exported_return_proofs
                    .get(&fn_id)
                    .cloned()
                    .unwrap_or_default();
                if !export_proofs_entail(&fn_ret_proofs, &op_ret_proofs) {
                    self.error(
                        Code::E0323,
                        handler_span,
                        "handler function does not satisfy effect operation return static proof",
                    );
                }
            }
            if is_ctl && !op_ret_proofs.is_empty() {
                self.error(
                    Code::E0323,
                    handler_span,
                    "ctl effect operation with return static proof requires an inline handler closure",
                );
            }
            return;
        }
        if !op_ret_proofs.is_empty() {
            self.error(
                Code::E0323,
                handler_span,
                "handler expression does not satisfy effect operation return static proof",
            );
        }
    }

    pub(super) fn resolve_callee_guard_arg_for_return(
        &self,
        env: &mut Env,
        def_file: FileId,
        guard_arg: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<CallerArgRef> {
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Literal(lit) => match crate::ty::literal(lit).ok()? {
                Value::Int(n) => Some(CallerArgRef::Const(n.to_i128()?)),
                Value::Str(s) => Some(CallerArgRef::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => Some(CallerArgRef::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(CallerArgRef::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(CallerArgRef::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&caller_expr) = formal_to_caller.get(&id) {
                    if let Some(p) = self.resolve_place(env, caller_expr) {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Expr::Raw(base) = &self.ast(env.ctx.file).expr(caller_expr).value
                        && let Some(p) = self.resolve_place(env, *base)
                    {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Expr::Call { callee, args } =
                        &self.ast(env.ctx.file).expr(caller_expr).value
                        && let Expr::Path(cpath) = &self.ast(env.ctx.file).expr(*callee).value
                        && let Some(cid) = self.resolve(cpath.span)
                        && self.hir.intrinsic(cid) == Some(Intrinsic::Clone)
                        && let [carg] = args.as_slice()
                        && let Some(p) = self.resolve_place(env, carg.value)
                    {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Some(c) = self.const_int(env, caller_expr) {
                        return Some(CallerArgRef::Const(c));
                    }
                    if self.is_int_expr(env, caller_expr) {
                        let t = env.flow.refinements.dbm.fresh_temp();
                        let mut dbm = std::mem::take(&mut env.flow.refinements.dbm);
                        self.constrain_expr(env, &mut dbm, &t, caller_expr);
                        env.flow.refinements.dbm = dbm;
                        return Some(CallerArgRef::Atom(t));
                    }
                    let mut dbm = std::mem::take(&mut env.flow.refinements.dbm);
                    let key_atom = self.key_expr_to_atom(env, &mut dbm, caller_expr);
                    env.flow.refinements.dbm = dbm;
                    if let Some(a) = key_atom {
                        return Some(CallerArgRef::Atom(a));
                    }
                } else if let Some(val) = self.static_constant_value(id) {
                    return match val {
                        Value::Int(n) => Some(CallerArgRef::Const(n.to_i128()?)),
                        Value::Str(s) => Some(CallerArgRef::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(CallerArgRef::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(CallerArgRef::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(CallerArgRef::KeyConst(KeyConst::Unit)),
                        _ => None,
                    };
                } else if self.hir.definition(id).kind == lang_hir::DefinitionKind::Local {
                    return Some(CallerArgRef::Place(Place::local(id)));
                }
                None
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_ref = self.resolve_callee_guard_arg_for_return(
                    env,
                    def_file,
                    *base,
                    formal_to_caller,
                )?;
                let seg = match member {
                    Member::Name(n) => PathStep::Field(n.value.clone()),
                    Member::Index(n) => PathStep::Tuple(n.value.parse().ok()?),
                    Member::Computed(_) => return None,
                };
                match base_ref {
                    CallerArgRef::Place(mut p) => {
                        p.path.push(seg);
                        Some(CallerArgRef::Place(p))
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let CallerArgRef::Const(c) = self.resolve_callee_guard_arg_for_return(
                    env,
                    def_file,
                    *value,
                    formal_to_caller,
                )?
                else {
                    return None;
                };
                Some(CallerArgRef::Const(c.checked_neg()?))
            }
            _ => None,
        }
    }
}
