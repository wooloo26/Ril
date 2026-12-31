use std::collections::HashMap;

use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{Expr, ExprId, StmtKind};

use crate::{
    check::{Checker, Env},
    solver::Place,
};

use super::{FalliblePayload, ProofArgVal, ProofReport, export_proofs_entail};

impl Checker<'_> {
    pub(crate) fn seed_handler_closure_proofs(
        &mut self,
        local: &mut Env,
        pending: &crate::check::PendingHandlerProofs,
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
        // Direct handlers use ordinary result verification for Ok/Some,
        // including branch-local and forwarded payload facts.
        if (ret_proofs.is_empty() || !pending.is_ctl && ret_proofs.iter().all(|p| p.3))
            && exit_where_proofs.is_empty()
        {
            return;
        }
        let proof_ctx = crate::check::CtlResumeProof {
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

    pub(crate) fn verify_op_return_proof_expr(
        &mut self,
        env: &mut Env,
        proof_ctx: &crate::check::CtlResumeProof,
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
        let mut exit_env = env.clone();
        let defers = exit_env.frame.active_defers.clone();
        for defer_expr in defers {
            self.invalidate_loop_mutations(&mut exit_env, defer_expr);
        }
        for (tf_id, extra, guard_span, is_payload) in ret_proofs {
            let mentions_p0 = if self.tf_needs_call_specialization(tf_id) {
                true
            } else {
                self.lower_type_fn(tf_id)
                    .ok()
                    .is_none_or(|l| l.pred.mentions_param0())
            };
            let subject_expr = if is_payload && mentions_p0 {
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
                let mut diag = Diagnostic::error(Code::E0364, report_span, message);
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
                ProofReport {
                    report_span,
                    guard_span,
                    msg_prefix: message,
                    failure_code: Code::E0364,
                },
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
                let mut diag = Diagnostic::error(Code::E0364, report_span, message);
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
                ProofReport {
                    report_span,
                    guard_span,
                    msg_prefix: message,
                    failure_code: Code::E0364,
                },
            );
        }
    }

    pub(crate) fn verify_non_closure_handler_proofs(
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
                    Code::E0364,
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
                        Code::E0364,
                        handler_span,
                        "handler function does not satisfy effect operation return static proof",
                    );
                }
            }
            if is_ctl && !op_ret_proofs.is_empty() {
                self.error(
                    Code::E0364,
                    handler_span,
                    "ctl effect operation with return static proof requires an inline handler closure",
                );
            }
            return;
        }
        if !op_ret_proofs.is_empty() {
            self.error(
                Code::E0364,
                handler_span,
                "handler expression does not satisfy effect operation return static proof",
            );
        }
    }
}
