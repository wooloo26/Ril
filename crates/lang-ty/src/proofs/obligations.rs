use std::collections::HashMap;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{self, Expr, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;

use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env, Phase},
    forms::partition_type_fn_params,
    solver::{Atom, Dbm, KeyConst},
};

use super::ProofArgVal;

#[derive(Clone, Copy)]
pub(crate) struct ProofReport<'a> {
    pub(crate) report_span: Span,
    pub(crate) guard_span: Span,
    pub(crate) msg_prefix: &'a str,
    pub(crate) failure_code: Code,
}

impl Checker<'_> {
    pub(super) fn verify_proof_obligation(
        &mut self,
        env: &mut Env,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) -> bool {
        env.with_dbm_scope(|env, scratch| {
            self.verify_proof_obligation_with_scratch(
                env,
                scratch,
                tf_id,
                arg_vals,
                ProofReport {
                    report_span,
                    guard_span,
                    msg_prefix,
                    failure_code: Code::E0364,
                },
            )
        })
    }

    pub(super) fn verify_proof_obligation_with_scratch(
        &mut self,
        env: &mut Env,
        scratch: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report: ProofReport<'_>,
    ) -> bool {
        self.verify_proof_obligation_with_scratch_code(env, scratch, tf_id, arg_vals, report)
    }

    pub(crate) fn verify_proof_obligation_with_scratch_code(
        &mut self,
        env: &mut Env,
        scratch: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report: ProofReport<'_>,
    ) -> bool {
        let ProofReport {
            report_span,
            guard_span,
            msg_prefix,
            failure_code,
        } = report;
        // Dead/unreachable branch (`scratch.unsat`) vacuously satisfies any static proof obligation.
        if scratch.unsat {
            return true;
        }
        // Mode A: If all arguments resolve to compile-time constants, evaluate via static evaluator!
        if let Some(const_values) = self.try_const_proof_args(env, scratch, arg_vals) {
            return self.eval_type_fn_const(env, tf_id, const_values, report);
        }
        // Mode B: Symbolic DBM verification.
        let goal = match self.lower_and_instantiate_proof(env, scratch, tf_id, arg_vals) {
            Ok(g) => g,
            Err(err) => {
                let diag = Diagnostic::error(
                    Code::E0365,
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
        let satisfied = goal.as_ref().is_some_and(|g| scratch.entails_mut(g));
        // A closed subject may need a forwarded meta input before it
        // becomes decidable. Keep symbolic runtime obligations at the
        // definition site, where the caller's real proof facts are known.
        if !satisfied && self.needs_meta_proof_inputs(env, arg_vals) {
            let check = crate::staging::StaticObligation::Predicate {
                id: tf_id,
                args: arg_vals.to_vec(),
                guard: guard_span,
            };
            self.stage_type_check(env, report_span, check);
            return true;
        }
        if satisfied && let Some(ref g) = goal {
            self.record_via_len_reliance_for_pred(env, scratch, g);
        }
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
                self.attach_proof_failure_notes(Some(&env.frame), &mut diag, scratch, g);
            }
            self.diagnostics.push(diag);
        }
        satisfied
    }

    fn needs_meta_proof_inputs(&self, env: &Env, args: &[ProofArgVal]) -> bool {
        if env.flags.require_concrete_types || env.frame.staging_owner.is_none() {
            return false;
        }
        let Some(ProofArgVal::Expr(subject)) = args.first() else {
            return false;
        };
        if !self.static_free_values(env.ctx.file, *subject).is_empty() {
            return false;
        }
        args.iter().any(|arg| {
            let ProofArgVal::Scoped(_, _, captures) = arg else {
                return false;
            };
            captures.iter().any(|(_, input)| {
                let ProofArgVal::Expr(e) = input else {
                    return false;
                };
                self.static_free_values(env.ctx.file, *e)
                    .iter()
                    .any(|id| self.staging.meta_parameters.contains(id))
            })
        })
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
                    KeyConst::Str(s) => Value::Str(s.as_str().to_owned()),
                    KeyConst::Bool(b) => Value::Bool(*b),
                    KeyConst::Bytes(b) => Value::Bytes(b.clone()),
                    KeyConst::Unit => Value::Unit,
                    KeyConst::F32(bits) => Value::F32(*bits),
                    KeyConst::F64(bits) => Value::F64(*bits),
                }),
                ProofArgVal::Unbound | ProofArgVal::Len(_) | ProofArgVal::LenAtom(_) => {
                    return None;
                }
                ProofArgVal::Atom(a) => {
                    let c = dbm.exact(a)?;
                    out.push(Value::Int(c.into()));
                }
                ProofArgVal::Place(p) => {
                    let c = dbm.exact(&Atom::Val(p.clone()))?;
                    out.push(Value::Int(c.into()));
                }
                ProofArgVal::TypeFnRef(id) => out.push(Value::TypeFnRef(*id)),
                ProofArgVal::ResolvedType(ty) => out.push(Value::Type(Box::new(ty.clone()))),
                ProofArgVal::AstType(..) | ProofArgVal::Scoped(..) => return None,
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
                    } else if let Some(c) = self.const_int_in_dbm(env.dbm_ctx(), dbm, *e) {
                        out.push(Value::Int(c.into()));
                    } else if let Some(val) = self
                        .staging
                        .static_values
                        .get(&self.ast(env.ctx.file).expr(*e).span)
                    {
                        out.push(val.clone());
                    } else if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(*e).value
                        && let Ok(val) = crate::literal(lit)
                    {
                        out.push(val);
                    } else {
                        return None;
                    }
                }
                ProofArgVal::TupleExprs(exprs) => {
                    let mut elems = Vec::with_capacity(exprs.len());
                    for &e in exprs {
                        if let Some(c) = self.const_int_in_dbm(env.dbm_ctx(), dbm, e) {
                            elems.push(Value::Int(c.into()));
                        } else if let Some(val) = self
                            .staging
                            .static_values
                            .get(&self.ast(env.ctx.file).expr(e).span)
                        {
                            elems.push(val.clone());
                        } else if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(e).value
                            && let Ok(val) = crate::literal(lit)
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

    pub(crate) fn eval_type_fn_const(
        &mut self,
        env: &mut Env,
        tf_id: DefinitionId,
        const_values: Vec<Value>,
        report: ProofReport<'_>,
    ) -> bool {
        let ProofReport {
            report_span,
            guard_span,
            msg_prefix,
            failure_code,
        } = report;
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
                Some(Value::F32(bits)) => {
                    let val = f64::from(f32::from_bits(*bits));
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
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(self.ast(def_file).ty(*ty_id).value, Type::Refined(..))
        {
            let ok = env.with_dbm_scope(|env, scratch| {
                let arg_vals: Vec<ProofArgVal> = const_values
                    .iter()
                    .filter_map(|v| match v {
                        Value::Int(n) => n.to_i128().map(ProofArgVal::Const),
                        Value::F32(bits) => Some(ProofArgVal::KeyConst(KeyConst::F32(*bits))),
                        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::str(s))),
                        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                        _ => None,
                    })
                    .collect();
                if arg_vals.len() == const_values.len()
                    && let Ok(Some(goal)) =
                        self.lower_and_instantiate_proof(env, scratch, tf_id, &arg_vals)
                {
                    scratch.entails_mut(&goal)
                } else {
                    true
                }
            });
            if !ok {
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
            let Some(intrinsic @ Intrinsic::IsTag) = self.hir.intrinsic(tf_id) else {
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
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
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
        local.generics_mut().domains = env.generics.domains.clone();
        local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();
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
                let actual_ty = self.value_static_ty(env, val);
                if !type_param_ids.is_empty() && actual_ty != Ty::Unknown {
                    let param_ty = self
                        .value_generic_param_type(&mut local, param)
                        .unwrap_or(Ty::Unknown);
                    let expected_ty = crate::check::substitute(&param_ty, &subst);
                    let _ = self.fits(&local, &actual_ty, &expected_ty);
                }
                let gv = GenericValue::Data(val.clone());
                local.generics_mut().values.insert(id, gv.clone());
                if actual_ty != Ty::Unknown {
                    local.generics_mut().value_param_tys.insert(id, actual_ty);
                }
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
            Ok(Value::Bool(true)) | Err(crate::eval::Signal::Return(Value::Bool(true))) => true,
            Ok(Value::Bool(false)) | Err(crate::eval::Signal::Return(Value::Bool(false))) => {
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
            Err(crate::eval::Signal::Dependent(_)) => {
                // Fall back to Mode B if static eval hit a dependent type parameter.
                let arg_vals: Vec<ProofArgVal> = const_values
                    .iter()
                    .filter_map(|v| match v {
                        Value::Int(n) => n.to_i128().map(ProofArgVal::Const),
                        Value::F32(bits) => Some(ProofArgVal::KeyConst(KeyConst::F32(*bits))),
                        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::str(s))),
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
                env.with_dbm_scope(|env, scratch| {
                    self.lower_and_instantiate_proof(env, scratch, tf_id, &arg_vals)
                        .ok()
                        .flatten()
                        .is_some_and(|g| scratch.entails_mut(&g))
                })
            }
            other => {
                self.finish_eval_unrecorded(report_span, other, true);
                false
            }
        }
    }
}
