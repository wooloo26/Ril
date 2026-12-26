use std::collections::BTreeMap;

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::Span;
use lang_ty::{
    Ty, Value,
    tir::{TirArg, TirExpr, TirExprId, TirParam},
};

use super::{Builder, Result, Work};
use crate::{Instruction, Register, RuntimeOp, Target};

impl Builder<'_, '_> {
    pub(super) fn wrap(&mut self, args: &[TirExprId], span: Span) -> Result<Register> {
        let is_ffi_cfn = self.global.typed.types.get(&span).is_some_and(|ty| {
            matches!(
                ty.base_ty(),
                Ty::Adt(adt) if self.global.typed.hir.is_ffi_cfn(adt.definition)
            )
        });
        if is_ffi_cfn && let [arg] = args {
            let arg_node = self.tir().expr(*arg);
            match &arg_node.kind {
                TirExpr::Closure { .. } => {
                    let work = Work::Closure {
                        expr: *arg,
                        captures: Vec::new(),
                        types: self.types.clone(),
                        statics: self.statics.clone(),
                        tail_resume_k: None,
                        alloc_mode: self.alloc_mode,
                    };
                    let function = self.global.queue(work);
                    return Ok(self.instruction(Instruction::FunctionAddress(function)));
                }
                TirExpr::Path {
                    def: Some(source),
                    path_span,
                } if self.global.typed.hir.definition(*source).kind == DefinitionKind::Function
                    && self.global.declaration(*source).is_some() =>
                {
                    let (types, statics) =
                        self.project_callee_env(*source, *path_span, BTreeMap::new());
                    let id = self.global.queue(Work::Named {
                        id: *source,
                        types,
                        captures: Vec::new(),
                        statics,
                        alloc_mode: self.alloc_mode,
                        for_addr_taken: true,
                        caller_strict_flat: self.function.mem_policy.is_strict(),
                    });
                    return Ok(self.instruction(Instruction::FunctionAddress(id)));
                }
                _ => {
                    let reg = self.expr(*arg)?;
                    self.disarm_consumed_expr(*arg);
                    return Ok(reg);
                }
            }
        }
        match args {
            [] => Ok(self.unit()),
            [arg] => {
                let reg = self.expr(*arg)?;
                self.disarm_consumed_expr(*arg);
                Ok(reg)
            }
            many => {
                let mut elems = Vec::with_capacity(many.len());
                for &arg in many {
                    elems.push(self.expr(arg)?);
                }
                for &arg in many {
                    self.disarm_consumed_expr(arg);
                }
                Ok(self.build_tuple(elems))
            }
        }
    }

    pub(super) fn call(
        &mut self,
        callee: TirExprId,
        args: &[TirArg],
        span: Span,
    ) -> Result<Register> {
        let callee_node = self.tir().expr(callee);
        let TirExpr::Path { def, path_span } = &callee_node.kind else {
            if let TirExpr::Closure { params, .. } = &callee_node.kind
                && params.iter().any(|param| param.is_meta)
            {
                let metadata =
                    self.global
                        .typed
                        .static_arguments(span, &self.statics, &self.types)?;
                let value = self.lift(callee, Some(&metadata))?;
                let lowered_args = self.arguments(params, args, &metadata, span)?;
                self.disarm_consumed_args(args);
                return Ok(self.invoke_closure(value, lowered_args));
            }
            let callee_is_cfn = callee_node.ty.as_ref().is_some_and(|t| {
                matches!(
                    self.concrete(t).base_ty(),
                    Ty::Adt(adt) if self.global.typed.hir.is_ffi_cfn(adt.definition)
                )
            });
            let callee_span = callee_node.span;
            let callee_ty = callee_node.ty.as_ref();
            let value = self.expr(callee)?;
            let lowered_args = self.indirect_arguments(callee_ty, args, span)?;
            self.disarm_consumed_args(args);
            if self.is_ctl_callable(callee_span) {
                self.disarm_consumed_expr(callee);
                let arg = lowered_args.first().copied().unwrap_or_else(|| self.unit());
                return Ok(self.runtime(RuntimeOp::ResumeCtl, vec![value, arg]));
            }
            if callee_is_cfn {
                let unit = self.unit();
                return Ok(self.invoke(
                    Target::Indirect {
                        address: value,
                        environment: unit,
                    },
                    lowered_args,
                    false,
                ));
            }
            return Ok(self.invoke_closure(value, lowered_args));
        };
        let id = def.ok_or_else(|| self.unsupported(span, "unresolved call"))?;
        let path_span = *path_span;
        let def_info = self.global.typed.hir.definition(id);
        let name = def_info.name.value.as_str();
        if matches!(def_info.kind, DefinitionKind::Primitive(_)) {
            return self.primitive(id, name, args, span);
        }
        if let Some(label) = self
            .global
            .typed
            .operation_evidence(id, path_span, &self.types)
        {
            let operation = self
                .global
                .declaration(id)
                .ok_or_else(|| self.unsupported(span, "missing effect operation"))?;
            let lowered_args = self.arguments(&operation.params, args, &BTreeMap::new(), span)?;
            self.disarm_consumed_args(args);
            return Ok(self.perform_effect_op(id, &label, lowered_args));
        }
        if def_info.kind == DefinitionKind::Local {
            let callee_span = callee_node.span;
            let callee_ty = callee_node.ty.as_ref();
            let lowered_args = self.indirect_arguments(callee_ty, args, span)?;
            self.disarm_consumed_args(args);
            if self.tail_resume_k == Some(id) {
                return Ok(lowered_args.first().copied().unwrap_or_else(|| self.unit()));
            }
            let closure = self.read(id, span)?;
            if self.is_ctl_callable(callee_span) {
                self.disarm_linear_defer(id);
                let arg = lowered_args.first().copied().unwrap_or_else(|| self.unit());
                return Ok(self.runtime(RuntimeOp::ResumeCtl, vec![closure, arg]));
            }
            return Ok(self.invoke_closure(closure, lowered_args));
        }
        if matches!(def_info.kind, DefinitionKind::Variant(_)) {
            let unit_payload = args.is_empty();
            let mut lowered_args = args
                .iter()
                .map(|arg| self.expr(arg.value))
                .collect::<Result<Vec<_>>>()?;
            self.disarm_consumed_args(args);
            if unit_payload {
                lowered_args.push(self.unit());
            }
            if self.lookup_packed_tuple_payload(span) {
                lowered_args = vec![self.build_tuple(lowered_args)];
            } else if let Some(arity) = self.lookup_tuple_payload(span)
                && let [tuple] = lowered_args.as_slice()
            {
                let tuple = *tuple;
                lowered_args = (0..arity)
                    .map(|index| {
                        let index = self.integer(&index.to_string());
                        self.runtime(RuntimeOp::Load, vec![tuple, index])
                    })
                    .collect();
            }
            let use_arena = self.arena_depth > 0
                && self
                    .global
                    .typed
                    .types
                    .get(&span)
                    .and_then(|t| self.global.typed.is_flat_nogc_layout(&self.concrete(t)))
                    == Some(true);
            return Ok(self.tag_in(name, lowered_args, use_arena));
        }
        let Some(function) = self.global.declaration(id) else {
            return Err(self.unsupported(span, "callable value"));
        };
        let metadata = self
            .global
            .typed
            .static_arguments(span, &self.statics, &self.types)?;
        let mut values = self.arguments(&function.params, args, &metadata, span)?;
        self.disarm_consumed_args(args);
        if function.body.is_some() {
            let (types, statics) = self.project_callee_env(id, span, metadata);
            let captures = self.named_captures(id);
            let environment = (!captures.is_empty()).then(|| self.environment(&captures));
            let alloc_mode = if self.arena_depth > 0 {
                super::AllocMode::Arena
            } else if self.global.fn_is_nogc(id, self.alloc_mode) {
                super::AllocMode::Stack
            } else {
                super::AllocMode::Gc
            };
            let callee_sret = self.global.named_sret_bytes(id, &types, alloc_mode);
            if callee_sret > 0 {
                let sbuf = self.instruction(Instruction::StackSretBuf(callee_sret));
                values.push(sbuf);
            }
            let function = self.global.queue(Work::Named {
                id,
                types,
                captures,
                statics,
                alloc_mode,
                for_addr_taken: false,
                caller_strict_flat: self.function.mem_policy.is_strict(),
            });
            let target = environment.map_or(Target::Function(function), |environment| {
                Target::FunctionWithEnv {
                    function,
                    environment,
                }
            });
            let ret = self.invoke(target, values, false);
            if callee_sret > 0 && self.alloc_mode == super::AllocMode::Gc && self.arena_depth == 0 {
                return Ok(self.runtime(RuntimeOp::PromoteToGc, vec![ret]));
            }
            Ok(ret)
        } else if self.global.typed.hir.is_decl_fn(id) {
            let fid = self.global.register_foreign_fn(id);
            let is_c = self
                .global
                .foreign_fns
                .get(fid.0)
                .is_some_and(|f| f.decl_target == "c");
            if is_c {
                let param_is_f64: Vec<bool> = self
                    .global
                    .foreign_fns
                    .get(fid.0)
                    .map(|f| {
                        f.params
                            .iter()
                            .map(|p| matches!(p.schema, crate::FfiSchema::F64 { .. }))
                            .collect()
                    })
                    .unwrap_or_default();
                let ret_is_f64 = self
                    .global
                    .foreign_fns
                    .get(fid.0)
                    .is_some_and(|f| matches!(f.result, crate::FfiSchema::F64 { .. }));
                let mut c_values = Vec::with_capacity(values.len());
                for (idx, val) in values.into_iter().enumerate() {
                    if param_is_f64.get(idx).copied().unwrap_or(false) {
                        c_values.push(self.instruction(Instruction::UnboxF64(val)));
                    } else {
                        c_values.push(val);
                    }
                }
                let ret_is_small_int = self.global.foreign_fns.get(fid.0).is_some_and(|f| {
                    matches!(
                        f.result,
                        crate::FfiSchema::Int {
                            min: Some(lo),
                            max: Some(hi),
                            ..
                        } if lo >= -(1i128 << 62) && hi < (1i128 << 62)
                    )
                });
                let res = self.invoke(Target::Foreign(fid), c_values, false);
                if ret_is_f64 {
                    if let Some(slot) = self.function.reg_types.get_mut(res.0) {
                        *slot = crate::MirTy::RawF64;
                    }
                    Ok(self.instruction(Instruction::BoxF64(res)))
                } else {
                    if ret_is_small_int && let Some(slot) = self.function.reg_types.get_mut(res.0) {
                        *slot = crate::MirTy::SmallInt;
                    }
                    Ok(res)
                }
            } else {
                Ok(self.invoke(Target::Foreign(fid), values, false))
            }
        } else {
            Err(self.unsupported(
                span,
                &format!(
                    "native code for {} is required",
                    self.global.typed.hir.export_name(id)
                ),
            ))
        }
    }

    pub(super) fn perform_effect_op(
        &mut self,
        id: DefinitionId,
        label: &str,
        args: Vec<Register>,
    ) -> Register {
        let op_id = self.global.effect_op_id(label);
        let key = self.instruction(Instruction::RawU64(op_id));
        if self.global.typed.hir.is_ctl_operation(id) {
            if !self.global.typed.hir.is_abort_only_ctl_operation(id) {
                match args.as_slice() {
                    [] => return self.runtime(RuntimeOp::PerformCtl0, vec![key]),
                    [a0] => return self.runtime(RuntimeOp::PerformCtl1, vec![key, *a0]),
                    [a0, a1] => return self.runtime(RuntimeOp::PerformCtl2, vec![key, *a0, *a1]),
                    _ => {}
                }
            }
            let packed = if args.is_empty() {
                self.unit()
            } else {
                self.build_tuple(args)
            };
            return self.runtime(RuntimeOp::PerformCtl, vec![key, packed]);
        }
        match args.as_slice() {
            [] => return self.runtime(RuntimeOp::CallFnHandler0, vec![key]),
            [a0] => return self.runtime(RuntimeOp::CallFnHandler1, vec![key, *a0]),
            [a0, a1] => return self.runtime(RuntimeOp::CallFnHandler2, vec![key, *a0, *a1]),
            _ => {}
        }
        let handler = self.runtime(RuntimeOp::HandlerEnterFn, vec![key]);
        self.scopes.push(super::ScopeAction::LeaveFnHandler);
        let result = self.invoke_closure(handler, args);
        self.scopes.pop();
        self.runtime(RuntimeOp::HandlerLeaveFn, Vec::new());
        result
    }

    pub(super) fn project_callee_env(
        &self,
        id: DefinitionId,
        call_span: Span,
        extra_statics: BTreeMap<DefinitionId, Value>,
    ) -> (BTreeMap<DefinitionId, Ty>, BTreeMap<DefinitionId, Value>) {
        let is_top_level = self.global.is_top_level(id);
        let mut types = if is_top_level {
            BTreeMap::new()
        } else {
            self.types.clone()
        };
        if let Some(arguments) = self.lookup_type_arguments(call_span) {
            types.extend(
                arguments
                    .iter()
                    .map(|(&param, ty)| (param, self.concrete(ty))),
            );
        }
        let mut statics = if is_top_level {
            BTreeMap::new()
        } else {
            self.statics.clone()
        };
        statics.extend(extra_statics);
        (types, statics)
    }

    pub(super) fn concrete(&self, ty: &Ty) -> Ty {
        self.global
            .typed
            .specialize_ty(ty, &self.statics, &self.types)
    }

    fn is_ctl_callable(&self, callee_span: Span) -> bool {
        self.global
            .typed
            .types
            .get(&callee_span)
            .map(|ty| self.concrete(ty))
            .is_some_and(|ty| matches!(ty, Ty::Callable(sig) if sig.is_ctl))
    }

    pub(super) fn arguments(
        &mut self,
        parameters: &[TirParam],
        args: &[TirArg],
        metadata: &BTreeMap<DefinitionId, Value>,
        span: Span,
    ) -> Result<Vec<Register>> {
        let mut values = vec![None; parameters.len()];
        let mut provided = vec![false; values.len()];
        for arg in args {
            let index = if let Some(name) = &arg.name {
                parameters
                    .iter()
                    .position(|p| p.name.as_deref() == Some(name.as_str()))
            } else {
                provided.iter().position(|present| !present)
            }
            .ok_or_else(|| self.unsupported(span, "argument binding"))?;
            if let Some(provided) = provided.get_mut(index) {
                *provided = true;
            }
            if parameters.get(index).is_some_and(|param| !param.is_meta) {
                let value = self.expr(arg.value)?;
                if let Some(slot) = values.get_mut(index) {
                    *slot = Some(value);
                }
            }
        }
        let locals = self.locals.clone();
        let statics = self.statics.clone();
        self.statics.extend(metadata.clone());
        let mut ordered = Vec::new();
        let result = (|| {
            for (param, value) in parameters.iter().zip(values) {
                if param.is_meta {
                    continue;
                }
                let value = if let Some(value) = value {
                    value
                } else if let Some(default) = param.default {
                    self.expr(default)?
                } else {
                    return Err(self.unsupported(span, "missing argument"));
                };
                if let Some(id) = param.def {
                    self.locals.insert(id, value);
                }
                ordered.push(value);
            }
            Ok(ordered)
        })();
        self.locals = locals;
        self.statics = statics;
        result
    }

    fn indirect_arguments(
        &mut self,
        callee_ty: Option<&Ty>,
        args: &[TirArg],
        span: Span,
    ) -> Result<Vec<Register>> {
        if !args.iter().any(|arg| arg.name.is_some()) {
            return args.iter().map(|arg| self.expr(arg.value)).collect();
        }
        let Some(Ty::Callable(sig)) = callee_ty else {
            return args.iter().map(|arg| self.expr(arg.value)).collect();
        };
        let mut provided = vec![false; sig.parameters.len()];
        let mut values = vec![None; sig.parameters.len()];
        for arg in args {
            let index = if let Some(name) = &arg.name {
                sig.parameters
                    .iter()
                    .position(|p| p.label.as_deref() == Some(name.as_str()))
            } else {
                provided.iter().position(|present| !present)
            }
            .ok_or_else(|| self.unsupported(span, "indirect argument binding"))?;
            if let Some(present) = provided.get_mut(index) {
                *present = true;
            }
            let value = self.expr(arg.value)?;
            if let Some(slot) = values.get_mut(index) {
                *slot = Some(value);
            }
        }
        values
            .into_iter()
            .map(|slot| slot.ok_or_else(|| self.unsupported(span, "missing indirect argument")))
            .collect()
    }
}
