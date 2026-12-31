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
    fn lower_variant_call(&mut self, tag: &str, args: &[TirArg], span: Span) -> Result<Register> {
        let unit_payload = args.is_empty();
        let mut arg_tys: Vec<Option<Ty>> = args.iter().map(|arg| self.expr_ty(arg.value)).collect();
        let mut lowered_args = args
            .iter()
            .map(|arg| self.expr(arg.value))
            .collect::<Result<Vec<_>>>()?;
        self.disarm_consumed_args(args);
        if unit_payload {
            lowered_args.push(self.unit());
            arg_tys.push(Some(Ty::Unit));
        }
        if self.lookup_packed_tuple_payload(span) {
            let tuple_reg = self.build_tuple_in_typed(lowered_args, &arg_tys, false);
            lowered_args = vec![tuple_reg];
            arg_tys = vec![None];
        } else if let Some(arity) = self.lookup_tuple_payload(span)
            && let [tuple] = lowered_args.as_slice()
        {
            let tuple = *tuple;
            let unpacked_tys = arg_tys
                .first()
                .and_then(|t| t.as_ref())
                .map(|t| self.unwrap_nominal_ty(t))
                .and_then(|t| match t.base_ty() {
                    Ty::Tuple(elems) => Some(elems.iter().map(|m| Some(m.ty.clone())).collect()),
                    _ => None,
                });
            arg_tys = unpacked_tys.unwrap_or_else(|| vec![None; arity]);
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
        Ok(self.tag_in_typed(tag, lowered_args, &arg_tys, use_arena))
    }

    pub(super) fn wrap(&mut self, args: &[TirExprId], _span: Span) -> Result<Register> {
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
        let outer_callee_ty = self.tir().expr(callee).ty.as_ref();
        let peeled_callee = self.peel_transparent(callee);
        let callee_node = self.tir().expr(peeled_callee);
        let TirExpr::Path { def, path_span } = &callee_node.kind else {
            if let TirExpr::Closure { params, .. } = &callee_node.kind
                && params.iter().any(|param| param.is_meta)
            {
                let metadata =
                    self.global
                        .typed
                        .static_arguments(span, &self.statics, &self.types)?;
                let value = self.lift(peeled_callee, Some(&metadata))?;
                let lowered_args = self.arguments(params, args, &metadata, span)?;
                self.disarm_consumed_args(args);
                return Ok(self.invoke_closure(value, lowered_args));
            }
            let value = self.expr(callee)?;
            let lowered_args = self.indirect_arguments(outer_callee_ty, args, span)?;
            self.disarm_consumed_args(args);
            return Ok(self.invoke_closure(value, lowered_args));
        };
        let path_span = *path_span;
        if def.is_none()
            && let Some((tag, _)) = self
                .global
                .typed
                .adts
                .resolved_sum_variants
                .get(&path_span)
                .cloned()
        {
            return self.lower_variant_call(&tag, args, span);
        }
        let id = def.ok_or_else(|| self.unsupported(span, "unresolved call"))?;
        // Structured calls use the private Ril worker selected during
        // checking. Its single argument is still evaluated by this call.
        let id = self
            .global
            .typed
            .effects
            .joins
            .get(&span)
            .and_then(|join| join.worker)
            .unwrap_or(id);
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
            let lowered_args = self.indirect_arguments(outer_callee_ty, args, span)?;
            self.disarm_consumed_args(args);
            let closure = self.read(id, span)?;
            return Ok(self.invoke_closure(closure, lowered_args));
        }
        if matches!(def_info.kind, DefinitionKind::Variant(_)) {
            return self.lower_variant_call(name, args, span);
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
        if self.global.target.is_c()
            && self
                .global
                .typed
                .hir
                .is_stdlib_file(def_info.name.span.file)
            && let Some(narrow_u32) = self.try_lower_c_bits_u32(id, &values)
        {
            return Ok(narrow_u32);
        }
        if function.body.is_some() {
            let (types, statics) = self.project_callee_env(id, span, metadata);
            let captures = self.named_tail_captures(id);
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
            let function = self.global.queue_named_checked(
                Work::Named {
                    id,
                    types,
                    captures,
                    statics,
                    alloc_mode,
                    for_addr_taken: false,
                    caller_strict_flat: self.function.mem_policy.is_strict(),
                },
                &self.mono_chain,
                span,
            )?;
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
                let param_zero_capture_arity: Vec<Option<usize>> = self
                    .global
                    .foreign_fns
                    .get(fid.0)
                    .map(|f| {
                        f.params
                            .iter()
                            .map(|p| match &p.schema {
                                crate::FfiSchema::Callable {
                                    params,
                                    zero_capture: true,
                                    ..
                                } => Some(params.len()),
                                _ => None,
                            })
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
                    } else if let Some(arity) = param_zero_capture_arity.get(idx).copied().flatten()
                    {
                        let arity_reg = self.instruction(Instruction::RawU64(
                            u64::try_from(arity).unwrap_or(u64::MAX),
                        ));
                        c_values
                            .push(self.runtime(RuntimeOp::ClosureAddress, vec![val, arity_reg]));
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
                    .map(|(&param, ty)| (param, self.concrete(ty).erase_non_layout_refinements())),
            );
        }
        let mut statics = if is_top_level {
            BTreeMap::new()
        } else {
            self.statics.clone()
        };
        if let Some(arguments) = self
            .overlays
            .iter()
            .rev()
            .find_map(|o| o.value_arguments.get(&call_span))
        {
            statics.extend(arguments.iter().map(|(&id, value)| (id, value.clone())));
        } else {
            statics.extend(
                self.global
                    .typed
                    .value_arguments(call_span)
                    .map(|(id, value)| (id, value.clone())),
            );
        }
        statics.extend(extra_statics);
        (types, statics)
    }

    pub(super) fn concrete(&self, ty: &Ty) -> Ty {
        self.global
            .typed
            .specialize_ty(ty, &self.statics, &self.types)
    }

    pub(super) fn lower_call_arg(&mut self, expr_id: TirExprId) -> Result<Register> {
        let expr_span = self.tir().expr(expr_id).span;
        let reg = self.expr(expr_id)?;
        if let Some(&kind) = self.global.typed.slice_view_coercions.get(&expr_span) {
            let view_buf = self.instruction(Instruction::StackSretBuf(48));
            let op = match kind {
                lang_ty::SliceViewKind::BytesToU8Slice => RuntimeOp::SliceViewFromBytes,
                lang_ty::SliceViewKind::SysBufToSlice => RuntimeOp::SliceViewFromSysBuf,
            };
            return Ok(self.runtime(op, vec![reg, view_buf]));
        }
        Ok(reg)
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
                let value = self.lower_call_arg(arg.value)?;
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
            return args
                .iter()
                .map(|arg| self.lower_call_arg(arg.value))
                .collect();
        }
        let Some(Ty::Callable(sig)) = callee_ty else {
            return args
                .iter()
                .map(|arg| self.lower_call_arg(arg.value))
                .collect();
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
            let value = self.lower_call_arg(arg.value)?;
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
