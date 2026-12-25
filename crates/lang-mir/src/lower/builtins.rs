use std::collections::BTreeMap;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::Span;
use lang_ty::{
    Ty, Value,
    tir::{TirArg, TirExpr, TirExprId},
};

use super::{Builder, Result};
use crate::{BitUnaryOp, FloatUnaryOp, Instruction, Register, RuntimeOp, Terminator, WrapBinOp};

impl Builder<'_, '_> {
    pub(super) fn primitive(
        &mut self,
        id: DefinitionId,
        name: &str,
        args: &[TirArg],
        span: Span,
    ) -> Result<Register> {
        let intrinsic = self.global.typed.hir.intrinsic(id);
        if intrinsic == Some(Intrinsic::RecoverPanic)
            && let [action] = args
        {
            return self.absorb(action.value, span);
        }
        if let Some(
            intr
            @ (Intrinsic::SysArenaFixed | Intrinsic::SysArenaFrame | Intrinsic::SysArenaScoped),
        ) = intrinsic
            && let [arg0, action_arg] = args
        {
            return self.lower_arena_boundary(intr, arg0.value, action_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::SysArenaInRegion)
            && let [token_arg, action_arg] = args
        {
            return self.lower_arena_in_region(token_arg.value, action_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::ArrayWithCapacity)
            && let [cap_arg] = args
        {
            return self.lower_array_with_capacity(cap_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::MetaDispatch)
            && let [value_arg, handler_arg] = args
        {
            return self.lower_meta_dispatch(value_arg.value, handler_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::StringRepr)
            && let [argument] = args
        {
            let argument_span = self.tir().expr(argument.value).span;
            let value = self.expr(argument.value)?;
            if let Some(plan) = self
                .global
                .typed
                .inspection_plan(span, argument_span, &self.types)
            {
                let plan = self.constant(&plan, span)?;
                return Ok(self.runtime(RuntimeOp::InspectTyped, vec![value, plan]));
            }
            return Ok(self.runtime(RuntimeOp::Inspect, vec![value]));
        }
        if intrinsic == Some(Intrinsic::SysBufWrap)
            && let [handle_arg, _count_arg] = args
        {
            return self.expr(handle_arg.value);
        }
        if intrinsic == Some(Intrinsic::Len)
            && let [argument] = args
        {
            let is_sys_buf = self
                .tir()
                .expr(argument.value)
                .ty
                .as_ref()
                .is_some_and(|ty| {
                    matches!(
                        self.concrete(ty).erased_base(),
                        Ty::Adt(adt) if self.global.typed.hir.is_sys_buffer(adt.definition)
                    )
                });
            if is_sys_buf {
                let value = self.expr(argument.value)?;
                return Ok(self.runtime(RuntimeOp::SysBufLen, vec![value]));
            }
            let value = self.collection(argument.value)?;
            return Ok(self.runtime(RuntimeOp::Len, vec![value]));
        }
        let values = if let Some(decl) = self.global.declaration(id) {
            self.arguments(&decl.params, args, &BTreeMap::new(), span)?
        } else {
            args.iter()
                .map(|arg| self.expr(arg.value))
                .collect::<Result<Vec<_>>>()?
        };
        self.disarm_consumed_args(args);
        match (intrinsic, values.as_slice()) {
            (Some(Intrinsic::NumericToF32), [x]) => {
                let res = self.instruction(Instruction::IntToF32(*x));
                return Ok(self.instruction(Instruction::BoxF32(res)));
            }
            (Some(Intrinsic::NumericF32ToF64), [x]) => {
                let raw = self.instruction(Instruction::UnboxF32(*x));
                let widened = self.instruction(Instruction::F32ToF64(raw));
                return Ok(self.instruction(Instruction::BoxF64(widened)));
            }
            (Some(Intrinsic::NumericF64ToF32), [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let narrowed = self.instruction(Instruction::F64ToF32(raw));
                return Ok(self.instruction(Instruction::BoxF32(narrowed)));
            }
            (Some(Intrinsic::NumericF32ToBits), [x]) => {
                let raw = self.instruction(Instruction::UnboxF32(*x));
                let bits = self.instruction(Instruction::BitcastF32ToU32(raw));
                return Ok(self.instruction(Instruction::U64ToSmallInt(bits)));
            }
            (Some(Intrinsic::NumericF32FromBits), [x]) => {
                let bits = self.instruction(Instruction::UnboxU64(*x));
                let raw = self.instruction(Instruction::BitcastU32ToF32(bits));
                return Ok(self.instruction(Instruction::BoxF32(raw)));
            }
            (Some(Intrinsic::NumericF64ToBits), [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let bits = self.instruction(Instruction::BitcastF64ToU64(raw));
                return Ok(self.instruction(Instruction::BoxU64(bits)));
            }
            (Some(Intrinsic::NumericF64FromBits), [x]) => {
                let bits = self.instruction(Instruction::UnboxU64(*x));
                let raw = self.instruction(Instruction::BitcastU64ToF64(bits));
                return Ok(self.instruction(Instruction::BoxF64(raw)));
            }
            (
                Some(
                    intr @ (Intrinsic::MathSqrtF32
                    | Intrinsic::MathFloorF32
                    | Intrinsic::MathCeilF32
                    | Intrinsic::MathTruncF32),
                ),
                [x],
            ) => {
                let raw = self.instruction(Instruction::UnboxF32(*x));
                let op = match intr {
                    Intrinsic::MathSqrtF32 => FloatUnaryOp::Sqrt,
                    Intrinsic::MathFloorF32 => FloatUnaryOp::Floor,
                    Intrinsic::MathCeilF32 => FloatUnaryOp::Ceil,
                    _ => FloatUnaryOp::Trunc,
                };
                let res = self.instruction(Instruction::F32UnaryOp { op, value: raw });
                return Ok(self.instruction(Instruction::BoxF32(res)));
            }
            (
                Some(
                    intr @ (Intrinsic::MathRoundF32
                    | Intrinsic::MathExpF32
                    | Intrinsic::MathLnF32
                    | Intrinsic::MathSinF32
                    | Intrinsic::MathCosF32
                    | Intrinsic::MathTanF32),
                ),
                [x],
            ) => {
                let raw_op = match intr {
                    Intrinsic::MathRoundF32 => RuntimeOp::MathRoundF32Raw,
                    Intrinsic::MathExpF32 => RuntimeOp::MathExpF32Raw,
                    Intrinsic::MathLnF32 => RuntimeOp::MathLnF32Raw,
                    Intrinsic::MathSinF32 => RuntimeOp::MathSinF32Raw,
                    Intrinsic::MathCosF32 => RuntimeOp::MathCosF32Raw,
                    _ => RuntimeOp::MathTanF32Raw,
                };
                let raw = self.instruction(Instruction::UnboxF32(*x));
                let res = self.runtime(raw_op, vec![raw]);
                return Ok(self.instruction(Instruction::BoxF32(res)));
            }
            (Some(intr @ (Intrinsic::MathPowF32 | Intrinsic::MathAtan2F32)), [a, b]) => {
                let raw_op = if intr == Intrinsic::MathPowF32 {
                    RuntimeOp::MathPowF32Raw
                } else {
                    RuntimeOp::MathAtan2F32Raw
                };
                let ra = self.instruction(Instruction::UnboxF32(*a));
                let rb = self.instruction(Instruction::UnboxF32(*b));
                let res = self.runtime(raw_op, vec![ra, rb]);
                return Ok(self.instruction(Instruction::BoxF32(res)));
            }
            (
                Some(
                    intr @ (Intrinsic::SysClzU64
                    | Intrinsic::SysCtzU64
                    | Intrinsic::SysPopcountU64
                    | Intrinsic::SysBswapU64
                    | Intrinsic::SysReverseBitsU64),
                ),
                [x],
            ) => {
                let raw = self.instruction(Instruction::UnboxU64(*x));
                let op = match intr {
                    Intrinsic::SysClzU64 => BitUnaryOp::Clz,
                    Intrinsic::SysCtzU64 => BitUnaryOp::Ctz,
                    Intrinsic::SysPopcountU64 => BitUnaryOp::Popcount,
                    Intrinsic::SysBswapU64 => BitUnaryOp::Bswap,
                    _ => BitUnaryOp::RevBits,
                };
                let res = self.instruction(Instruction::U64BitUnary { op, value: raw });
                return Ok(match op {
                    BitUnaryOp::Clz | BitUnaryOp::Ctz | BitUnaryOp::Popcount => res,
                    BitUnaryOp::Bswap | BitUnaryOp::RevBits => {
                        self.instruction(Instruction::BoxU64(res))
                    }
                });
            }
            (
                Some(
                    intr @ (Intrinsic::SysWrappingAddU64
                    | Intrinsic::SysWrappingSubU64
                    | Intrinsic::SysWrappingMulU64
                    | Intrinsic::SysSaturatingAddU64
                    | Intrinsic::SysSaturatingSubU64
                    | Intrinsic::SysRotlU64
                    | Intrinsic::SysRotrU64),
                ),
                [a, b],
            ) => {
                let ra = self.instruction(Instruction::UnboxU64(*a));
                let rb = self.instruction(Instruction::UnboxU64(*b));
                let op = match intr {
                    Intrinsic::SysWrappingAddU64 => WrapBinOp::Add,
                    Intrinsic::SysWrappingSubU64 => WrapBinOp::Sub,
                    Intrinsic::SysWrappingMulU64 => WrapBinOp::Mul,
                    Intrinsic::SysSaturatingAddU64 => WrapBinOp::SatAdd,
                    Intrinsic::SysSaturatingSubU64 => WrapBinOp::SatSub,
                    Intrinsic::SysRotlU64 => WrapBinOp::Rotl,
                    _ => WrapBinOp::Rotr,
                };
                let res = self.instruction(Instruction::U64WrapOp {
                    op,
                    left: ra,
                    right: rb,
                });
                return Ok(self.instruction(Instruction::BoxU64(res)));
            }
            _ => {}
        }
        let Some(symbol) = self.global.typed.hir.runtime_symbol(id) else {
            return Err(self.unsupported(span, &format!("primitive {name}")));
        };
        let Some(op) = RuntimeOp::from_symbol(symbol) else {
            return Err(self.unsupported(span, &format!("unknown runtime symbol {symbol}")));
        };
        match (op, values.as_slice()) {
            (RuntimeOp::MathSqrt, [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Sqrt,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (RuntimeOp::MathFloor, [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Floor,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (RuntimeOp::MathCeil, [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Ceil,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (RuntimeOp::MathTrunc, [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.instruction(Instruction::FloatUnaryOp {
                    op: FloatUnaryOp::Trunc,
                    value: raw,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (
                RuntimeOp::MathRound
                | RuntimeOp::MathExp
                | RuntimeOp::MathLn
                | RuntimeOp::MathSin
                | RuntimeOp::MathCos
                | RuntimeOp::MathTan,
                [x],
            ) => {
                let raw_op = match op {
                    RuntimeOp::MathRound => RuntimeOp::MathRoundRaw,
                    RuntimeOp::MathExp => RuntimeOp::MathExpRaw,
                    RuntimeOp::MathLn => RuntimeOp::MathLnRaw,
                    RuntimeOp::MathSin => RuntimeOp::MathSinRaw,
                    RuntimeOp::MathCos => RuntimeOp::MathCosRaw,
                    _ => RuntimeOp::MathTanRaw,
                };
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let res = self.runtime(raw_op, vec![raw]);
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (RuntimeOp::MathPow | RuntimeOp::MathAtan2, [a, b]) => {
                let raw_op = if op == RuntimeOp::MathPow {
                    RuntimeOp::MathPowRaw
                } else {
                    RuntimeOp::MathAtan2Raw
                };
                let ra = self.instruction(Instruction::UnboxF64(*a));
                let rb = self.instruction(Instruction::UnboxF64(*b));
                let res = self.runtime(raw_op, vec![ra, rb]);
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (RuntimeOp::ToF64, [x]) => {
                let res = self.instruction(Instruction::IntToF64(*x));
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            (RuntimeOp::Append, [arr, item])
                if args
                    .first()
                    .is_some_and(|a| self.is_f64_array_expr(a.value)) =>
            {
                let raw = self.instruction(Instruction::UnboxF64(*item));
                return Ok(self.runtime(RuntimeOp::F64ArrayPush, vec![*arr, raw]));
            }
            (RuntimeOp::Append, [arr, item])
                if let Some(elem) = args
                    .first()
                    .and_then(|a| self.raw64_array_elem_expr(a.value)) =>
            {
                let raw = match elem {
                    crate::StackArrayElem::I64 => self.instruction(Instruction::UnboxI64(*item)),
                    _ => self.instruction(Instruction::UnboxU64(*item)),
                };
                return Ok(self.runtime(RuntimeOp::Raw64ArrayPush, vec![*arr, raw]));
            }
            (RuntimeOp::SysBufAlloc, [count, init, elem_size, elem_kind]) => {
                let init_ty = args
                    .get(1)
                    .and_then(|a| self.tir().expr(a.value).ty.as_ref())
                    .map(|t| self.concrete(t));
                if init_ty.as_ref().is_some_and(|t| t.erased_base() == Ty::F64) {
                    let raw = self.instruction(Instruction::UnboxF64(*init));
                    return Ok(self.runtime(RuntimeOp::SysBufAllocF64, vec![*count, raw]));
                }
                if let Some(kind) = init_ty.as_ref().and_then(|t| self.raw64_int_kind(t)) {
                    let raw = match kind {
                        crate::StackArrayElem::I64 => {
                            self.instruction(Instruction::UnboxI64(*init))
                        }
                        _ => self.instruction(Instruction::UnboxU64(*init)),
                    };
                    return Ok(self.runtime(
                        RuntimeOp::SysBufAlloc,
                        vec![*count, raw, *elem_size, *elem_kind],
                    ));
                }
            }
            (RuntimeOp::SysBufFill, [handle, val]) => {
                let val_ty = args
                    .get(1)
                    .and_then(|a| self.tir().expr(a.value).ty.as_ref())
                    .map(|t| self.concrete(t));
                if val_ty.as_ref().is_some_and(|t| t.erased_base() == Ty::F64) {
                    let raw = self.instruction(Instruction::UnboxF64(*val));
                    return Ok(self.runtime(RuntimeOp::SysBufFillF64, vec![*handle, raw]));
                }
                if let Some(kind) = val_ty.as_ref().and_then(|t| self.raw64_int_kind(t)) {
                    let raw = match kind {
                        crate::StackArrayElem::I64 => self.instruction(Instruction::UnboxI64(*val)),
                        _ => self.instruction(Instruction::UnboxU64(*val)),
                    };
                    return Ok(self.runtime(RuntimeOp::SysBufFill, vec![*handle, raw]));
                }
            }
            (RuntimeOp::SysBufResize, [handle, new_len, fill]) => {
                let fill_ty = args
                    .get(2)
                    .and_then(|a| self.tir().expr(a.value).ty.as_ref())
                    .map(|t| self.concrete(t));
                if fill_ty.as_ref().is_some_and(|t| t.erased_base() == Ty::F64) {
                    let raw = self.instruction(Instruction::UnboxF64(*fill));
                    return Ok(
                        self.runtime(RuntimeOp::SysBufResizeF64, vec![*handle, *new_len, raw])
                    );
                }
                if let Some(kind) = fill_ty.as_ref().and_then(|t| self.raw64_int_kind(t)) {
                    let raw = match kind {
                        crate::StackArrayElem::I64 => {
                            self.instruction(Instruction::UnboxI64(*fill))
                        }
                        _ => self.instruction(Instruction::UnboxU64(*fill)),
                    };
                    return Ok(self.runtime(RuntimeOp::SysBufResize, vec![*handle, *new_len, raw]));
                }
            }
            _ => {}
        }
        Ok(self.runtime(op, values))
    }

    fn lower_array_with_capacity(&mut self, cap_expr: TirExprId, span: Span) -> Result<Register> {
        let cap = self.expr(cap_expr)?;
        let ret_ty = self.global.typed.types.get(&span).cloned();
        if self.is_f64_array_ty(ret_ty.as_ref()) {
            let op = if self.arena_depth > 0 {
                RuntimeOp::ArenaF64ArrayWithCapacity
            } else {
                RuntimeOp::F64ArrayWithCapacity
            };
            return Ok(self.runtime(op, vec![cap]));
        }
        if let Some(elem) = self.raw64_array_elem_ty(ret_ty.as_ref()) {
            let kind_tag = match elem {
                crate::StackArrayElem::I64 => u64::from(lang_abi::heap::PACKED_I64),
                _ => u64::from(lang_abi::heap::PACKED_U64),
            };
            let kind_reg = self.instruction(Instruction::RawU64(kind_tag));
            let op = if self.arena_depth > 0 {
                RuntimeOp::ArenaRaw64ArrayWithCapacity
            } else {
                RuntimeOp::Raw64ArrayWithCapacity
            };
            return Ok(self.runtime(op, vec![kind_reg, cap]));
        }
        if let Some(elem) = self.packed_small_int_elem_ty(ret_ty.as_ref())
            && let Some(kind_tag) = elem.packed_kind()
        {
            let kind_reg = self.instruction(Instruction::RawU64(u64::from(kind_tag)));
            let op = if self.arena_depth > 0 {
                RuntimeOp::ArenaRaw64ArrayWithCapacity
            } else {
                RuntimeOp::Raw64ArrayWithCapacity
            };
            return Ok(self.runtime(op, vec![kind_reg, cap]));
        }
        let elem_flat = ret_ty
            .as_ref()
            .and_then(|ty| match self.concrete(ty).base_ty() {
                Ty::Array(m) => self.global.typed.is_flat_nogc_layout(&m.ty),
                _ => None,
            })
            == Some(true);
        let op = if self.arena_depth > 0 && elem_flat {
            RuntimeOp::ArenaArrayWithCapacity
        } else {
            RuntimeOp::ArrayWithCapacity
        };
        Ok(self.runtime(op, vec![cap]))
    }

    fn lower_arena_boundary(
        &mut self,
        kind: Intrinsic,
        arg0_expr: TirExprId,
        action_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let arg0_reg = self.expr(arg0_expr)?;
        let outer_scope_depth = self.scopes.len();
        let saved_locals = self.locals.clone();
        let is_inline_closure = matches!(
            &self.tir().expr(action_expr).kind,
            TirExpr::Closure { params, .. } if params.is_empty()
        );
        let names: Vec<_> = if is_inline_closure {
            saved_locals.keys().copied().collect()
        } else {
            Vec::new()
        };
        let caught = self.block(0);
        let join = self.block(names.len() + 1);
        self.traps.push((outer_scope_depth, caught));

        let token = match kind {
            Intrinsic::SysArenaFixed => {
                // 160 bytes stack-resident `SysArenaHeader` + `ArenaChunk` + `ArenaScopeFrame` (0 malloc).
                let state_buf = self.instruction(Instruction::StackSretBuf(160));
                self.runtime(RuntimeOp::ArenaFixedEnter, vec![state_buf, arg0_reg])
            }
            Intrinsic::SysArenaFrame => self.runtime(RuntimeOp::ArenaScopeEnter, vec![arg0_reg]),
            Intrinsic::SysArenaScoped => self.runtime(RuntimeOp::ArenaScopedEnter, vec![arg0_reg]),
            _ => unreachable!(),
        };
        self.scopes.push(super::ScopeAction::ExitArena(token));
        self.arena_depth += 1;

        let result = if let TirExpr::Closure { params, body } = &self.tir().expr(action_expr).kind
            && params.is_empty()
        {
            let body = *body;
            let body_scope_depth = self.scopes.len();
            let end = self.block(names.len() + 1);
            let old_inline_return =
                self.inline_return
                    .replace((end, body_scope_depth, names.clone()));
            let body_res = self.expr(body);
            self.inline_return = old_inline_return;
            let body_val = body_res?;
            if self.current.is_some() {
                self.unwind_scopes_to(body_scope_depth);
                self.join_with(end, &names, body_val);
            }
            self.current = Some(end);
            for (id, param) in names
                .iter()
                .copied()
                .zip(self.params(end).into_iter().skip(1))
            {
                self.locals.insert(id, param);
            }
            self.params(end)
                .first()
                .copied()
                .ok_or_else(|| self.unsupported(span, "arena boundary result"))?
        } else {
            let closure = self.expr(action_expr)?;
            self.invoke_closure(closure, Vec::new())
        };

        self.arena_depth -= 1;
        let _ = self.scopes.pop();
        let _ = self.traps.pop();

        // Normal exit: copy flat composite out of the exiting arena onto the caller's stack frame
        // when returning from an outermost arena in `AllocMode::Stack` (`@no(gc)`/`@no(alloc)`).
        let ok_sret_bytes = if self.use_stack_flat() {
            self.global
                .typed
                .types
                .get(&span)
                .and_then(|ty| {
                    let concrete = self.concrete(ty);
                    concrete
                        .as_result(&self.global.typed.hir)
                        .and_then(|(ok_ty, _)| self.global.typed.flat_sret_bytes(ok_ty))
                })
                .unwrap_or(0)
        } else {
            0
        };
        let to_exit = if ok_sret_bytes > 0 {
            let sret_buf = self.instruction(Instruction::StackSretBuf(ok_sret_bytes as u32));
            self.runtime(RuntimeOp::SretCopy, vec![sret_buf, result])
        } else {
            result
        };
        let evacuated = self.runtime(RuntimeOp::ArenaScopeExit, vec![token, to_exit]);
        let ok = self.tag_in("Ok", vec![evacuated], self.arena_depth > 0);
        if is_inline_closure {
            self.join_with(join, &names, ok);
        } else {
            self.terminate(Terminator::Jump(join, vec![ok]));
        }

        // Unwind catch block: distinguish `UNWIND_OOM` from real panics/aborts.
        self.current = Some(caught);
        self.locals = saved_locals;
        let is_oom = self.runtime(RuntimeOp::ArenaTakeOom, Vec::new());
        let oom_block = self.block(0);
        let rethrow_block = self.block(0);
        self.terminate(Terminator::Branch {
            condition: is_oom,
            yes: oom_block,
            no: rethrow_block,
        });

        self.current = Some(oom_block);
        let oom_tag = self.tag("OutOfMemory", Vec::new());
        let err_res = self.tag_in("Err", vec![oom_tag], self.arena_depth > 0);
        if is_inline_closure {
            self.join_with(join, &names, err_res);
        } else {
            self.terminate(Terminator::Jump(join, vec![err_res]));
        }

        self.current = Some(rethrow_block);
        let outer_unwind = self.unwind_pad();
        self.terminate(Terminator::Jump(outer_unwind, Vec::new()));

        self.current = Some(join);
        if is_inline_closure {
            for (id, param) in names
                .iter()
                .copied()
                .zip(self.params(join).into_iter().skip(1))
            {
                self.locals.insert(id, param);
            }
        }
        self.params(join)
            .first()
            .copied()
            .ok_or_else(|| self.unsupported(span, "arena boundary result"))
    }

    fn lower_arena_in_region(
        &mut self,
        token_expr: TirExprId,
        action_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let token_reg = self.expr(token_expr)?;
        let saved_prev = self.runtime(RuntimeOp::ArenaInRegionEnter, vec![token_reg]);
        self.scopes
            .push(super::ScopeAction::RestoreArena(saved_prev));
        let result = if let TirExpr::Closure { params, body } = &self.tir().expr(action_expr).kind
            && params.is_empty()
        {
            let body = *body;
            let saved_locals = self.locals.clone();
            let names: Vec<_> = saved_locals.keys().copied().collect();
            let scope_depth = self.scopes.len();
            let end = self.block(names.len() + 1);
            let old_inline_return = self
                .inline_return
                .replace((end, scope_depth, names.clone()));
            let body_res = self.expr(body);
            self.inline_return = old_inline_return;
            let body_val = body_res?;
            if self.current.is_some() {
                self.unwind_scopes_to(scope_depth);
                self.join_with(end, &names, body_val);
            }
            self.current = Some(end);
            for (id, param) in names
                .iter()
                .copied()
                .zip(self.params(end).into_iter().skip(1))
            {
                self.locals.insert(id, param);
            }
            self.params(end)
                .first()
                .copied()
                .ok_or_else(|| self.unsupported(span, "arena in_region result"))?
        } else {
            let closure = self.expr(action_expr)?;
            self.invoke_closure(closure, Vec::new())
        };
        let _ = self.scopes.pop();
        self.runtime(RuntimeOp::ArenaInRegionExit, vec![saved_prev]);
        Ok(result)
    }

    fn absorb(&mut self, action: TirExprId, span: Span) -> Result<Register> {
        let action = self.expr(action)?;
        let caught = self.block(0);
        let join = self.block(1);
        self.traps.push((self.scopes.len(), caught));
        let result = self.invoke_closure(action, Vec::new());
        self.traps.pop();
        let ok = self.tag("Ok", vec![result]);
        self.terminate(Terminator::Jump(join, vec![ok]));
        self.current = Some(caught);
        let message = self.runtime(RuntimeOp::PanicTake, Vec::new());
        let info = self.tag("Panicked", vec![message]);
        let error = self.tag("Err", vec![info]);
        self.terminate(Terminator::Jump(join, vec![error]));
        self.current = Some(join);
        self.params(join)
            .first()
            .copied()
            .ok_or_else(|| self.unsupported(span, "panic boundary result"))
    }

    fn lower_meta_dispatch(
        &mut self,
        subject_expr: TirExprId,
        handler_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let (params, body) = match &self.tir().expr(handler_expr).kind {
            TirExpr::Closure { params, body } => (params.clone(), *body),
            _ => return Err(self.unsupported(span, "Meta::dispatch requires an inline closure")),
        };
        let [case_param, payload_param] = params.as_slice() else {
            return Err(self.unsupported(span, "Meta::dispatch handler arity"));
        };
        let subject = self.expr(subject_expr)?;
        let cases = self
            .global
            .typed
            .eval_sum_dispatch_cases(span, &self.statics, &self.types)?;
        if cases.is_empty() {
            let msg = self.string("empty sum dispatch");
            let _ = self.runtime(RuntimeOp::Panic, vec![msg]);
            self.terminate(Terminator::Unreachable);
            return Ok(self.unit());
        }
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let end = self.block(names.len() + 1);
        let old_inline_return = self
            .inline_return
            .replace((end, scopes.len(), names.clone()));
        let mut active = false;
        let total = cases.len();
        for (idx, (tag, arity)) in cases.into_iter().enumerate() {
            let is_last = idx + 1 == total;
            let next_case = if is_last {
                None
            } else {
                let hit = self.block(0);
                let miss = self.block(names.len());
                let cond = self.is_tag(subject, &tag, arity == 0);
                let miss_args: Vec<_> = names
                    .iter()
                    .filter_map(|id| self.locals.get(id).copied())
                    .collect();
                let miss_jump = self.block(0);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes: hit,
                    no: miss_jump,
                });
                self.current = Some(miss_jump);
                self.terminate(Terminator::Jump(miss, miss_args));
                self.current = Some(hit);
                Some(miss)
            };

            let overlay = self.global.typed.specialize_sum_dispatch_case(
                span,
                &tag,
                arity,
                &self.statics,
                &self.types,
            )?;
            let old_statics = self.statics.clone();
            self.statics.extend(overlay.bound_statics.clone());
            self.overlays.push(overlay);

            let case_val = Value::Record(BTreeMap::from([
                ("arity".into(), Value::Int(arity.into())),
                ("tag".into(), Value::Str(tag)),
            ]));
            let case_reg = self.constant(&case_val, span)?;
            let payload_reg = if arity == 0 {
                self.unit()
            } else if arity == 1 {
                let key = self.integer("0");
                self.runtime(RuntimeOp::Load, vec![subject, key])
            } else {
                let mut elems = Vec::with_capacity(arity);
                for index in 0..arity {
                    let key = self.integer(&index.to_string());
                    elems.push(self.runtime(RuntimeOp::Load, vec![subject, key]));
                }
                self.build_tuple(elems)
            };

            let arm_res = (|| -> Result<()> {
                if let Some(pat) = case_param.pattern {
                    self.bind(pat, case_reg)?;
                } else if let Some(def) = case_param.def {
                    self.bind_def(def, case_reg);
                }
                if let Some(pat) = payload_param.pattern {
                    self.bind(pat, payload_reg)?;
                } else if let Some(def) = payload_param.def {
                    self.bind_def(def, payload_reg);
                }
                let result = self.expr(body)?;
                active |= self.current.is_some();
                if self.current.is_some() {
                    self.join_with(end, &names, result);
                }
                Ok(())
            })();

            self.overlays.pop();
            self.statics = old_statics;
            arm_res?;

            if let Some(miss) = next_case {
                self.locals.clear();
                for (id, param) in names.iter().copied().zip(self.params(miss)) {
                    self.locals.insert(id, param);
                }
                self.scopes.clone_from(&scopes);
                self.current = Some(miss);
            }
        }
        self.inline_return = old_inline_return;
        let has_end_jump = active
            || self
                .function
                .blocks
                .iter()
                .any(|b| matches!(b.terminator, Some(Terminator::Jump(t, _)) if t == end));
        if has_end_jump {
            self.current = Some(end);
            self.locals.clear();
            for (id, param) in names.iter().copied().zip(self.params(end)) {
                self.locals.insert(id, param);
            }
            self.scopes = scopes;
            Ok(self.result_param(end))
        } else {
            self.current = None;
            Ok(self.unit())
        }
    }
}
