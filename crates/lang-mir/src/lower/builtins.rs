use std::collections::BTreeMap;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::Span;
use lang_ty::{
    Ty, Value,
    tir::{TirArg, TirExpr, TirExprId},
};

use super::{Builder, Result};
use crate::{BitUnaryOp, FloatUnaryOp, Instruction, Register, RuntimeOp, Terminator, WrapBinOp};

#[derive(Clone, Copy)]
enum AtomicElem {
    Bool,
    U8,
    U32,
    I32,
    U64,
    I64,
}

impl AtomicElem {
    const fn init_stack_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicInitStack8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicInitStack32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicInitStack64,
        }
    }

    const fn alloc_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicAlloc8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicAlloc32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicAlloc64,
        }
    }

    const fn load_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicLoad8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicLoad32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicLoad64,
        }
    }

    const fn store_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicStore8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicStore32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicStore64,
        }
    }

    const fn swap_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicSwap8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicSwap32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicSwap64,
        }
    }

    const fn fetch_add_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicFetchAdd8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicFetchAdd32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicFetchAdd64,
        }
    }

    const fn fetch_sub_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicFetchSub8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicFetchSub32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicFetchSub64,
        }
    }

    const fn cas_op(self) -> RuntimeOp {
        match self {
            Self::Bool | Self::U8 => RuntimeOp::AtomicCas8,
            Self::U32 | Self::I32 => RuntimeOp::AtomicCas32,
            Self::U64 | Self::I64 => RuntimeOp::AtomicCas64,
        }
    }
}

impl Builder<'_, '_> {
    pub(super) fn primitive(
        &mut self,
        id: DefinitionId,
        name: &str,
        args: &[TirArg],
        span: Span,
    ) -> Result<Register> {
        let intrinsic = self.global.typed.hir.intrinsic(id);
        if intrinsic == Some(Intrinsic::ResumeCtl) {
            let Some(k_arg) = args.first() else {
                return Err(self.unsupported(span, "Ctl::resume missing continuation argument"));
            };
            if let TirExpr::Path {
                def: Some(k_id), ..
            } = &self.tir().expr(k_arg.value).kind
                && self.tail_resume_k == Some(*k_id)
            {
                let val = match args.get(1) {
                    Some(v) => self.expr(v.value)?,
                    None => self.unit(),
                };
                self.disarm_consumed_args(args.get(1..).unwrap_or(&[]));
                return Ok(val);
            }
            let k = self.expr(k_arg.value)?;
            let val = match args.get(1) {
                Some(v) => self.expr(v.value)?,
                None => self.unit(),
            };
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::ResumeCtl, vec![k, val]));
        }
        if intrinsic == Some(Intrinsic::SysFdIoctl)
            && let [fd_arg, req_arg, arg_arg] = args
        {
            let fd = self.expr(fd_arg.value)?;
            let req = self.expr(req_arg.value)?;
            let req_raw = self.instruction(Instruction::UnboxU64(req));
            let arg = self.expr(arg_arg.value)?;
            let arg_raw = self.instruction(Instruction::UnboxI64(arg));
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::SysFdIoctl, vec![fd, req_raw, arg_raw]));
        }
        if intrinsic == Some(Intrinsic::SysFdIoctlBytes)
            && let [fd_arg, req_arg, buf_arg] = args
        {
            let fd = self.expr(fd_arg.value)?;
            let req = self.expr(req_arg.value)?;
            let req_raw = self.instruction(Instruction::UnboxU64(req));
            let buf = self.expr(buf_arg.value)?;
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::SysFdIoctlBytes, vec![fd, req_raw, buf]));
        }
        if intrinsic == Some(Intrinsic::SysMmapFd)
            && let [fd_arg, off_arg, len_arg, writable_arg] = args
        {
            let fd = self.expr(fd_arg.value)?;
            let off = self.expr(off_arg.value)?;
            let off_raw = self.instruction(Instruction::UnboxU64(off));
            let len = self.expr(len_arg.value)?;
            let writable = self.expr(writable_arg.value)?;
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::SysMmapFd, vec![fd, off_raw, len, writable]));
        }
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
        if intrinsic == Some(Intrinsic::ArrayWithSplitMut)
            && let [xs_arg, mid_arg, body_arg] = args
        {
            return self.lower_array_with_split_mut(
                xs_arg.value,
                mid_arg.value,
                body_arg.value,
                span,
            );
        }
        if intrinsic == Some(Intrinsic::AtomicWithCell)
            && let [init_arg, action_arg] = args
        {
            return self.lower_atomic_with_cell(id, init_arg.value, action_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::StaticWithCritical)
            && let [cell_arg, body_arg] = args
        {
            return self.lower_static_with_critical(cell_arg.value, body_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::StaticGetCritical)
            && let [cell_arg] = args
        {
            return self.lower_static_get_critical(id, cell_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::StaticSetCritical)
            && let [cell_arg, val_arg] = args
        {
            return self.lower_static_set_critical(id, cell_arg.value, val_arg.value, args, span);
        }
        if matches!(
            intrinsic,
            Some(Intrinsic::StaticAtomic | Intrinsic::StaticCriticalCell | Intrinsic::StaticRingU8)
        ) {
            return Err(self.unsupported(
                span,
                "Sys::Static constructors must directly initialize a module-level `let` binding",
            ));
        }
        if intrinsic == Some(Intrinsic::ParJoin)
            && let [left_arg, right_arg] = args
        {
            return self.lower_par_join(left_arg.value, right_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::MutexWith)
            && let [init_arg, body_arg] = args
        {
            return self.lower_mutex_with(init_arg.value, body_arg.value, span);
        }
        if let Some(intr @ (Intrinsic::MutexLock | Intrinsic::MutexTryLock)) = intrinsic
            && let [m_arg, body_arg] = args
        {
            return self.lower_mutex_lock(intr, m_arg.value, body_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::MutexCreate)
            && let [init_arg] = args
        {
            return self.lower_mutex_create(init_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::MutexGet)
            && let [m_arg] = args
        {
            return self.lower_mutex_get(m_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::MutexSet)
            && let [m_arg, val_arg] = args
        {
            let m = self.expr(m_arg.value)?;
            let val = self.expr(val_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::MutexSet, vec![m, val]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::MutexFree)
            && let [m_arg] = args
        {
            let m = self.expr(m_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::MutexFree, vec![m]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::ChanBounded)
            && let [cap_arg] = args
        {
            return self.lower_chan_bounded(cap_arg.value, span);
        }
        if let Some(
            intr @ (Intrinsic::ChanSend
            | Intrinsic::ChanSendNew
            | Intrinsic::ChanTrySend
            | Intrinsic::ChanTrySendNew),
        ) = intrinsic
            && let [tx_arg, val_arg] = args
        {
            return self.lower_chan_send(intr, tx_arg.value, val_arg.value, args, span);
        }
        if let Some(intr @ (Intrinsic::ChanRecv | Intrinsic::ChanRecvNew | Intrinsic::ChanTryRecv)) =
            intrinsic
            && let [rx_arg] = args
        {
            return self.lower_chan_recv(intr, rx_arg.value, span);
        }
        if intrinsic == Some(Intrinsic::ChanCloseTx)
            && let [tx_arg] = args
        {
            let tx = self.expr(tx_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::ChanCloseTx, vec![tx]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::ChanCloseRx)
            && let [rx_arg] = args
        {
            let rx = self.expr(rx_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::ChanCloseRx, vec![rx]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::SharedCellCreate)
            && let [init_arg] = args
        {
            let init = self.expr(init_arg.value)?;
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::SharedCellNew, vec![init]));
        }
        if intrinsic == Some(Intrinsic::SharedCellLoad)
            && let [cell_arg] = args
        {
            let cell = self.expr(cell_arg.value)?;
            return Ok(self.runtime(RuntimeOp::SharedCellLoad, vec![cell]));
        }
        if intrinsic == Some(Intrinsic::SharedCellStore)
            && let [cell_arg, val_arg] = args
        {
            let cell = self.expr(cell_arg.value)?;
            let val = self.expr(val_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::SharedCellStore, vec![cell, val]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::SharedCellCas)
            && let [cell_arg, exp_arg, next_arg] = args
        {
            let cell = self.expr(cell_arg.value)?;
            let exp = self.expr(exp_arg.value)?;
            let next = self.expr(next_arg.value)?;
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::SharedCellCas, vec![cell, exp, next]));
        }
        if intrinsic == Some(Intrinsic::ConcSpawn)
            && let [scope_arg, task_arg] = args
        {
            let scope_val = self.expr(scope_arg.value)?;
            let slot0 = self.instruction(Instruction::RawU64(0));
            let scope_id = self.runtime(RuntimeOp::RecordGet, vec![scope_val, slot0]);
            let task_clo = self.expr(task_arg.value)?;
            return Ok(self.runtime(RuntimeOp::ConcSpawn, vec![scope_id, task_clo]));
        }
        if intrinsic == Some(Intrinsic::ConcJoin)
            && let [task_arg] = args
        {
            let tid = self.expr(task_arg.value)?;
            return Ok(self.runtime(RuntimeOp::ConcJoin, vec![tid]));
        }
        if intrinsic == Some(Intrinsic::ConcRace)
            && let [first_arg, second_arg] = args
        {
            let f_clo = self.expr(first_arg.value)?;
            let s_clo = self.expr(second_arg.value)?;
            let out_slot = self.instruction(Instruction::StackSretBuf(8));
            let winner_idx = self.runtime(RuntimeOp::ConcRace, vec![f_clo, s_clo, out_slot]);
            let win_val = self.runtime(RuntimeOp::OutBufRead, vec![out_slot]);
            let zero = self.integer("0");
            let is_first = self.instruction(Instruction::IntBinOp {
                op: crate::IntBinOp::Eq,
                left: winner_idx,
                right: zero,
            });
            let first_blk = self.block(0);
            let second_blk = self.block(0);
            let join = self.block(1);
            self.terminate(Terminator::Branch {
                condition: is_first,
                yes: first_blk,
                no: second_blk,
            });
            self.current = Some(first_blk);
            let v1 = self.tag("First", vec![win_val]);
            self.terminate(Terminator::Jump(join, vec![v1]));
            self.current = Some(second_blk);
            let v2 = self.tag("Second", vec![win_val]);
            self.terminate(Terminator::Jump(join, vec![v2]));
            self.current = Some(join);
            return Ok(self.result_param(join));
        }
        if intrinsic == Some(Intrinsic::ConcRaceAny)
            && let [tasks_arg] = args
        {
            let tasks_reg = self.expr(tasks_arg.value)?;
            let out_slot = self.instruction(Instruction::StackSretBuf(8));
            let winner_idx = self.runtime(RuntimeOp::ConcRaceAny, vec![tasks_reg, out_slot]);
            let win_val = self.runtime(RuntimeOp::OutBufRead, vec![out_slot]);
            return Ok(self.build_tuple(vec![winner_idx, win_val]));
        }
        if intrinsic == Some(Intrinsic::ConcChanBounded)
            && let [cap_arg] = args
        {
            let cap = self.expr(cap_arg.value)?;
            let cid = self.runtime(RuntimeOp::ConcChanNew, vec![cap]);
            return Ok(self.build_tuple(vec![cid, cid]));
        }
        if let Some(
            intr @ (Intrinsic::ConcChanSend
            | Intrinsic::ConcChanSendNew
            | Intrinsic::ConcChanTrySend
            | Intrinsic::ConcChanTrySendNew),
        ) = intrinsic
            && let [tx_arg, val_arg] = args
        {
            return self.lower_conc_chan_send(intr, tx_arg.value, val_arg.value, args);
        }
        if let Some(
            intr @ (Intrinsic::ConcChanRecv
            | Intrinsic::ConcChanRecvNew
            | Intrinsic::ConcChanTryRecv),
        ) = intrinsic
            && let [rx_arg] = args
        {
            return self.lower_conc_chan_recv(intr, rx_arg.value);
        }
        if intrinsic == Some(Intrinsic::ConcChanCloseTx)
            && let [tx_arg] = args
        {
            let tx = self.expr(tx_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::ConcChanCloseTx, vec![tx]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::ConcChanCloseRx)
            && let [rx_arg] = args
        {
            let rx = self.expr(rx_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::ConcChanCloseRx, vec![rx]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::ConcWatchCreate)
            && let [init_arg] = args
        {
            let init = self.expr(init_arg.value)?;
            self.disarm_consumed_args(args);
            let wid = self.runtime(RuntimeOp::ConcWatchNew, vec![init]);
            return Ok(self.build_tuple(vec![wid, wid]));
        }
        if intrinsic == Some(Intrinsic::ConcWatchSend)
            && let [tx_arg, val_arg] = args
        {
            let tx = self.expr(tx_arg.value)?;
            let val = self.expr(val_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::ConcWatchSend, vec![tx, val]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::ConcWatchLatest)
            && let [rx_arg] = args
        {
            let rx = self.expr(rx_arg.value)?;
            let out_slot = self.instruction(Instruction::StackSretBuf(8));
            let ver = self.runtime(RuntimeOp::ConcWatchLatest, vec![rx, out_slot]);
            let val = self.runtime(RuntimeOp::OutBufRead, vec![out_slot]);
            return Ok(self.build_tuple(vec![val, ver]));
        }
        if intrinsic == Some(Intrinsic::ConcWatchChanged)
            && let [rx_arg, since_arg] = args
        {
            let rx = self.expr(rx_arg.value)?;
            let since = self.expr(since_arg.value)?;
            let out_slot = self.instruction(Instruction::StackSretBuf(8));
            let ver_or_neg = self.runtime(RuntimeOp::ConcWatchChanged, vec![rx, since, out_slot]);
            let zero = self.integer("0");
            let is_ok = self.instruction(Instruction::IntBinOp {
                op: crate::IntBinOp::Ge,
                left: ver_or_neg,
                right: zero,
            });
            let ok_blk = self.block(0);
            let closed_blk = self.block(0);
            let join = self.block(1);
            self.terminate(Terminator::Branch {
                condition: is_ok,
                yes: ok_blk,
                no: closed_blk,
            });
            self.current = Some(ok_blk);
            let val = self.runtime(RuntimeOp::OutBufRead, vec![out_slot]);
            let pair = self.build_tuple(vec![val, ver_or_neg]);
            let ok_res = self.tag("Ok", vec![pair]);
            self.terminate(Terminator::Jump(join, vec![ok_res]));
            self.current = Some(closed_blk);
            let closed_tag = self.tag("Closed", Vec::new());
            let err_res = self.tag("Err", vec![closed_tag]);
            self.terminate(Terminator::Jump(join, vec![err_res]));
            self.current = Some(join);
            return Ok(self.result_param(join));
        }
        if intrinsic == Some(Intrinsic::ConcWatchClose)
            && let [tx_arg] = args
        {
            let tx = self.expr(tx_arg.value)?;
            self.disarm_consumed_args(args);
            self.runtime(RuntimeOp::ConcWatchClose, vec![tx]);
            return Ok(self.unit());
        }
        if intrinsic == Some(Intrinsic::ConcBlocking)
            && let [work_arg] = args
        {
            let work_clo = self.expr(work_arg.value)?;
            return Ok(self.runtime(RuntimeOp::ConcBlocking, vec![work_clo]));
        }
        if intrinsic == Some(Intrinsic::AioSubmitRead)
            && let [fd_arg, buf_arg] = args
        {
            let fd = self.expr(fd_arg.value)?;
            let buf = self.expr(buf_arg.value)?;
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::AioSubmitRead, vec![fd, buf]));
        }
        if intrinsic == Some(Intrinsic::AioSubmitWrite)
            && let [fd_arg, buf_arg] = args
        {
            let fd = self.expr(fd_arg.value)?;
            let buf = self.expr(buf_arg.value)?;
            self.disarm_consumed_args(args);
            return Ok(self.runtime(RuntimeOp::AioSubmitWrite, vec![fd, buf]));
        }
        if intrinsic == Some(Intrinsic::AioFinish)
            && let [op_arg] = args
        {
            let op_id = self.expr(op_arg.value)?;
            self.disarm_consumed_args(args);
            let out_buf = self.instruction(Instruction::StackSretBuf(8));
            let status = self.runtime(RuntimeOp::AioFinish, vec![op_id, out_buf]);
            let buf_handle = self.runtime(RuntimeOp::OutBufRead, vec![out_buf]);
            return Ok(self.build_tuple(vec![status, buf_handle]));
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
            (Some(intr), vals) if Self::is_float_intrinsic(intr) => {
                let is_f32 = match intr {
                    Intrinsic::NumericToFloat => self
                        .global
                        .typed
                        .types
                        .get(&span)
                        .is_some_and(|t| self.concrete(t).erased_base() == Ty::F32),
                    Intrinsic::NumericParseFloat => {
                        self.global.typed.types.get(&span).is_some_and(|t| {
                            self.concrete(t)
                                .as_option(&self.global.typed.hir)
                                .is_some_and(|inner| inner.erased_base() == Ty::F32)
                        })
                    }
                    _ => args
                        .first()
                        .and_then(|a| self.tir().expr(a.value).ty.as_ref())
                        .is_some_and(|t| self.concrete(t).erased_base() == Ty::F32),
                };
                return Ok(self.emit_float_intrinsic(intr, is_f32, vals));
            }
            (
                Some(
                    intr
                    @ (Intrinsic::SysClzU32 | Intrinsic::SysCtzU32 | Intrinsic::SysPopcountU32),
                ),
                [x],
            ) if self.global.target.is_c() => {
                let raw = self.instruction(Instruction::UnboxU32(*x));
                let op = match intr {
                    Intrinsic::SysClzU32 => BitUnaryOp::Clz,
                    Intrinsic::SysCtzU32 => BitUnaryOp::Ctz,
                    _ => BitUnaryOp::Popcount,
                };
                return Ok(self.instruction(Instruction::U32BitUnary { op, value: raw }));
            }
            (Some(Intrinsic::SysMmioRead), [addr]) => {
                let raw_addr = self.instruction(Instruction::UnboxU64(*addr));
                let target_ty = self
                    .first_type_arg(id, span)
                    .or_else(|| self.global.typed.types.get(&span).map(|t| self.concrete(t)));
                let op = match self.ty_int_bounds(target_ty.as_ref()) {
                    Some((lo, hi)) if lo >= 0 && hi <= u8::MAX as i128 => RuntimeOp::SysMmioReadU8,
                    Some((lo, hi)) if lo >= 0 && hi <= u16::MAX as i128 => {
                        RuntimeOp::SysMmioReadU16
                    }
                    _ => RuntimeOp::SysMmioReadU32,
                };
                return Ok(self.runtime(op, vec![raw_addr]));
            }
            (Some(Intrinsic::SysMmioWrite), [addr, val]) => {
                let raw_addr = self.instruction(Instruction::UnboxU64(*addr));
                let raw_val = self.instruction(Instruction::UnboxU64(*val));
                let target_ty = self.first_type_arg(id, span).or_else(|| {
                    args.get(1)
                        .and_then(|a| self.tir().expr(a.value).ty.as_ref())
                        .map(|t| self.concrete(t))
                });
                let op = match self.ty_int_bounds(target_ty.as_ref()) {
                    Some((lo, hi)) if lo >= 0 && hi <= u8::MAX as i128 => RuntimeOp::SysMmioWriteU8,
                    Some((lo, hi)) if lo >= 0 && hi <= u16::MAX as i128 => {
                        RuntimeOp::SysMmioWriteU16
                    }
                    _ => RuntimeOp::SysMmioWriteU32,
                };
                self.runtime(op, vec![raw_addr, raw_val]);
                return Ok(self.unit());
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
            (Some(Intrinsic::AtomicAlloc), [init]) => {
                let elem = self.atomic_elem_for_call(id, span, args.first().map(|a| a.value));
                let raw = self.unbox_atomic_val(elem, *init);
                return Ok(self.runtime(elem.alloc_op(), vec![raw]));
            }
            (Some(Intrinsic::AtomicFree), [handle]) => {
                self.runtime(RuntimeOp::AtomicFree, vec![*handle]);
                return Ok(self.unit());
            }
            (Some(Intrinsic::AtomicLoad), [handle, ord]) => {
                let elem = self.atomic_elem_for_call(id, span, None);
                let raw_ord = self.instruction(Instruction::UnboxU64(*ord));
                let raw = self.runtime(elem.load_op(), vec![*handle, raw_ord]);
                return Ok(self.box_atomic_val(elem, raw));
            }
            (Some(Intrinsic::AtomicStore), [handle, val, ord]) => {
                let elem = self.atomic_elem_for_call(id, span, args.get(1).map(|a| a.value));
                let raw_val = self.unbox_atomic_val(elem, *val);
                let raw_ord = self.instruction(Instruction::UnboxU64(*ord));
                self.runtime(elem.store_op(), vec![*handle, raw_val, raw_ord]);
                return Ok(self.unit());
            }
            (Some(Intrinsic::AtomicSwap), [handle, val, ord]) => {
                let elem = self.atomic_elem_for_call(id, span, args.get(1).map(|a| a.value));
                let raw_val = self.unbox_atomic_val(elem, *val);
                let raw_ord = self.instruction(Instruction::UnboxU64(*ord));
                let prev = self.runtime(elem.swap_op(), vec![*handle, raw_val, raw_ord]);
                return Ok(self.box_atomic_val(elem, prev));
            }
            (Some(Intrinsic::AtomicFetchAdd), [handle, delta, ord]) => {
                let elem = self.atomic_elem_for_call(id, span, args.get(1).map(|a| a.value));
                let raw_d = self.unbox_atomic_val(elem, *delta);
                let raw_ord = self.instruction(Instruction::UnboxU64(*ord));
                let prev = self.runtime(elem.fetch_add_op(), vec![*handle, raw_d, raw_ord]);
                return Ok(self.box_atomic_val(elem, prev));
            }
            (Some(Intrinsic::AtomicFetchSub), [handle, delta, ord]) => {
                let elem = self.atomic_elem_for_call(id, span, args.get(1).map(|a| a.value));
                let raw_d = self.unbox_atomic_val(elem, *delta);
                let raw_ord = self.instruction(Instruction::UnboxU64(*ord));
                let prev = self.runtime(elem.fetch_sub_op(), vec![*handle, raw_d, raw_ord]);
                return Ok(self.box_atomic_val(elem, prev));
            }
            (Some(Intrinsic::AtomicCas), [handle, expected, desired, succ, fail]) => {
                let elem = self.atomic_elem_for_call(id, span, args.get(1).map(|a| a.value));
                let raw_exp = self.unbox_atomic_val(elem, *expected);
                let raw_des = self.unbox_atomic_val(elem, *desired);
                let raw_succ = self.instruction(Instruction::UnboxU64(*succ));
                let raw_fail = self.instruction(Instruction::UnboxU64(*fail));
                let shift = self.instruction(Instruction::ConstU64(8));
                let hi = self.instruction(Instruction::U64BinOp {
                    op: crate::IntBinOp::Shl,
                    left: raw_fail,
                    right: shift,
                });
                let packed = self.instruction(Instruction::U64BinOp {
                    op: crate::IntBinOp::BitOr,
                    left: raw_succ,
                    right: hi,
                });
                let out_prev = self.instruction(Instruction::StackSretBuf(8));
                let ok_bool = self.runtime(
                    elem.cas_op(),
                    vec![*handle, raw_exp, raw_des, packed, out_prev],
                );
                let prev_raw = self.runtime(RuntimeOp::OutBufRead, vec![out_prev]);
                if let Some(slot) = self.function.reg_types.get_mut(prev_raw.0) {
                    *slot = crate::MirTy::IntU64;
                }
                let prev_val = self.box_atomic_val(elem, prev_raw);
                let ok_blk = self.block(0);
                let err_blk = self.block(0);
                let join = self.block(1);
                self.terminate(Terminator::Branch {
                    condition: ok_bool,
                    yes: ok_blk,
                    no: err_blk,
                });
                self.current = Some(ok_blk);
                let ok_res = self.tag_in("Ok", vec![prev_val], self.arena_depth > 0);
                self.terminate(Terminator::Jump(join, vec![ok_res]));
                self.current = Some(err_blk);
                let err_res = self.tag_in("Err", vec![prev_val], self.arena_depth > 0);
                self.terminate(Terminator::Jump(join, vec![err_res]));
                self.current = Some(join);
                return Ok(self.result_param(join));
            }
            (Some(Intrinsic::AtomicFence), [ord]) => {
                let raw_ord = self.instruction(Instruction::UnboxU64(*ord));
                self.runtime(RuntimeOp::AtomicFence, vec![raw_ord]);
                return Ok(self.unit());
            }
            _ => {}
        }
        let Some(op) = self.global.typed.hir.runtime_op(id) else {
            return Err(self.unsupported(span, &format!("primitive {name}")));
        };
        match (op, values.as_slice()) {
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
                Ty::Array(m) => self.global.typed.is_flat_arena_layout(&m.ty),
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
            TirExpr::Closure { params, .. } if params.len() == 1
        );
        let names: Vec<_> = if is_inline_closure {
            saved_locals.keys().copied().collect()
        } else {
            Vec::new()
        };
        let caught = self.block(0);
        let join = self.block(names.len() + 1);
        self.traps.push((outer_scope_depth, caught));

        let parent_tok = self.runtime(RuntimeOp::ArenaCurrent, Vec::new());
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
            && let [parent_param] = params.as_slice()
        {
            let parent_param = parent_param.clone();
            let body = *body;
            let body_scope_depth = self.scopes.len();
            let end = self.block(names.len() + 1);
            let old_inline_return =
                self.inline_return
                    .replace((end, body_scope_depth, names.clone()));
            if let Some(pat) = parent_param.pattern {
                self.bind(pat, parent_tok)?;
            } else if let Some(def) = parent_param.def {
                self.bind_param_def(def, parent_tok);
            }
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
            self.invoke_closure(closure, vec![parent_tok])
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

    fn bool_to_raw_u64(&mut self, val: Register) -> Register {
        let yes = self.block(0);
        let no = self.block(0);
        let join = self.block(1);
        if let Some(p) = self.params(join).first()
            && let Some(slot) = self.function.reg_types.get_mut(p.0)
        {
            *slot = crate::MirTy::IntU64;
        }
        self.terminate(Terminator::Branch {
            condition: val,
            yes,
            no,
        });
        self.current = Some(yes);
        let one = self.instruction(Instruction::ConstU64(1));
        self.terminate(Terminator::Jump(join, vec![one]));
        self.current = Some(no);
        let zero = self.instruction(Instruction::ConstU64(0));
        self.terminate(Terminator::Jump(join, vec![zero]));
        self.current = Some(join);
        self.result_param(join)
    }

    fn raw_u64_to_bool(&mut self, raw: Register) -> Register {
        let zero = self.instruction(Instruction::ConstU64(0));
        self.instruction(Instruction::U64BinOp {
            op: crate::IntBinOp::Ne,
            left: raw,
            right: zero,
        })
    }

    fn box_u64_for_target(&mut self, raw: Register) -> Register {
        if self.use_stack_flat() {
            self.instruction(Instruction::U64ToSmallInt(raw))
        } else {
            self.instruction(Instruction::BoxU64(raw))
        }
    }

    fn box_i64_for_target(&mut self, raw: Register) -> Register {
        if self.use_stack_flat() {
            self.instruction(Instruction::I64ToSmallInt(raw))
        } else {
            self.instruction(Instruction::BoxI64(raw))
        }
    }

    fn flat_payload_sret_bytes(&self, ty: &Ty) -> u32 {
        if !self.use_stack_flat() {
            return 0;
        }
        let concrete = self.concrete(ty);
        match self.global.typed.flat_sret_bytes(&concrete) {
            Some(b) if b > 0 => ((b as u32) + 7) & !7,
            _ => 0,
        }
    }

    fn invoke_inline_or_closure(
        &mut self,
        callback_expr: TirExprId,
        arg_regs: Vec<Register>,
        span: Span,
    ) -> Result<Register> {
        let inline_info = match &self.tir().expr(callback_expr).kind {
            TirExpr::Closure { params, body } => {
                let runtime_params: Vec<_> =
                    params.iter().filter(|p| !p.is_meta).cloned().collect();
                (runtime_params.len() == arg_regs.len()).then_some((runtime_params, *body))
            }
            _ => None,
        };
        if let Some((runtime_params, body)) = inline_info {
            let saved_locals = self.locals.clone();
            let names: Vec<_> = saved_locals.keys().copied().collect();
            let scope_depth = self.scopes.len();
            let end = self.block(names.len() + 1);
            for (param, reg) in runtime_params.iter().zip(arg_regs) {
                if let Some(pat) = param.pattern {
                    if let lang_ty::tir::TirPat::Binding { def: Some(def), .. } =
                        &self.tir().pat(pat).kind
                    {
                        self.bind_param_def(*def, reg);
                    } else {
                        self.bind(pat, reg)?;
                    }
                } else if let Some(def) = param.def {
                    self.bind_param_def(def, reg);
                }
            }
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
            self.locals.clear();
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
                .ok_or_else(|| self.unsupported(span, "inline callback result"))
        } else {
            let closure = self.expr(callback_expr)?;
            Ok(self.invoke_closure(closure, arg_regs))
        }
    }

    fn lower_array_with_split_mut(
        &mut self,
        xs_expr: TirExprId,
        mid_expr: TirExprId,
        body_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let is_sys_buf = self.tir().expr(xs_expr).ty.as_ref().is_some_and(|ty| {
            matches!(
                self.concrete(ty).erased_base(),
                Ty::Adt(adt) if self.global.typed.hir.is_sys_buffer(adt.definition)
            )
        });
        let xs_reg = self.expr(xs_expr)?;
        let mid_reg = self.expr(mid_expr)?;
        if let Some(slot) = self.function.reg_types.get_mut(mid_reg.0)
            && matches!(*slot, crate::MirTy::Any | crate::MirTy::Int)
        {
            *slot = crate::MirTy::SmallInt;
        }
        let len_op = if is_sys_buf {
            RuntimeOp::SysBufLen
        } else {
            RuntimeOp::Len
        };
        let len_reg = self.runtime(len_op, vec![xs_reg]);
        let right_len = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Sub,
            left: len_reg,
            right: mid_reg,
        });
        if let Some(slot) = self.function.reg_types.get_mut(right_len.0) {
            *slot = crate::MirTy::SmallInt;
        }
        let zero = self.integer("0");
        let (view_op, commit_op, hdr_bytes) = if is_sys_buf {
            (
                RuntimeOp::SysBufSplitView,
                RuntimeOp::SysBufSplitCommit,
                lang_abi::layout::SYS_BUF_HDR_SIZE as u32,
            )
        } else {
            (RuntimeOp::ArraySplitView, RuntimeOp::ArraySplitCommit, 48)
        };
        let left_buf = self.instruction(Instruction::StackSretBuf(hdr_bytes));
        let right_buf = self.instruction(Instruction::StackSretBuf(hdr_bytes));
        let left_view = self.runtime(view_op, vec![xs_reg, zero, mid_reg, left_buf]);
        let right_view = self.runtime(view_op, vec![xs_reg, mid_reg, right_len, right_buf]);
        let make_scope = |parent, view, off| {
            if is_sys_buf {
                super::ScopeAction::CommitSysBufSplit(parent, view, off)
            } else {
                super::ScopeAction::CommitSplit(parent, view, off)
            }
        };
        self.scopes.push(make_scope(xs_reg, left_view, zero));
        self.scopes.push(make_scope(xs_reg, right_view, mid_reg));
        let res = self.invoke_inline_or_closure(body_expr, vec![left_view, right_view], span)?;
        let _ = self.scopes.pop();
        let _ = self.scopes.pop();
        self.runtime(commit_op, vec![xs_reg, right_view, mid_reg]);
        self.runtime(commit_op, vec![xs_reg, left_view, zero]);
        Ok(res)
    }

    pub(super) fn try_lower_c_bits_u32(
        &mut self,
        id: DefinitionId,
        values: &[Register],
    ) -> Option<Register> {
        let export = self.global.typed.hir.export_name(id);
        let (_, fn_name) = export.rsplit_once("::Bits::")?;
        match (fn_name, values) {
            ("wrapping_add_u32", [a, b]) => {
                let ra = self.instruction(Instruction::UnboxU32(*a));
                let rb = self.instruction(Instruction::UnboxU32(*b));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::Add,
                    left: ra,
                    right: rb,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("wrapping_sub_u32", [a, b]) => {
                let ra = self.instruction(Instruction::UnboxU32(*a));
                let rb = self.instruction(Instruction::UnboxU32(*b));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::Sub,
                    left: ra,
                    right: rb,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("wrapping_mul_u32", [a, b]) => {
                let ra = self.instruction(Instruction::UnboxU32(*a));
                let rb = self.instruction(Instruction::UnboxU32(*b));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::Mul,
                    left: ra,
                    right: rb,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("saturating_add_u32", [a, b]) => {
                let ra = self.instruction(Instruction::UnboxU32(*a));
                let rb = self.instruction(Instruction::UnboxU32(*b));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::SatAdd,
                    left: ra,
                    right: rb,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("saturating_sub_u32", [a, b]) => {
                let ra = self.instruction(Instruction::UnboxU32(*a));
                let rb = self.instruction(Instruction::UnboxU32(*b));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::SatSub,
                    left: ra,
                    right: rb,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("rotl_u32", [x, n]) => {
                let rx = self.instruction(Instruction::UnboxU32(*x));
                let rn = self.instruction(Instruction::UnboxU32(*n));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::Rotl,
                    left: rx,
                    right: rn,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("rotr_u32", [x, n]) => {
                let rx = self.instruction(Instruction::UnboxU32(*x));
                let rn = self.instruction(Instruction::UnboxU32(*n));
                let res = self.instruction(Instruction::U32WrapOp {
                    op: WrapBinOp::Rotr,
                    left: rx,
                    right: rn,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("bswap_u32", [x]) => {
                let rx = self.instruction(Instruction::UnboxU32(*x));
                let res = self.instruction(Instruction::U32BitUnary {
                    op: BitUnaryOp::Bswap,
                    value: rx,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            ("reverse_bits_u32", [x]) => {
                let rx = self.instruction(Instruction::UnboxU32(*x));
                let res = self.instruction(Instruction::U32BitUnary {
                    op: BitUnaryOp::RevBits,
                    value: rx,
                });
                Some(self.instruction(Instruction::U32ToSmallInt(res)))
            }
            _ => None,
        }
    }

    fn first_type_arg(&self, callee_id: DefinitionId, span: Span) -> Option<Ty> {
        let args = self.lookup_type_arguments(span)?;
        let def = self.global.typed.hir.definition(callee_id);
        if let Some(stmt) = def.stmt
            && let lang_syntax::syntax::StmtKind::Function(f) = &self
                .global
                .typed
                .hir
                .file(def.name.span.file)
                .ast
                .stmt(stmt)
                .value
                .kind
            && let Some(first_g) = f.generics.first()
            && let Some(lang_hir::Resolution::Definition(gid)) =
                self.global.typed.hir.resolve(first_g.name.span)
            && let Some(ty) = args.get(&gid)
        {
            return Some(self.concrete(ty));
        }
        args.values().next().map(|ty| self.concrete(ty))
    }

    fn atomic_elem_from_ty(&self, ty: &Ty) -> AtomicElem {
        let concrete = self.concrete(ty);
        if concrete.erased_base() == Ty::Bool {
            return AtomicElem::Bool;
        }
        if let Some((lo, hi)) = self.ty_int_bounds(Some(&concrete)) {
            if lo >= 0 && hi <= u8::MAX as i128 {
                return AtomicElem::U8;
            }
            if lo >= 0 && hi <= u32::MAX as i128 {
                return AtomicElem::U32;
            }
            if lo >= i32::MIN as i128 && hi <= i32::MAX as i128 {
                return AtomicElem::I32;
            }
            if lo >= 0 && hi <= u64::MAX as i128 {
                return AtomicElem::U64;
            }
            if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
                return AtomicElem::I64;
            }
        }
        AtomicElem::U64
    }

    fn atomic_elem_for_call(
        &self,
        callee_id: DefinitionId,
        span: Span,
        fallback_expr: Option<TirExprId>,
    ) -> AtomicElem {
        if let Some(ty) = self.first_type_arg(callee_id, span) {
            return self.atomic_elem_from_ty(&ty);
        }
        if let Some(expr_id) = fallback_expr
            && let Some(ty) = self.tir().expr(expr_id).ty.as_ref()
        {
            return self.atomic_elem_from_ty(ty);
        }
        if let Some(ret_ty) = self.global.typed.types.get(&span) {
            return self.atomic_elem_from_ty(ret_ty);
        }
        AtomicElem::U64
    }

    fn unbox_atomic_val(&mut self, elem: AtomicElem, val: Register) -> Register {
        match elem {
            AtomicElem::Bool => self.bool_to_raw_u64(val),
            AtomicElem::U8 | AtomicElem::U32 | AtomicElem::U64 => {
                self.instruction(Instruction::UnboxU64(val))
            }
            AtomicElem::I32 | AtomicElem::I64 => self.instruction(Instruction::UnboxI64(val)),
        }
    }

    fn box_atomic_val(&mut self, elem: AtomicElem, raw: Register) -> Register {
        match elem {
            AtomicElem::Bool => self.raw_u64_to_bool(raw),
            AtomicElem::U8 | AtomicElem::U32 => self.instruction(Instruction::U64ToSmallInt(raw)),
            AtomicElem::I32 => {
                let mask32 = self.instruction(Instruction::ConstU64(0xFFFF_FFFF));
                let low = self.instruction(Instruction::U64BinOp {
                    op: crate::IntBinOp::BitAnd,
                    left: raw,
                    right: mask32,
                });
                let sign_mask = self.instruction(Instruction::ConstU64(0x8000_0000));
                let sign_bit = self.instruction(Instruction::U64BinOp {
                    op: crate::IntBinOp::BitAnd,
                    left: low,
                    right: sign_mask,
                });
                let one = self.instruction(Instruction::ConstU64(1));
                let sub_term = self.instruction(Instruction::U64BinOp {
                    op: crate::IntBinOp::Shl,
                    left: sign_bit,
                    right: one,
                });
                let low_smi = self.instruction(Instruction::U64ToSmallInt(low));
                let sub_smi = self.instruction(Instruction::U64ToSmallInt(sub_term));
                let signed = self.instruction(Instruction::IntBinOp {
                    op: crate::IntBinOp::Sub,
                    left: low_smi,
                    right: sub_smi,
                });
                if let Some(slot) = self.function.reg_types.get_mut(signed.0) {
                    *slot = crate::MirTy::SmallInt;
                }
                signed
            }
            AtomicElem::U64 => self.box_u64_for_target(raw),
            AtomicElem::I64 => {
                if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                    *slot = crate::MirTy::IntI64;
                }
                self.box_i64_for_target(raw)
            }
        }
    }

    fn lower_atomic_with_cell(
        &mut self,
        callee_id: DefinitionId,
        init_expr: TirExprId,
        action_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let elem = self.atomic_elem_for_call(callee_id, span, Some(init_expr));
        let init_val = self.expr(init_expr)?;
        let raw_init = self.unbox_atomic_val(elem, init_val);
        let slot = self.instruction(Instruction::StackSretBuf(8));
        let handle = self.runtime(elem.init_stack_op(), vec![slot, raw_init]);
        self.invoke_inline_or_closure(action_expr, vec![handle], span)
    }

    fn encode_static_scalar_word(&mut self, val: &Value, ty: &Ty, span: Span) -> Result<u64> {
        let concrete = self.concrete(ty);
        if concrete.erased_base() == Ty::F64 {
            return match val {
                Value::F64(bits) => Ok(*bits),
                _ => Err(self.unsupported(span, "expected f64 static initializer")),
            };
        }
        if let Some(raw_kind) = self.raw64_int_kind(&concrete) {
            return match val {
                Value::Int(n) => match raw_kind {
                    crate::StackArrayElem::I64 => num_traits::ToPrimitive::to_i64(n)
                        .map(|v| v as u64)
                        .ok_or_else(|| {
                            self.unsupported(span, "static I64 initializer out of range")
                        }),
                    _ => num_traits::ToPrimitive::to_u64(n).ok_or_else(|| {
                        self.unsupported(span, "static U64 initializer out of range")
                    }),
                },
                _ => Err(self.unsupported(span, "expected integer static initializer")),
            };
        }
        Ok(match val {
            Value::Unit => 0,
            Value::Bool(b) => {
                if *b {
                    6
                } else {
                    2
                }
            }
            Value::Int(n) => {
                let i = num_traits::ToPrimitive::to_i64(n).ok_or_else(|| {
                    self.unsupported(span, "static integer initializer out of range")
                })?;
                ((i as u64) << 1) | 1
            }
            Value::F32(bits) => (u64::from(*bits) << 32) | 10,
            Value::F64(bits) => *bits,
            Value::Tag(tag, items) if items.is_empty() => {
                let tag_id = self.global.intern_tag(tag);
                (u64::from(tag_id) << 3) | 4
            }
            _ => {
                return Err(self.unsupported(
                    span,
                    "static critical_cell initializer must be a flat scalar or flat record",
                ));
            }
        })
    }

    pub(super) fn try_lower_static_slot(
        &mut self,
        source: DefinitionId,
        expr: TirExprId,
        span: Span,
    ) -> Result<Option<usize>> {
        let call_node = self.tir().expr(expr);
        let call_span = call_node.span;
        let TirExpr::Call { callee, args } = &call_node.kind else {
            return Ok(None);
        };
        let TirExpr::Path {
            def: Some(callee_def),
            ..
        } = &self.tir().expr(*callee).kind
        else {
            return Ok(None);
        };
        let callee_def = *callee_def;
        let Some(
            intr @ (Intrinsic::StaticAtomic
            | Intrinsic::StaticCriticalCell
            | Intrinsic::StaticRingU8),
        ) = self.global.typed.hir.intrinsic(callee_def)
        else {
            return Ok(None);
        };
        if let Some(&existing) = self.global.static_index.get(&source) {
            return Ok(Some(existing));
        }
        let args = args.clone();
        let meta_val = self
            .global
            .typed
            .static_arguments(call_span, &BTreeMap::new(), &BTreeMap::new())
            .ok()
            .and_then(|m| m.into_values().next())
            .or_else(|| args.first().and_then(|a| self.static_expr(a.value)))
            .ok_or_else(|| self.unsupported(span, "non-constant Sys::Static initializer"))?;

        let slot = match intr {
            Intrinsic::StaticAtomic => {
                let elem =
                    self.atomic_elem_for_call(callee_def, call_span, args.first().map(|a| a.value));
                match elem {
                    AtomicElem::Bool => {
                        let b = match meta_val {
                            Value::Bool(b) => u8::from(b),
                            _ => {
                                return Err(
                                    self.unsupported(span, "expected bool atomic initializer")
                                );
                            }
                        };
                        crate::StaticSlot::Atomic8(b)
                    }
                    AtomicElem::U8 => {
                        let v = match meta_val {
                            Value::Int(ref n) => num_traits::ToPrimitive::to_u8(n),
                            _ => None,
                        }
                        .ok_or_else(|| self.unsupported(span, "expected U8 atomic initializer"))?;
                        crate::StaticSlot::Atomic8(v)
                    }
                    AtomicElem::U32 => {
                        let v = match meta_val {
                            Value::Int(ref n) => num_traits::ToPrimitive::to_u32(n),
                            _ => None,
                        }
                        .ok_or_else(|| self.unsupported(span, "expected U32 atomic initializer"))?;
                        crate::StaticSlot::Atomic32(v)
                    }
                    AtomicElem::I32 => {
                        let v = match meta_val {
                            Value::Int(ref n) => {
                                num_traits::ToPrimitive::to_i32(n).map(|x| x as u32)
                            }
                            _ => None,
                        }
                        .ok_or_else(|| self.unsupported(span, "expected I32 atomic initializer"))?;
                        crate::StaticSlot::Atomic32(v)
                    }
                    AtomicElem::U64 => {
                        let v = match meta_val {
                            Value::Int(ref n) => num_traits::ToPrimitive::to_u64(n),
                            _ => None,
                        }
                        .ok_or_else(|| self.unsupported(span, "expected U64 atomic initializer"))?;
                        crate::StaticSlot::Atomic64(v)
                    }
                    AtomicElem::I64 => {
                        let v = match meta_val {
                            Value::Int(ref n) => {
                                num_traits::ToPrimitive::to_i64(n).map(|x| x as u64)
                            }
                            _ => None,
                        }
                        .ok_or_else(|| self.unsupported(span, "expected I64 atomic initializer"))?;
                        crate::StaticSlot::Atomic64(v)
                    }
                }
            }
            Intrinsic::StaticCriticalCell => {
                let elem_ty = self
                    .first_type_arg(callee_def, call_span)
                    .or_else(|| {
                        args.first()
                            .and_then(|a| self.tir().expr(a.value).ty.as_ref())
                            .map(|t| self.concrete(t))
                    })
                    .unwrap_or(Ty::Unknown);
                if let Value::Record(ref rec_vals) = meta_val {
                    let record_fields = self.unwrap_record_ty(&elem_ty).map(|(f, _)| f);
                    let mut shape_spec = Vec::with_capacity(rec_vals.len());
                    let mut words = Vec::with_capacity(rec_vals.len());
                    for (fname, fval) in rec_vals {
                        let fty = record_fields
                            .as_ref()
                            .and_then(|fs| fs.get(fname))
                            .map(|m| self.concrete(&m.ty))
                            .unwrap_or_else(|| match fval {
                                Value::F64(_) => Ty::F64,
                                Value::F32(_) => Ty::F32,
                                Value::Bool(_) => Ty::Bool,
                                Value::Int(_) => Ty::Int,
                                _ => Ty::Unit,
                            });
                        let is_f64 = fty.erased_base() == Ty::F64 || matches!(fval, Value::F64(_));
                        shape_spec.push((fname.clone(), is_f64));
                        let w = self.encode_static_scalar_word(fval, &fty, span)?;
                        words.push(w);
                    }
                    let shape_id = self.global.intern_record_shape(shape_spec);
                    crate::StaticSlot::CriticalCell {
                        words,
                        record_shape_id: Some(shape_id),
                    }
                } else {
                    let word = self.encode_static_scalar_word(&meta_val, &elem_ty, span)?;
                    crate::StaticSlot::CriticalCell {
                        words: vec![word],
                        record_shape_id: None,
                    }
                }
            }
            Intrinsic::StaticRingU8 => {
                let cap = match meta_val {
                    Value::Int(ref n) => num_traits::ToPrimitive::to_usize(n),
                    _ => None,
                }
                .filter(|&c| c > 0)
                .ok_or_else(|| {
                    self.unsupported(span, "expected positive Sys::Static::ring_u8 capacity")
                })?;
                crate::StaticSlot::IrqRingU8 { cap }
            }
            _ => unreachable!(),
        };

        let idx = self.global.statics.len();
        self.global.statics.push(slot);
        self.global.static_index.insert(source, idx);
        Ok(Some(idx))
    }

    fn lower_static_with_critical(
        &mut self,
        cell_expr: TirExprId,
        body_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let cell = self.expr(cell_expr)?;
        let rec_ptr = self.runtime(RuntimeOp::StaticCriticalAddr, vec![cell]);
        let irq_state = self.runtime(RuntimeOp::StaticIrqEnter, Vec::new());
        self.scopes
            .push(super::ScopeAction::StaticIrqExit(irq_state));
        let res = self.invoke_inline_or_closure(body_expr, vec![rec_ptr], span)?;
        let _ = self.scopes.pop();
        self.runtime(RuntimeOp::StaticIrqExit, vec![irq_state]);
        Ok(res)
    }

    fn lower_static_get_critical(
        &mut self,
        callee_id: DefinitionId,
        cell_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let elem_ty = self
            .first_type_arg(callee_id, span)
            .or_else(|| self.global.typed.types.get(&span).map(|t| self.concrete(t)))
            .unwrap_or(Ty::Unknown);
        let cell = self.expr(cell_expr)?;
        if let Some((fields, false)) = self.unwrap_record_ty(&elem_ty) {
            let bytes = self
                .global
                .typed
                .flat_sret_bytes(&elem_ty)
                .unwrap_or(24 + (fields.len() as u64) * 8);
            let aligned_bytes = ((bytes as u32) + 7) & !7;
            let out_buf = self.instruction(Instruction::StackSretBuf(aligned_bytes));
            let rec = self.runtime(RuntimeOp::StaticCriticalGet, vec![cell, out_buf]);
            if self.alloc_mode == super::AllocMode::Gc && self.arena_depth == 0 {
                return Ok(self.runtime(RuntimeOp::PromoteToGc, vec![rec]));
            }
            return Ok(rec);
        }
        let zero = self.instruction(Instruction::RawU64(0));
        let raw = self.runtime(RuntimeOp::StaticCriticalGet, vec![cell, zero]);
        if elem_ty.erased_base() == Ty::F64 {
            let f = self.instruction(Instruction::BitcastU64ToF64(raw));
            return Ok(self.instruction(Instruction::BoxF64(f)));
        }
        if let Some(raw_kind) = self.raw64_int_kind(&elem_ty) {
            return Ok(match raw_kind {
                crate::StackArrayElem::I64 => {
                    if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                        *slot = crate::MirTy::IntI64;
                    }
                    self.box_i64_for_target(raw)
                }
                _ => {
                    if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                        *slot = crate::MirTy::IntU64;
                    }
                    self.box_u64_for_target(raw)
                }
            });
        }
        Ok(raw)
    }

    fn lower_static_set_critical(
        &mut self,
        callee_id: DefinitionId,
        cell_expr: TirExprId,
        val_expr: TirExprId,
        args: &[TirArg],
        span: Span,
    ) -> Result<Register> {
        let elem_ty = self
            .first_type_arg(callee_id, span)
            .or_else(|| {
                self.tir()
                    .expr(val_expr)
                    .ty
                    .as_ref()
                    .map(|t| self.concrete(t))
            })
            .unwrap_or(Ty::Unknown);
        let cell = self.expr(cell_expr)?;
        let val = self.expr(val_expr)?;
        self.disarm_consumed_args(args);
        if self.unwrap_record_ty(&elem_ty).is_some() {
            let is_rec = self.instruction(Instruction::RawU64(1));
            self.runtime(RuntimeOp::StaticCriticalSet, vec![cell, val, is_rec]);
            return Ok(self.unit());
        }
        let word = if elem_ty.erased_base() == Ty::F64 {
            let f = self.instruction(Instruction::UnboxF64(val));
            self.instruction(Instruction::BitcastF64ToU64(f))
        } else if let Some(raw_kind) = self.raw64_int_kind(&elem_ty) {
            match raw_kind {
                crate::StackArrayElem::I64 => self.instruction(Instruction::UnboxI64(val)),
                _ => self.instruction(Instruction::UnboxU64(val)),
            }
        } else {
            val
        };
        let is_rec = self.instruction(Instruction::RawU64(0));
        self.runtime(RuntimeOp::StaticCriticalSet, vec![cell, word, is_rec]);
        Ok(self.unit())
    }

    fn tir_expr_flat_sret_bytes(&self, expr_id: TirExprId) -> Option<u64> {
        const SMALL_INT_MIN: i128 = -(1i128 << 62);
        const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;
        let node = self.tir().expr(expr_id);
        if let Some(ty) = &node.ty {
            let concrete = self.concrete(ty);
            if let Some(bytes) = self.global.typed.flat_sret_bytes(&concrete) {
                return Some(bytes);
            }
            if matches!(concrete.erased_base(), Ty::Int)
                && self
                    .global
                    .typed
                    .proofs
                    .expr_int_bounds
                    .get(&node.span)
                    .is_some_and(|&(lo, hi)| lo <= hi && lo >= SMALL_INT_MIN && hi <= SMALL_INT_MAX)
            {
                return Some(0);
            }
        }
        match &node.kind {
            TirExpr::Block { stmts, .. } => {
                let last = *stmts.last()?;
                let super::TirStmt::Expr(tail) = &self.tir().stmt(last).kind else {
                    return None;
                };
                self.tir_expr_flat_sret_bytes(*tail)
            }
            TirExpr::Closure { body, .. } => self.tir_expr_flat_sret_bytes(*body),
            TirExpr::Tuple(items) => {
                if items.is_empty() {
                    return Some(0);
                }
                if items.len() > 64 {
                    return None;
                }
                let mut child_sum = 0u64;
                let mut has_nested = false;
                for &item in items {
                    let c = self.tir_expr_flat_sret_bytes(item)?;
                    let c = if self
                        .tir()
                        .expr(item)
                        .ty
                        .as_ref()
                        .is_some_and(|t| self.concrete(t).erased_base() == Ty::F64)
                    {
                        24
                    } else {
                        c
                    };
                    if c > 0 {
                        has_nested = true;
                        child_sum = child_sum.checked_add(c)?;
                    }
                }
                let hdr = if has_nested { 32u64 } else { 24u64 };
                let total = hdr
                    .checked_add((items.len() as u64).checked_mul(8)?)?
                    .checked_add(child_sum)?;
                (total <= lang_ty::MAX_FLAT_SRET_BYTES).then_some(total)
            }
            TirExpr::Call { callee, args } => {
                if let TirExpr::Path {
                    def: Some(def_id), ..
                } = &self.tir().expr(*callee).kind
                    && self.global.typed.hir.intrinsic(*def_id) == Some(Intrinsic::ParJoin)
                    && let [l, r] = args.as_slice()
                {
                    let lb = self.tir_expr_flat_sret_bytes(l.value)?;
                    let rb = self.tir_expr_flat_sret_bytes(r.value)?;
                    let child_sum = lb.checked_add(rb)?;
                    let hdr = if child_sum > 0 { 32u64 } else { 24u64 };
                    let total = hdr.checked_add(16)?.checked_add(child_sum)?;
                    return (total <= lang_ty::MAX_FLAT_SRET_BYTES).then_some(total);
                }
                None
            }
            _ => None,
        }
    }

    fn lower_par_join(
        &mut self,
        left_expr: TirExprId,
        right_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let (left_ty, right_ty) = self
            .global
            .typed
            .types
            .get(&span)
            .map(|ty| match self.concrete(ty).base_ty() {
                Ty::Tuple(items) => match items.as_slice() {
                    [a, b, ..] => (a.ty.clone(), b.ty.clone()),
                    _ => (Ty::Unknown, Ty::Unknown),
                },
                _ => (Ty::Unknown, Ty::Unknown),
            })
            .unwrap_or((Ty::Unknown, Ty::Unknown));
        let thunk_alloc = if self.alloc_mode == super::AllocMode::Arena {
            super::AllocMode::Stack
        } else {
            self.alloc_mode
        };
        let mut prepare_side = |expr_id: TirExprId,
                                side_ty: &Ty|
         -> Result<(Register, Register, Register, bool, u32)> {
            let node = self.tir().expr(expr_id);
            let side_span = node.span;
            let is_inline = matches!(&node.kind, TirExpr::Closure { params, .. } if params.iter().all(|p| p.is_meta));
            if is_inline {
                let sret_bytes = if thunk_alloc == super::AllocMode::Stack
                    && self.global.supports_stack_flat()
                {
                    self.global
                        .typed
                        .flat_sret_bytes(&self.concrete(side_ty))
                        .or_else(|| self.tir_expr_flat_sret_bytes(expr_id))
                        .and_then(|b| u32::try_from(b).ok())
                        .unwrap_or(0)
                } else {
                    0
                };
                let captures = self.collect_captures_in_spans(std::iter::once(side_span));
                let env = self.scoped_stack_environment(&captures);
                let fn_id = self.global.queue(super::Work::ParThunk {
                    expr: expr_id,
                    captures,
                    types: self.types.clone(),
                    statics: self.statics.clone(),
                    alloc_mode: thunk_alloc,
                    sret_bytes,
                });
                let fn_addr = self.instruction(Instruction::FunctionAddress(fn_id));
                let out_buf = self.instruction(Instruction::StackSretBuf(8 + sret_bytes));
                Ok((fn_addr, env, out_buf, true, sret_bytes))
            } else {
                let closure = self.expr(expr_id)?;
                let zero = self.instruction(Instruction::RawU64(0));
                let fn_addr = self.runtime(RuntimeOp::ClosureAddress, vec![closure, zero]);
                let env = self.runtime(RuntimeOp::ClosureEnvironment, vec![closure]);
                let out_buf = self.instruction(Instruction::StackSretBuf(8));
                Ok((fn_addr, env, out_buf, false, 0))
            }
        };
        let (l_fn, l_env, l_buf, l_thunk, l_sret) = prepare_side(left_expr, &left_ty)?;
        let (r_fn, r_env, r_buf, r_thunk, r_sret) = prepare_side(right_expr, &right_ty)?;
        let mut flags = 0u64;
        if l_sret > 0 {
            flags |= 1;
        }
        if r_sret > 0 {
            flags |= 2;
        }
        if l_thunk {
            flags |= 4;
        }
        if r_thunk {
            flags |= 8;
        }
        let flags_reg = self.instruction(Instruction::RawU64(flags));
        self.runtime(
            RuntimeOp::ParJoin,
            vec![l_fn, l_env, l_buf, r_fn, r_env, r_buf, flags_reg],
        );
        let mut l_val = self.runtime(RuntimeOp::OutBufRead, vec![l_buf]);
        let mut r_val = self.runtime(RuntimeOp::OutBufRead, vec![r_buf]);
        if self.alloc_mode == super::AllocMode::Gc && self.arena_depth == 0 {
            if l_sret > 0 {
                l_val = self.runtime(RuntimeOp::PromoteToGc, vec![l_val]);
            }
            if r_sret > 0 {
                r_val = self.runtime(RuntimeOp::PromoteToGc, vec![r_val]);
            }
        }
        Ok(self.build_tuple_in(vec![l_val, r_val], self.arena_depth > 0))
    }

    fn lower_mutex_create(&mut self, init_expr: TirExprId, span: Span) -> Result<Register> {
        let init_ty = self.tir().expr(init_expr).ty.clone().unwrap_or(Ty::Unknown);
        let payload_bytes = self.flat_payload_sret_bytes(&init_ty);
        let init_val = self.expr(init_expr)?;
        let sz_reg = self.instruction(Instruction::RawU64(u64::from(payload_bytes)));
        let handle = self.runtime(RuntimeOp::MutexNew, vec![init_val, sz_reg]);
        let zero = self.integer("0");
        let is_oom = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: handle,
            right: zero,
        });
        let oom_blk = self.block(0);
        let ok_blk = self.block(0);
        let join = self.block(1);
        self.terminate(Terminator::Branch {
            condition: is_oom,
            yes: oom_blk,
            no: ok_blk,
        });
        self.current = Some(oom_blk);
        let oom_tag = self.tag("OutOfMemory", Vec::new());
        let err_res = self.tag_in("Err", vec![oom_tag], self.arena_depth > 0);
        self.terminate(Terminator::Jump(join, vec![err_res]));
        self.current = Some(ok_blk);
        let ok_res = self.tag_in("Ok", vec![handle], self.arena_depth > 0);
        self.terminate(Terminator::Jump(join, vec![ok_res]));
        self.current = Some(join);
        let _ = span;
        Ok(self.result_param(join))
    }

    fn lower_mutex_with(
        &mut self,
        init_expr: TirExprId,
        body_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let init_ty = self.tir().expr(init_expr).ty.clone().unwrap_or(Ty::Unknown);
        let payload_bytes = self.flat_payload_sret_bytes(&init_ty);
        let init_val = self.expr(init_expr)?;
        let sz_reg = self.instruction(Instruction::RawU64(u64::from(payload_bytes)));
        let handle = self.runtime(RuntimeOp::MutexNew, vec![init_val, sz_reg]);
        let zero = self.integer("0");
        let is_oom = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: handle,
            right: zero,
        });
        let saved_locals = self.locals.clone();
        let names: Vec<_> = saved_locals.keys().copied().collect();
        let oom_blk = self.block(0);
        let ok_blk = self.block(0);
        let join = self.block(names.len() + 1);
        self.terminate(Terminator::Branch {
            condition: is_oom,
            yes: oom_blk,
            no: ok_blk,
        });
        self.current = Some(oom_blk);
        let oom_tag = self.tag("OutOfMemory", Vec::new());
        let err_res = self.tag_in("Err", vec![oom_tag], self.arena_depth > 0);
        self.join_with(join, &names, err_res);

        self.current = Some(ok_blk);
        self.locals = saved_locals;
        self.scopes.push(super::ScopeAction::FreeMutex(handle));
        let body_val = self.invoke_inline_or_closure(body_expr, vec![handle], span)?;
        let _ = self.scopes.pop();
        self.runtime(RuntimeOp::MutexFree, vec![handle]);
        let ok_res = self.tag_in("Ok", vec![body_val], self.arena_depth > 0);
        self.join_with(join, &names, ok_res);

        self.current = Some(join);
        self.locals.clear();
        for (id, param) in names
            .iter()
            .copied()
            .zip(self.params(join).into_iter().skip(1))
        {
            self.locals.insert(id, param);
        }
        self.params(join)
            .first()
            .copied()
            .ok_or_else(|| self.unsupported(span, "Mutex::with result"))
    }

    fn lower_mutex_lock(
        &mut self,
        intr: Intrinsic,
        m_expr: TirExprId,
        body_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let m = self.expr(m_expr)?;
        if intr == Intrinsic::MutexLock {
            let val = self.runtime(RuntimeOp::MutexLock, vec![m]);
            self.scopes.push(super::ScopeAction::UnlockMutex(m));
            let res = self.invoke_inline_or_closure(body_expr, vec![val], span)?;
            let _ = self.scopes.pop();
            self.runtime(RuntimeOp::MutexUnlock, vec![m]);
            return Ok(res);
        }
        let out_val = self.instruction(Instruction::StackSretBuf(8));
        let acquired = self.runtime(RuntimeOp::MutexTryLock, vec![m, out_val]);
        let saved_locals = self.locals.clone();
        let names: Vec<_> = saved_locals.keys().copied().collect();
        let yes_blk = self.block(0);
        let no_blk = self.block(0);
        let join = self.block(names.len() + 1);
        self.terminate(Terminator::Branch {
            condition: acquired,
            yes: yes_blk,
            no: no_blk,
        });
        self.current = Some(yes_blk);
        let val = self.runtime(RuntimeOp::OutBufRead, vec![out_val]);
        self.scopes.push(super::ScopeAction::UnlockMutex(m));
        let body_val = self.invoke_inline_or_closure(body_expr, vec![val], span)?;
        let _ = self.scopes.pop();
        self.runtime(RuntimeOp::MutexUnlock, vec![m]);
        let some_res = self.tag_in("Some", vec![body_val], self.arena_depth > 0);
        self.join_with(join, &names, some_res);

        self.current = Some(no_blk);
        self.locals = saved_locals;
        let none_res = self.tag("None", Vec::new());
        self.join_with(join, &names, none_res);

        self.current = Some(join);
        self.locals.clear();
        for (id, param) in names
            .iter()
            .copied()
            .zip(self.params(join).into_iter().skip(1))
        {
            self.locals.insert(id, param);
        }
        self.params(join)
            .first()
            .copied()
            .ok_or_else(|| self.unsupported(span, "Mutex::try_lock result"))
    }

    fn lower_mutex_get(&mut self, m_expr: TirExprId, span: Span) -> Result<Register> {
        let ret_ty = self
            .global
            .typed
            .types
            .get(&span)
            .cloned()
            .unwrap_or(Ty::Unknown);
        let payload_bytes = self.flat_payload_sret_bytes(&ret_ty);
        let m = self.expr(m_expr)?;
        let val = self.runtime(RuntimeOp::MutexLock, vec![m]);
        let copied = if payload_bytes > 0 {
            let sbuf = self.instruction(Instruction::StackSretBuf(payload_bytes));
            self.runtime(RuntimeOp::SretCopy, vec![sbuf, val])
        } else {
            val
        };
        self.runtime(RuntimeOp::MutexUnlock, vec![m]);
        Ok(copied)
    }

    fn lower_chan_bounded(&mut self, cap_expr: TirExprId, span: Span) -> Result<Register> {
        let elem_ty = self
            .global
            .typed
            .types
            .get(&span)
            .and_then(|ty| {
                let concrete = self.concrete(ty);
                concrete
                    .as_result(&self.global.typed.hir)
                    .and_then(|(ok_ty, _)| match ok_ty.base_ty() {
                        Ty::Tuple(items) => items.first().and_then(|m| match m.ty.base_ty() {
                            Ty::Adt(adt) => adt.arguments.first().and_then(|g| match g {
                                lang_ty::GenericValue::Type(inner) => Some(inner.clone()),
                                _ => None,
                            }),
                            _ => None,
                        }),
                        _ => None,
                    })
            })
            .unwrap_or(Ty::Unknown);
        let elem_bytes = self.flat_payload_sret_bytes(&elem_ty);
        let cap = self.expr(cap_expr)?;
        let sz_reg = self.instruction(Instruction::RawU64(u64::from(elem_bytes)));
        let handle = self.runtime(RuntimeOp::ChanNew, vec![cap, sz_reg]);
        let zero = self.integer("0");
        let is_oom = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: handle,
            right: zero,
        });
        let oom_blk = self.block(0);
        let ok_blk = self.block(0);
        let join = self.block(1);
        self.terminate(Terminator::Branch {
            condition: is_oom,
            yes: oom_blk,
            no: ok_blk,
        });
        self.current = Some(oom_blk);
        let oom_tag = self.tag("OutOfMemory", Vec::new());
        let err_res = self.tag_in("Err", vec![oom_tag], self.arena_depth > 0);
        self.terminate(Terminator::Jump(join, vec![err_res]));
        self.current = Some(ok_blk);
        let pair = self.build_tuple_in(vec![handle, handle], self.arena_depth > 0);
        let ok_res = self.tag_in("Ok", vec![pair], self.arena_depth > 0);
        self.terminate(Terminator::Jump(join, vec![ok_res]));
        self.current = Some(join);
        Ok(self.result_param(join))
    }

    fn lower_chan_send(
        &mut self,
        intr: Intrinsic,
        tx_expr: TirExprId,
        val_expr: TirExprId,
        args: &[TirArg],
        _span: Span,
    ) -> Result<Register> {
        let tx = self.expr(tx_expr)?;
        let val = self.expr(val_expr)?;
        self.disarm_consumed_args(args);
        let is_try = matches!(intr, Intrinsic::ChanTrySend | Intrinsic::ChanTrySendNew);
        let is_new = matches!(intr, Intrinsic::ChanSendNew | Intrinsic::ChanTrySendNew);
        let flags = u64::from(is_try) | (u64::from(is_new) << 1);
        let flags_reg = self.instruction(Instruction::RawU64(flags));
        let st = self.runtime(RuntimeOp::ChanSend, vec![tx, val, flags_reg]);
        let zero = self.integer("0");
        let is_ok = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: st,
            right: zero,
        });
        let ok_blk = self.block(0);
        let fail_blk = self.block(0);
        let join = self.block(1);
        self.terminate(Terminator::Branch {
            condition: is_ok,
            yes: ok_blk,
            no: fail_blk,
        });
        self.current = Some(ok_blk);
        let unit = self.unit();
        let ok_res = self.tag_in("Ok", vec![unit], self.arena_depth > 0);
        self.terminate(Terminator::Jump(join, vec![ok_res]));

        self.current = Some(fail_blk);
        if is_try {
            let one = self.integer("1");
            let is_full = self.instruction(Instruction::IntBinOp {
                op: crate::IntBinOp::Eq,
                left: st,
                right: one,
            });
            let full_blk = self.block(0);
            let closed_blk = self.block(0);
            self.terminate(Terminator::Branch {
                condition: is_full,
                yes: full_blk,
                no: closed_blk,
            });
            self.current = Some(full_blk);
            let full_tag = self.tag_in("Full", vec![val], self.arena_depth > 0);
            let err_full = self.tag_in("Err", vec![full_tag], self.arena_depth > 0);
            self.terminate(Terminator::Jump(join, vec![err_full]));

            self.current = Some(closed_blk);
            let closed_tag = self.tag_in("Closed", vec![val], self.arena_depth > 0);
            let err_closed = self.tag_in("Err", vec![closed_tag], self.arena_depth > 0);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        } else {
            let closed_tag = self.tag_in("Closed", vec![val], self.arena_depth > 0);
            let err_closed = self.tag_in("Err", vec![closed_tag], self.arena_depth > 0);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        }
        self.current = Some(join);
        Ok(self.result_param(join))
    }

    fn lower_conc_chan_send(
        &mut self,
        intr: Intrinsic,
        tx_expr: TirExprId,
        val_expr: TirExprId,
        args: &[TirArg],
    ) -> Result<Register> {
        let tx = self.expr(tx_expr)?;
        let val = self.expr(val_expr)?;
        self.disarm_consumed_args(args);
        let is_try = matches!(
            intr,
            Intrinsic::ConcChanTrySend | Intrinsic::ConcChanTrySendNew
        );
        let is_new = matches!(
            intr,
            Intrinsic::ConcChanSendNew | Intrinsic::ConcChanTrySendNew
        );
        let flags_reg = self.instruction(Instruction::RawU64(u64::from(is_new)));
        let op = if is_try {
            RuntimeOp::ConcChanTrySend
        } else {
            RuntimeOp::ConcChanSend
        };
        let st = self.runtime(op, vec![tx, val, flags_reg]);
        let zero = self.integer("0");
        let is_ok = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: st,
            right: zero,
        });
        let ok_blk = self.block(0);
        let fail_blk = self.block(0);
        let join = self.block(1);
        self.terminate(Terminator::Branch {
            condition: is_ok,
            yes: ok_blk,
            no: fail_blk,
        });
        self.current = Some(ok_blk);
        let unit = self.unit();
        let ok_res = self.tag("Ok", vec![unit]);
        self.terminate(Terminator::Jump(join, vec![ok_res]));

        self.current = Some(fail_blk);
        if is_try {
            let one = self.integer("1");
            let is_full = self.instruction(Instruction::IntBinOp {
                op: crate::IntBinOp::Eq,
                left: st,
                right: one,
            });
            let full_blk = self.block(0);
            let closed_blk = self.block(0);
            self.terminate(Terminator::Branch {
                condition: is_full,
                yes: full_blk,
                no: closed_blk,
            });
            self.current = Some(full_blk);
            let full_tag = self.tag("Full", vec![val]);
            let err_full = self.tag("Err", vec![full_tag]);
            self.terminate(Terminator::Jump(join, vec![err_full]));

            self.current = Some(closed_blk);
            let closed_tag = self.tag("Closed", vec![val]);
            let err_closed = self.tag("Err", vec![closed_tag]);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        } else {
            let closed_tag = self.tag("Closed", vec![val]);
            let err_closed = self.tag("Err", vec![closed_tag]);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        }
        self.current = Some(join);
        Ok(self.result_param(join))
    }

    fn lower_conc_chan_recv(&mut self, intr: Intrinsic, rx_expr: TirExprId) -> Result<Register> {
        let rx = self.expr(rx_expr)?;
        let out_buf = self.instruction(Instruction::StackSretBuf(8));
        let is_try = intr == Intrinsic::ConcChanTryRecv;
        let is_new = intr == Intrinsic::ConcChanRecvNew;
        let st = if is_try {
            self.runtime(RuntimeOp::ConcChanTryRecv, vec![rx, out_buf])
        } else {
            let flags_reg = self.instruction(Instruction::RawU64(u64::from(is_new)));
            self.runtime(RuntimeOp::ConcChanRecv, vec![rx, out_buf, flags_reg])
        };
        let zero = self.integer("0");
        let is_ok = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: st,
            right: zero,
        });
        let ok_blk = self.block(0);
        let fail_blk = self.block(0);
        let join = self.block(1);
        self.terminate(Terminator::Branch {
            condition: is_ok,
            yes: ok_blk,
            no: fail_blk,
        });
        self.current = Some(ok_blk);
        let val = self.runtime(RuntimeOp::OutBufRead, vec![out_buf]);
        let ok_res = self.tag("Ok", vec![val]);
        self.terminate(Terminator::Jump(join, vec![ok_res]));

        self.current = Some(fail_blk);
        if is_try {
            let one = self.integer("1");
            let is_empty = self.instruction(Instruction::IntBinOp {
                op: crate::IntBinOp::Eq,
                left: st,
                right: one,
            });
            let empty_blk = self.block(0);
            let closed_blk = self.block(0);
            self.terminate(Terminator::Branch {
                condition: is_empty,
                yes: empty_blk,
                no: closed_blk,
            });
            self.current = Some(empty_blk);
            let empty_tag = self.tag("Empty", Vec::new());
            let err_empty = self.tag("Err", vec![empty_tag]);
            self.terminate(Terminator::Jump(join, vec![err_empty]));

            self.current = Some(closed_blk);
            let closed_tag = self.tag("Closed", Vec::new());
            let err_closed = self.tag("Err", vec![closed_tag]);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        } else {
            let closed_tag = self.tag("Closed", Vec::new());
            let err_closed = self.tag("Err", vec![closed_tag]);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        }
        self.current = Some(join);
        Ok(self.result_param(join))
    }

    fn lower_chan_recv(
        &mut self,
        intr: Intrinsic,
        rx_expr: TirExprId,
        span: Span,
    ) -> Result<Register> {
        let elem_ty = self
            .global
            .typed
            .types
            .get(&span)
            .and_then(|ty| {
                let concrete = self.concrete(ty);
                concrete
                    .as_result(&self.global.typed.hir)
                    .map(|(ok_ty, _)| ok_ty.clone())
            })
            .unwrap_or(Ty::Unknown);
        let elem_bytes = self.flat_payload_sret_bytes(&elem_ty);
        let rx = self.expr(rx_expr)?;
        let out_buf = self.instruction(Instruction::StackSretBuf(8 + elem_bytes));
        let is_try = intr == Intrinsic::ChanTryRecv;
        let is_new = intr == Intrinsic::ChanRecvNew;
        let flags = u64::from(is_try) | (u64::from(is_new) << 1);
        let flags_reg = self.instruction(Instruction::RawU64(flags));
        let st = self.runtime(RuntimeOp::ChanRecv, vec![rx, out_buf, flags_reg]);
        let zero = self.integer("0");
        let is_ok = self.instruction(Instruction::IntBinOp {
            op: crate::IntBinOp::Eq,
            left: st,
            right: zero,
        });
        let ok_blk = self.block(0);
        let fail_blk = self.block(0);
        let join = self.block(1);
        self.terminate(Terminator::Branch {
            condition: is_ok,
            yes: ok_blk,
            no: fail_blk,
        });
        self.current = Some(ok_blk);
        let val = self.runtime(RuntimeOp::OutBufRead, vec![out_buf]);
        let ok_res = self.tag_in("Ok", vec![val], self.arena_depth > 0);
        self.terminate(Terminator::Jump(join, vec![ok_res]));

        self.current = Some(fail_blk);
        if is_try {
            let one = self.integer("1");
            let is_empty = self.instruction(Instruction::IntBinOp {
                op: crate::IntBinOp::Eq,
                left: st,
                right: one,
            });
            let empty_blk = self.block(0);
            let closed_blk = self.block(0);
            self.terminate(Terminator::Branch {
                condition: is_empty,
                yes: empty_blk,
                no: closed_blk,
            });
            self.current = Some(empty_blk);
            let empty_tag = self.tag("Empty", Vec::new());
            let err_empty = self.tag_in("Err", vec![empty_tag], self.arena_depth > 0);
            self.terminate(Terminator::Jump(join, vec![err_empty]));

            self.current = Some(closed_blk);
            let closed_tag = self.tag("Closed", Vec::new());
            let err_closed = self.tag_in("Err", vec![closed_tag], self.arena_depth > 0);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        } else {
            let closed_tag = self.tag("Closed", Vec::new());
            let err_closed = self.tag_in("Err", vec![closed_tag], self.arena_depth > 0);
            self.terminate(Terminator::Jump(join, vec![err_closed]));
        }
        self.current = Some(join);
        Ok(self.result_param(join))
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

    pub(super) fn is_float_intrinsic(intr: Intrinsic) -> bool {
        lang_hir::primitive_spec_by_intrinsic(intr)
            .is_some_and(|spec| spec.mir_flags.contains(lang_hir::MirIntrinsicFlags::FLOAT))
    }

    pub(super) fn emit_float_intrinsic(
        &mut self,
        intr: Intrinsic,
        is_f32: bool,
        values: &[Register],
    ) -> Register {
        match (intr, values) {
            (Intrinsic::NumericToFloat, [x]) => {
                if is_f32 {
                    let res = self.instruction(Instruction::IntToF32(*x));
                    self.instruction(Instruction::BoxF32(res))
                } else {
                    let res = self.instruction(Instruction::IntToF64(*x));
                    self.instruction(Instruction::BoxF64(res))
                }
            }
            (Intrinsic::NumericParseFloat, [x]) => {
                let op = if is_f32 {
                    RuntimeOp::ParseF32
                } else {
                    RuntimeOp::ParseF64
                };
                self.runtime(op, vec![*x])
            }
            (Intrinsic::NumericTrunc, [x]) => {
                let val = if is_f32 {
                    let raw = self.instruction(Instruction::UnboxF32(*x));
                    let widened = self.instruction(Instruction::F32ToF64(raw));
                    self.instruction(Instruction::BoxF64(widened))
                } else {
                    *x
                };
                self.runtime(RuntimeOp::Trunc, vec![val])
            }
            (Intrinsic::NumericF32ToF64, [x]) => {
                let raw = self.instruction(Instruction::UnboxF32(*x));
                let widened = self.instruction(Instruction::F32ToF64(raw));
                self.instruction(Instruction::BoxF64(widened))
            }
            (Intrinsic::NumericF64ToF32, [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let narrowed = self.instruction(Instruction::F64ToF32(raw));
                self.instruction(Instruction::BoxF32(narrowed))
            }
            (Intrinsic::NumericF32ToBits, [x]) => {
                let raw = self.instruction(Instruction::UnboxF32(*x));
                let bits = self.instruction(Instruction::BitcastF32ToU32(raw));
                self.instruction(Instruction::U64ToSmallInt(bits))
            }
            (Intrinsic::NumericF32FromBits, [x]) => {
                let bits = self.instruction(Instruction::UnboxU64(*x));
                let raw = self.instruction(Instruction::BitcastU32ToF32(bits));
                self.instruction(Instruction::BoxF32(raw))
            }
            (Intrinsic::NumericF64ToBits, [x]) => {
                let raw = self.instruction(Instruction::UnboxF64(*x));
                let bits = self.instruction(Instruction::BitcastF64ToU64(raw));
                self.instruction(Instruction::BoxU64(bits))
            }
            (Intrinsic::NumericF64FromBits, [x]) => {
                let bits = self.instruction(Instruction::UnboxU64(*x));
                let raw = self.instruction(Instruction::BitcastU64ToF64(bits));
                self.instruction(Instruction::BoxF64(raw))
            }
            (
                Intrinsic::MathSqrt
                | Intrinsic::MathFloor
                | Intrinsic::MathCeil
                | Intrinsic::MathTrunc,
                [x],
            ) => {
                let op = match intr {
                    Intrinsic::MathSqrt => FloatUnaryOp::Sqrt,
                    Intrinsic::MathFloor => FloatUnaryOp::Floor,
                    Intrinsic::MathCeil => FloatUnaryOp::Ceil,
                    _ => FloatUnaryOp::Trunc,
                };
                if is_f32 {
                    let raw = self.instruction(Instruction::UnboxF32(*x));
                    let res = self.instruction(Instruction::F32UnaryOp { op, value: raw });
                    self.instruction(Instruction::BoxF32(res))
                } else {
                    let raw = self.instruction(Instruction::UnboxF64(*x));
                    let res = self.instruction(Instruction::FloatUnaryOp { op, value: raw });
                    self.instruction(Instruction::BoxF64(res))
                }
            }
            (
                Intrinsic::MathRound
                | Intrinsic::MathExp
                | Intrinsic::MathLn
                | Intrinsic::MathSin
                | Intrinsic::MathCos
                | Intrinsic::MathTan,
                [x],
            ) => {
                if is_f32 {
                    let raw_op = match intr {
                        Intrinsic::MathRound => RuntimeOp::MathRoundF32Raw,
                        Intrinsic::MathExp => RuntimeOp::MathExpF32Raw,
                        Intrinsic::MathLn => RuntimeOp::MathLnF32Raw,
                        Intrinsic::MathSin => RuntimeOp::MathSinF32Raw,
                        Intrinsic::MathCos => RuntimeOp::MathCosF32Raw,
                        _ => RuntimeOp::MathTanF32Raw,
                    };
                    let raw = self.instruction(Instruction::UnboxF32(*x));
                    let res = self.runtime(raw_op, vec![raw]);
                    self.instruction(Instruction::BoxF32(res))
                } else {
                    let raw_op = match intr {
                        Intrinsic::MathRound => RuntimeOp::MathRoundRaw,
                        Intrinsic::MathExp => RuntimeOp::MathExpRaw,
                        Intrinsic::MathLn => RuntimeOp::MathLnRaw,
                        Intrinsic::MathSin => RuntimeOp::MathSinRaw,
                        Intrinsic::MathCos => RuntimeOp::MathCosRaw,
                        _ => RuntimeOp::MathTanRaw,
                    };
                    let raw = self.instruction(Instruction::UnboxF64(*x));
                    let res = self.runtime(raw_op, vec![raw]);
                    self.instruction(Instruction::BoxF64(res))
                }
            }
            (Intrinsic::MathPow | Intrinsic::MathAtan2, [a, b]) => {
                if is_f32 {
                    let raw_op = if intr == Intrinsic::MathPow {
                        RuntimeOp::MathPowF32Raw
                    } else {
                        RuntimeOp::MathAtan2F32Raw
                    };
                    let ra = self.instruction(Instruction::UnboxF32(*a));
                    let rb = self.instruction(Instruction::UnboxF32(*b));
                    let res = self.runtime(raw_op, vec![ra, rb]);
                    self.instruction(Instruction::BoxF32(res))
                } else {
                    let raw_op = if intr == Intrinsic::MathPow {
                        RuntimeOp::MathPowRaw
                    } else {
                        RuntimeOp::MathAtan2Raw
                    };
                    let ra = self.instruction(Instruction::UnboxF64(*a));
                    let rb = self.instruction(Instruction::UnboxF64(*b));
                    let res = self.runtime(raw_op, vec![ra, rb]);
                    self.instruction(Instruction::BoxF64(res))
                }
            }
            _ => lang_source::ice!("unexpected float intrinsic arity: {intr:?}"),
        }
    }
}
