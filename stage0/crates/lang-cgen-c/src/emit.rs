//! MIR-to-C11 translation for zero-GC Ril programs.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use lang_abi::ops::RuntimeOp;
use lang_mir::{
    BitUnaryOp, BlockId, FloatBinOp, FloatCmpOp, FloatUnaryOp, Function, Instruction, IntBinOp,
    IntUnaryOp, MirTy, Program, Register, ScalarAbi, StackArrayElem, Target, Terminator, WrapBinOp,
};
use lang_source::diag::Diagnostic;

use crate::{CEmitOptions, ffi, header};

fn c_reg_type(ty: MirTy) -> &'static str {
    match ty {
        MirTy::RawF64 => "double",
        MirTy::RawF32 => "float",
        MirTy::IntU32 => "uint32_t",
        MirTy::IntI32 => "int32_t",
        _ => "uint64_t",
    }
}

fn c_reg_zero(ty: MirTy) -> &'static str {
    match ty {
        MirTy::RawF64 => "0.0",
        MirTy::RawF32 => "0.0f",
        MirTy::IntU32 => "0u",
        MirTy::IntI32 => "0",
        _ => "0",
    }
}

fn c_abi_type(abi: ScalarAbi) -> &'static str {
    if abi.is_f64() {
        return "double";
    }
    match abi {
        ScalarAbi::IntU32 => "uint32_t",
        ScalarAbi::IntI32 => "int32_t",
        _ => "uint64_t",
    }
}

fn c_fn_proto(func: &Function) -> String {
    let ret = c_abi_type(func.ret_abi);
    let mut s = format!(
        "static {ret} {}(RilCoreRuntime *rt, uint64_t env",
        func.symbol
    );
    for i in 0..func.arity {
        let pty = c_abi_type(func.param_abi.get(i).copied().unwrap_or(ScalarAbi::Value));
        let _ = write!(s, ", {pty} arg_{i}");
    }
    s.push(')');
    s
}

fn runtime_op_c_name(op: RuntimeOp) -> Result<&'static str, Diagnostic> {
    Ok(match op {
        RuntimeOp::CleanupEnter => "ril_cleanup_enter",
        RuntimeOp::CleanupLeave => "ril_cleanup_leave",
        RuntimeOp::Len => "ril_len",
        RuntimeOp::Append => "ril_append",
        RuntimeOp::F64ArrayPush => "ril_f64_array_push",
        RuntimeOp::ArrayGet => "ril_array_get",
        RuntimeOp::ArrayGetProved => "ril_array_get_proved",
        RuntimeOp::ArraySet => "ril_array_set",
        RuntimeOp::ArraySetProved => "ril_array_set_proved",
        RuntimeOp::F64ArrayGet => "ril_f64_array_get",
        RuntimeOp::F64ArrayGetProved => "ril_f64_array_get_proved",
        RuntimeOp::F64ArraySet => "ril_f64_array_set",
        RuntimeOp::F64ArraySetProved => "ril_f64_array_set_proved",
        RuntimeOp::Raw64ArrayPush => "ril_raw64_array_push",
        RuntimeOp::Raw64ArrayGet => "ril_raw64_array_get",
        RuntimeOp::Raw64ArrayGetProved => "ril_raw64_array_get_proved",
        RuntimeOp::Raw64ArraySet => "ril_raw64_array_set",
        RuntimeOp::Raw64ArraySetProved => "ril_raw64_array_set_proved",
        RuntimeOp::ArraySwap => "ril_array_swap",
        RuntimeOp::ArrayTruncate => "ril_array_truncate",
        RuntimeOp::ArrayReverse => "ril_array_reverse",
        RuntimeOp::ArraySort => "ril_array_sort",
        RuntimeOp::RecordGet => "ril_record_get",
        RuntimeOp::RecordSet => "ril_record_set",
        RuntimeOp::RecordGetF64 => "ril_record_get_f64",
        RuntimeOp::RecordSetF64 => "ril_record_set_f64",
        RuntimeOp::Load => "ril_load",
        RuntimeOp::Store => "ril_store",
        RuntimeOp::IsTagId => "ril_is_tag_id",
        RuntimeOp::ArenaScopeEnter => "ril_arena_scope_enter",
        RuntimeOp::ArenaFixedEnter => "ril_arena_fixed_enter",
        RuntimeOp::ArenaScopedEnter => "ril_arena_scoped_enter",
        RuntimeOp::ArenaScopeExit => "ril_arena_scope_exit",
        RuntimeOp::ArenaScopeAbort => "ril_arena_scope_abort",
        RuntimeOp::ArenaCurrent => "ril_arena_current",
        RuntimeOp::ArenaInRegionEnter => "ril_arena_in_region_enter",
        RuntimeOp::ArenaInRegionExit => "ril_arena_in_region_exit",
        RuntimeOp::ArenaTakeOom => "ril_arena_take_oom",
        RuntimeOp::ArenaArrayNew => "ril_arena_array_new",
        RuntimeOp::ArenaArrayWithCapacity => "ril_arena_array_with_capacity",
        RuntimeOp::ArenaF64ArrayNew => "ril_arena_f64_array_new",
        RuntimeOp::ArenaF64ArrayWithCapacity => "ril_arena_f64_array_with_capacity",
        RuntimeOp::ArenaRaw64ArrayNew => "ril_arena_raw64_array_new",
        RuntimeOp::ArenaRaw64ArrayWithCapacity => "ril_arena_raw64_array_with_capacity",
        RuntimeOp::ArenaRecordNew => "ril_arena_record_new",
        RuntimeOp::ArenaTupleNew => "ril_arena_tuple_new",
        RuntimeOp::ArenaTagNew => "ril_arena_tag_new",
        RuntimeOp::ArenaBoxF64 => "ril_arena_box_f64",
        RuntimeOp::SretCopy => "ril_sret_copy",
        RuntimeOp::OutBufRead => "ril_out_buf_read",
        RuntimeOp::ArraySplitView => "ril_array_split_view",
        RuntimeOp::ArraySplitCommit => "ril_array_split_commit",
        RuntimeOp::SliceViewFromBytes => "ril_slice_view_from_bytes",
        RuntimeOp::SliceViewFromSysBuf => "ril_slice_view_from_sys_buf",
        RuntimeOp::SyncFence => "ril_sync_fence",
        RuntimeOp::AtomicInitStack8 => "ril_atomic_init_stack_8",
        RuntimeOp::AtomicInitStack32 => "ril_atomic_init_stack_32",
        RuntimeOp::AtomicInitStack64 => "ril_atomic_init_stack_64",
        RuntimeOp::AtomicAlloc8 => "ril_atomic_alloc_8",
        RuntimeOp::AtomicAlloc32 => "ril_atomic_alloc_32",
        RuntimeOp::AtomicAlloc64 => "ril_atomic_alloc_64",
        RuntimeOp::AtomicFree => "ril_atomic_free",
        RuntimeOp::AtomicLoad8 => "ril_atomic_load_8",
        RuntimeOp::AtomicLoad32 => "ril_atomic_load_32",
        RuntimeOp::AtomicLoad64 => "ril_atomic_load_64",
        RuntimeOp::AtomicStore8 => "ril_atomic_store_8",
        RuntimeOp::AtomicStore32 => "ril_atomic_store_32",
        RuntimeOp::AtomicStore64 => "ril_atomic_store_64",
        RuntimeOp::AtomicSwap8 => "ril_atomic_swap_8",
        RuntimeOp::AtomicSwap32 => "ril_atomic_swap_32",
        RuntimeOp::AtomicSwap64 => "ril_atomic_swap_64",
        RuntimeOp::AtomicFetchAdd8 => "ril_atomic_fetch_add_8",
        RuntimeOp::AtomicFetchAdd32 => "ril_atomic_fetch_add_32",
        RuntimeOp::AtomicFetchAdd64 => "ril_atomic_fetch_add_64",
        RuntimeOp::AtomicFetchSub8 => "ril_atomic_fetch_sub_8",
        RuntimeOp::AtomicFetchSub32 => "ril_atomic_fetch_sub_32",
        RuntimeOp::AtomicFetchSub64 => "ril_atomic_fetch_sub_64",
        RuntimeOp::AtomicCas8 => "ril_atomic_cas_8",
        RuntimeOp::AtomicCas32 => "ril_atomic_cas_32",
        RuntimeOp::AtomicCas64 => "ril_atomic_cas_64",
        RuntimeOp::AtomicFence => "ril_atomic_fence",
        RuntimeOp::SysMmioReadU8 => "ril_sys_mmio_read_u8",
        RuntimeOp::SysMmioWriteU8 => "ril_sys_mmio_write_u8",
        RuntimeOp::SysMmioReadU16 => "ril_sys_mmio_read_u16",
        RuntimeOp::SysMmioWriteU16 => "ril_sys_mmio_write_u16",
        RuntimeOp::SysMmioReadU32 => "ril_sys_mmio_read_u32",
        RuntimeOp::SysMmioWriteU32 => "ril_sys_mmio_write_u32",
        RuntimeOp::StaticIrqEnter => "ril_static_irq_enter",
        RuntimeOp::StaticIrqExit => "ril_static_irq_exit",
        RuntimeOp::StaticCriticalAddr => "ril_static_critical_addr",
        RuntimeOp::StaticCriticalGet => "ril_static_critical_get",
        RuntimeOp::StaticCriticalSet => "ril_static_critical_set",
        RuntimeOp::StaticRingPush => "ril_static_ring_push",
        RuntimeOp::StaticRingPop => "ril_static_ring_pop",
        RuntimeOp::StaticRingLen => "ril_static_ring_len",
        RuntimeOp::ParAvailable => "ril_par_available",
        RuntimeOp::ParJoin => "ril_par_join",
        RuntimeOp::MutexNew => "ril_mutex_new",
        RuntimeOp::MutexLock => "ril_mutex_lock",
        RuntimeOp::MutexTryLock => "ril_mutex_try_lock",
        RuntimeOp::MutexUnlock => "ril_mutex_unlock",
        RuntimeOp::MutexSet => "ril_mutex_set",
        RuntimeOp::MutexFree => "ril_mutex_free",
        RuntimeOp::ChanNew => "ril_chan_new",
        RuntimeOp::ChanSend => "ril_chan_send",
        RuntimeOp::ChanRecv => "ril_chan_recv",
        RuntimeOp::ChanCloseTx => "ril_chan_close_tx",
        RuntimeOp::ChanCloseRx => "ril_chan_close_rx",
        RuntimeOp::AioSubmitRead => "ril_aio_submit_read",
        RuntimeOp::AioSubmitWrite => "ril_aio_submit_write",
        RuntimeOp::AioWait => "ril_aio_wait",
        RuntimeOp::AioFinish => "ril_aio_finish",
        RuntimeOp::AioCancel => "ril_aio_cancel",
        RuntimeOp::Print => "ril_print",
        RuntimeOp::Eprint => "ril_eprint",
        RuntimeOp::StrStartsWith => "ril_str_starts_with",
        RuntimeOp::BytesEq => "ril_bytes_eq",
        RuntimeOp::BytesCmp => "ril_bytes_cmp",
        RuntimeOp::StrEndsWith => "ril_str_ends_with",
        RuntimeOp::StrContains => "ril_str_contains",
        RuntimeOp::StrAt => "ril_str_at",
        RuntimeOp::StrIndexOfRaw => "ril_str_index_of_raw",
        RuntimeOp::StrLastIndexOfRaw => "ril_str_last_index_of_raw",
        RuntimeOp::ParseF64Raw => "ril_parse_f64_raw",
        RuntimeOp::ParseF32Raw => "ril_parse_f32_raw",
        RuntimeOp::F64RemRaw => "ril_f64_rem_raw",
        RuntimeOp::F32RemRaw => "ril_f32_rem_raw",
        RuntimeOp::ToF32Raw => "ril_to_f32_raw",
        RuntimeOp::ToF32 => "ril_to_f32",
        RuntimeOp::MathRoundRaw => "ril_math_round_raw",
        RuntimeOp::MathPowRaw => "ril_math_pow_raw",
        RuntimeOp::MathExpRaw => "ril_math_exp_raw",
        RuntimeOp::MathLnRaw => "ril_math_ln_raw",
        RuntimeOp::MathSinRaw => "ril_math_sin_raw",
        RuntimeOp::MathCosRaw => "ril_math_cos_raw",
        RuntimeOp::MathTanRaw => "ril_math_tan_raw",
        RuntimeOp::MathAtan2Raw => "ril_math_atan2_raw",
        RuntimeOp::MathAsinRaw => "ril_math_asin_raw",
        RuntimeOp::MathAcosRaw => "ril_math_acos_raw",
        RuntimeOp::MathAtanRaw => "ril_math_atan_raw",
        RuntimeOp::MathLog2Raw => "ril_math_log2_raw",
        RuntimeOp::MathLog10Raw => "ril_math_log10_raw",
        RuntimeOp::MathHypotRaw => "ril_math_hypot_raw",
        RuntimeOp::MathSinhRaw => "ril_math_sinh_raw",
        RuntimeOp::MathCoshRaw => "ril_math_cosh_raw",
        RuntimeOp::MathTanhRaw => "ril_math_tanh_raw",
        RuntimeOp::MathFmaRaw => "ril_math_fma_raw",
        RuntimeOp::MathRoundF32Raw => "ril_math_round_f32_raw",
        RuntimeOp::MathPowF32Raw => "ril_math_pow_f32_raw",
        RuntimeOp::MathExpF32Raw => "ril_math_exp_f32_raw",
        RuntimeOp::MathLnF32Raw => "ril_math_ln_f32_raw",
        RuntimeOp::MathSinF32Raw => "ril_math_sin_f32_raw",
        RuntimeOp::MathCosF32Raw => "ril_math_cos_f32_raw",
        RuntimeOp::MathTanF32Raw => "ril_math_tan_f32_raw",
        RuntimeOp::MathAtan2F32Raw => "ril_math_atan2_f32_raw",
        RuntimeOp::MathAsinF32Raw => "ril_math_asin_f32_raw",
        RuntimeOp::MathAcosF32Raw => "ril_math_acos_f32_raw",
        RuntimeOp::MathAtanF32Raw => "ril_math_atan_f32_raw",
        RuntimeOp::MathLog2F32Raw => "ril_math_log2_f32_raw",
        RuntimeOp::MathLog10F32Raw => "ril_math_log10_f32_raw",
        RuntimeOp::MathHypotF32Raw => "ril_math_hypot_f32_raw",
        RuntimeOp::MathSinhF32Raw => "ril_math_sinh_f32_raw",
        RuntimeOp::MathCoshF32Raw => "ril_math_cosh_f32_raw",
        RuntimeOp::MathTanhF32Raw => "ril_math_tanh_f32_raw",
        RuntimeOp::MathFmaF32Raw => "ril_math_fma_f32_raw",
        RuntimeOp::SysStrCopyBytes => "ril_sys_str_copy_bytes",
        RuntimeOp::BytesCopySlice => "ril_bytes_copy_slice",
        RuntimeOp::SysFormatF64 => "ril_sys_format_f64",
        RuntimeOp::SysFormatF32 => "ril_sys_format_f32",
        RuntimeOp::SysBufAlloc => "ril_sys_buf_alloc",
        RuntimeOp::SysBufAllocF64 => "ril_sys_buf_alloc_f64",
        RuntimeOp::SysBufFree => "ril_sys_buf_free",
        RuntimeOp::SysBufLen => "ril_sys_buf_len",
        RuntimeOp::SysBufGet => "ril_sys_buf_get",
        RuntimeOp::SysBufSet => "ril_sys_buf_set",
        RuntimeOp::SysBufGetF64 => "ril_sys_buf_get_f64",
        RuntimeOp::SysBufSetF64 => "ril_sys_buf_set_f64",
        RuntimeOp::SysBufGetWord => "ril_sys_buf_get_word",
        RuntimeOp::SysBufGetWordF64 => "ril_sys_buf_get_word_f64",
        RuntimeOp::SysBufSetWord => "ril_sys_buf_set_word",
        RuntimeOp::SysBufFill => "ril_sys_buf_fill",
        RuntimeOp::SysBufFillF64 => "ril_sys_buf_fill_f64",
        RuntimeOp::SysBufCopyFrom => "ril_sys_buf_copy_from",
        RuntimeOp::SysBufCopyWithin => "ril_sys_buf_copy_within",
        RuntimeOp::SysBufEqual => "ril_sys_buf_equal",
        RuntimeOp::SysBufResize => "ril_sys_buf_resize",
        RuntimeOp::SysBufResizeF64 => "ril_sys_buf_resize_f64",
        RuntimeOp::SysBufSplitView => "ril_sys_buf_split_view",
        RuntimeOp::SysBufSplitCommit => "ril_sys_buf_split_commit",
        RuntimeOp::SysArenaNew => "ril_sys_arena_new",
        RuntimeOp::SysArenaUsed => "ril_sys_arena_used",
        RuntimeOp::SysArenaCap => "ril_sys_arena_cap",
        RuntimeOp::SysArenaFree => "ril_sys_arena_free",
        RuntimeOp::SysWriteBuf => "ril_sys_write_buf",
        RuntimeOp::SysReadBuf => "ril_sys_read_buf",
        RuntimeOp::SysFdOpen => "ril_sys_fd_open",
        RuntimeOp::SysFdClose => "ril_sys_fd_close",
        RuntimeOp::SysFdPoll => "ril_sys_fd_poll",
        RuntimeOp::SysFdSetNonblocking => "ril_sys_fd_set_nonblocking",
        RuntimeOp::SysFdPollMany => "ril_sys_fd_poll_many",
        RuntimeOp::SysFdIoctl => "ril_sys_fd_ioctl",
        RuntimeOp::SysFdSync => "ril_sys_fd_sync",
        RuntimeOp::SysFdDatasync => "ril_sys_fd_datasync",
        RuntimeOp::SysFdIoctlBytes => "ril_sys_fd_ioctl_bytes",
        RuntimeOp::SysFdSeek => "ril_sys_fd_seek",
        RuntimeOp::SysFdReadAt => "ril_sys_fd_read_at",
        RuntimeOp::SysFdWriteAt => "ril_sys_fd_write_at",
        RuntimeOp::SysFdTruncate => "ril_sys_fd_truncate",
        RuntimeOp::SysFdSize => "ril_sys_fd_size",
        RuntimeOp::SysMmapFd => "ril_sys_mmap_fd",
        RuntimeOp::SysMunmap => "ril_sys_munmap",
        RuntimeOp::SysMmapLen => "ril_sys_mmap_len",
        RuntimeOp::SysMmapReadInto => "ril_sys_mmap_read_into",
        RuntimeOp::SysMmapWriteFrom => "ril_sys_mmap_write_from",
        RuntimeOp::SysRandomFill => "ril_sys_random_fill",
        RuntimeOp::SysClzU32 => "ril_sys_clz_u32",
        RuntimeOp::SysCtzU32 => "ril_sys_ctz_u32",
        RuntimeOp::SysPopcountU32 => "ril_sys_popcount_u32",
        RuntimeOp::SysExit => "ril_sys_exit",
        RuntimeOp::TimeNowMs => "ril_time_now_ms",
        RuntimeOp::TimeNowNs => "ril_time_now_ns",
        RuntimeOp::TimeUnixMs => "ril_time_unix_ms",
        RuntimeOp::TimeUnixNs => "ril_time_unix_ns",
        RuntimeOp::TimeLocalOffsetSec => "ril_time_local_offset_sec",
        RuntimeOp::TimeSleepMs => "ril_time_sleep_ms",
        RuntimeOp::FfiSameHandle => "ril_ffi_same_handle",
        RuntimeOp::TestIndex => "ril_test_index",
        RuntimeOp::Panic => "ril_panic",
        _ => {
            return Err(Diagnostic::unsupported(format!(
                "unsupported runtime op `{op:?}` in C11 backend"
            )));
        }
    })
}

fn emit_bytes_array(out: &mut String, name: &str, bytes: &[u8], is_str: bool) {
    let _ = write!(out, "static const uint8_t {name}_data[] = {{");
    if bytes.is_empty() {
        out.push('0');
    } else {
        for (i, b) in bytes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "{b}u");
        }
    }
    let _ = writeln!(out, "}};");
    let (kind, aux) = if is_str {
        let sc = std::str::from_utf8(bytes).map_or(0u32, |s| {
            u32::try_from(s.chars().count()).unwrap_or(u32::MAX)
        });
        ("RIL_KIND_STATIC_STR", sc)
    } else {
        ("RIL_KIND_STATIC_BYTES", 0u32)
    };
    let _ = writeln!(
        out,
        "static const RilStaticBytes {name} = {{ {{ NULL, {kind}, RIL_FLAG_UNMANAGED, 0u, {aux}u }}, {name}_data, {}u }};",
        bytes.len()
    );
}

fn format_i32_literal(n: i32) -> String {
    if n == i32::MIN {
        "(-INT32_C(2147483647) - 1)".to_owned()
    } else {
        format!("INT32_C({n})")
    }
}

fn format_i64_literal(n: i64) -> String {
    if n == i64::MIN {
        "(-INT64_C(9223372036854775807) - 1)".to_owned()
    } else {
        format!("INT64_C({n})")
    }
}

fn runtime_op_uses_rt(op: RuntimeOp) -> bool {
    matches!(
        op,
        RuntimeOp::Panic
            | RuntimeOp::CleanupEnter
            | RuntimeOp::CleanupLeave
            | RuntimeOp::ArenaScopeEnter
            | RuntimeOp::ArenaFixedEnter
            | RuntimeOp::ArenaScopedEnter
            | RuntimeOp::ArenaScopeExit
            | RuntimeOp::ArenaScopeAbort
            | RuntimeOp::ArenaCurrent
            | RuntimeOp::ArenaInRegionEnter
            | RuntimeOp::ArenaInRegionExit
            | RuntimeOp::ArenaTakeOom
            | RuntimeOp::ArenaArrayNew
            | RuntimeOp::ArenaArrayWithCapacity
            | RuntimeOp::ArenaF64ArrayNew
            | RuntimeOp::ArenaF64ArrayWithCapacity
            | RuntimeOp::ArenaRaw64ArrayNew
            | RuntimeOp::ArenaRaw64ArrayWithCapacity
            | RuntimeOp::ArenaRecordNew
            | RuntimeOp::ArenaTupleNew
            | RuntimeOp::ArenaTagNew
            | RuntimeOp::ArenaBoxF64
            | RuntimeOp::SysExit
            | RuntimeOp::ParJoin
    )
}

fn c_op_is_nounwind(op: RuntimeOp) -> bool {
    op.meta().nounwind
        || matches!(
            op,
            RuntimeOp::RecordGet
                | RuntimeOp::RecordSet
                | RuntimeOp::RecordGetF64
                | RuntimeOp::RecordSetF64
                | RuntimeOp::ChanSend
                | RuntimeOp::ChanRecv
        )
}

fn c_live_rpo(func: &Function, c_fn_nounwind: &[bool]) -> Vec<lang_mir::BlockId> {
    let mut order = Vec::new();
    let mut visited = BTreeSet::new();
    let mut stack = vec![(lang_mir::BlockId(0), false)];
    while let Some((id, done)) = stack.pop() {
        if done {
            order.push(id);
        } else if visited.insert(id) {
            let Some(block) = func.blocks.get(id.0) else {
                continue;
            };
            stack.push((id, true));
            if let Some(term) = &block.terminator {
                match term {
                    Terminator::Unreachable | Terminator::Return(_) => {}
                    Terminator::Jump(target, _) => stack.push((*target, false)),
                    Terminator::Branch { yes, no, .. } => {
                        stack.push((*yes, false));
                        stack.push((*no, false));
                    }
                    Terminator::Invoke {
                        target,
                        normal,
                        unwind,
                        cleanup,
                        ..
                    } => {
                        stack.push((*normal, false));
                        let callee_nounwind = !*cleanup
                            && match target {
                                Target::Function(f)
                                | Target::FunctionWithEnv { function: f, .. } => {
                                    c_fn_nounwind.get(f.0).copied().unwrap_or(false)
                                }
                                Target::Runtime(op) => c_op_is_nounwind(*op),
                                Target::Foreign(_) => true,
                                Target::Indirect { .. } | Target::Draft(_) => false,
                            };
                        if !callee_nounwind && unwind != normal {
                            stack.push((*unwind, false));
                        }
                    }
                }
            }
        }
    }
    order.reverse();
    order
}

fn compute_c_fn_nounwind(program: &Program, reachable: &[bool]) -> Vec<bool> {
    let mut nounwind = vec![true; program.functions.len()];
    loop {
        let mut changed = false;
        for (fid, func) in program.functions.iter().enumerate() {
            if !nounwind.get(fid).copied().unwrap_or(false)
                || !reachable.get(fid).copied().unwrap_or(false)
            {
                continue;
            }
            'blocks: for bid in c_live_rpo(func, &nounwind) {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                for (_, inst) in &block.instructions {
                    if let Instruction::RuntimeCall { op, .. } = inst
                        && !c_op_is_nounwind(*op)
                    {
                        if let Some(slot) = nounwind.get_mut(fid) {
                            *slot = false;
                        }
                        changed = true;
                        break 'blocks;
                    }
                }
                if let Some(Terminator::Invoke {
                    target, cleanup, ..
                }) = &block.terminator
                {
                    let can_unwind = *cleanup
                        || match target {
                            Target::Runtime(op) => !c_op_is_nounwind(*op),
                            Target::Function(cf) | Target::FunctionWithEnv { function: cf, .. } => {
                                !nounwind.get(cf.0).copied().unwrap_or(false)
                            }
                            Target::Foreign(_) => false,
                            Target::Indirect { .. } | Target::Draft(_) => true,
                        };
                    if can_unwind {
                        if let Some(slot) = nounwind.get_mut(fid) {
                            *slot = false;
                        }
                        changed = true;
                        break 'blocks;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    nounwind
}

fn compute_fn_uses_rt(program: &Program, reachable: &[bool], c_fn_nounwind: &[bool]) -> Vec<bool> {
    let mut uses_rt = vec![false; program.functions.len()];
    for (fid, func) in program.functions.iter().enumerate() {
        if !reachable.get(fid).copied().unwrap_or(false) {
            continue;
        }
        let mut needs_rt = false;
        for bid in c_live_rpo(func, c_fn_nounwind) {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                if let Instruction::RuntimeCall { op, .. } = inst
                    && runtime_op_uses_rt(*op)
                {
                    needs_rt = true;
                }
            }
            if let Some(Terminator::Invoke {
                target,
                normal,
                unwind,
                cleanup,
                ..
            }) = &block.terminator
            {
                if *cleanup {
                    needs_rt = true;
                }
                match target {
                    Target::Runtime(op) => {
                        if runtime_op_uses_rt(*op) || (!c_op_is_nounwind(*op) && unwind != normal) {
                            needs_rt = true;
                        }
                    }
                    Target::Foreign(_) | Target::Indirect { .. } | Target::Draft(_) => {
                        needs_rt = true;
                    }
                    Target::Function(cf) | Target::FunctionWithEnv { function: cf, .. } => {
                        if !c_fn_nounwind.get(cf.0).copied().unwrap_or(false) && unwind != normal {
                            needs_rt = true;
                        }
                    }
                }
            }
        }
        if needs_rt && let Some(slot) = uses_rt.get_mut(fid) {
            *slot = true;
        }
    }
    loop {
        let mut changed = false;
        for (fid, func) in program.functions.iter().enumerate() {
            if uses_rt.get(fid).copied().unwrap_or(false)
                || !reachable.get(fid).copied().unwrap_or(false)
            {
                continue;
            }
            'blocks: for bid in c_live_rpo(func, c_fn_nounwind) {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                if let Some(Terminator::Invoke {
                    target: Target::Function(cf) | Target::FunctionWithEnv { function: cf, .. },
                    ..
                }) = &block.terminator
                    && uses_rt.get(cf.0).copied().unwrap_or(false)
                {
                    if let Some(slot) = uses_rt.get_mut(fid) {
                        *slot = true;
                    }
                    changed = true;
                    break 'blocks;
                }
            }
        }
        if !changed {
            break;
        }
    }
    uses_rt
}

fn emit_static_slots(out: &mut String, program: &Program) {
    if program.statics.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "/* --- Controlled `.bss` static storage slots (`std/sys::Static`) --- */"
    );
    for (idx, slot) in program.statics.iter().enumerate() {
        match slot {
            lang_mir::StaticSlot::Atomic8(v) => {
                let _ = writeln!(
                    out,
                    "#if !defined(__STDC_NO_ATOMICS__) && !(defined(RIL_FREESTANDING) && defined(RIL_FREESTANDING_SW_ATOMICS))"
                );
                let _ = writeln!(
                    out,
                    "static _Alignas(8) _Atomic uint8_t ril_bss_{idx} = {v}u;"
                );
                let _ = writeln!(out, "#else");
                let _ = writeln!(out, "static _Alignas(8) uint8_t ril_bss_{idx} = {v}u;");
                let _ = writeln!(out, "#endif");
            }
            lang_mir::StaticSlot::Atomic32(v) => {
                let _ = writeln!(
                    out,
                    "#if !defined(__STDC_NO_ATOMICS__) && !(defined(RIL_FREESTANDING) && defined(RIL_FREESTANDING_SW_ATOMICS))"
                );
                let _ = writeln!(
                    out,
                    "static _Alignas(8) _Atomic uint32_t ril_bss_{idx} = UINT32_C({v});"
                );
                let _ = writeln!(out, "#else");
                let _ = writeln!(
                    out,
                    "static _Alignas(8) uint32_t ril_bss_{idx} = UINT32_C({v});"
                );
                let _ = writeln!(out, "#endif");
            }
            lang_mir::StaticSlot::Atomic64(v) => {
                let _ = writeln!(
                    out,
                    "#if !defined(__STDC_NO_ATOMICS__) && !(defined(RIL_FREESTANDING) && defined(RIL_FREESTANDING_SW_ATOMICS))"
                );
                let _ = writeln!(
                    out,
                    "static _Alignas(8) _Atomic uint64_t ril_bss_{idx} = UINT64_C({v});"
                );
                let _ = writeln!(out, "#else");
                let _ = writeln!(
                    out,
                    "static _Alignas(8) uint64_t ril_bss_{idx} = UINT64_C({v});"
                );
                let _ = writeln!(out, "#endif");
            }
            lang_mir::StaticSlot::CriticalCell {
                words,
                record_shape_id: None,
            } => {
                let w = words.first().copied().unwrap_or(0);
                let _ = writeln!(
                    out,
                    "static _Alignas(8) uint64_t ril_bss_{idx} = UINT64_C({w});"
                );
            }
            lang_mir::StaticSlot::CriticalCell {
                words,
                record_shape_id: Some(shape_id),
            } => {
                if words.is_empty() {
                    let _ = writeln!(
                        out,
                        "static _Alignas(8) struct {{ RilSeqHeader hdr; }} ril_bss_{idx} = {{ {{ {{ NULL, RIL_KIND_RECORD, RIL_FLAG_UNMANAGED, 0u, {shape_id}u }}, 0u }} }};"
                    );
                } else {
                    let init_words: Vec<String> =
                        words.iter().map(|w| format!("UINT64_C({w})")).collect();
                    let _ = writeln!(
                        out,
                        "static _Alignas(8) struct {{ RilSeqHeader hdr; uint64_t fields[{}]; }} ril_bss_{idx} = {{ {{ {{ NULL, RIL_KIND_RECORD, RIL_FLAG_UNMANAGED, 0u, {shape_id}u }}, {}u }}, {{ {} }} }};",
                        words.len(),
                        words.len(),
                        init_words.join(", ")
                    );
                }
            }
            lang_mir::StaticSlot::IrqRingU8 { cap } => {
                let c = (*cap).max(1);
                let _ = writeln!(out, "static uint8_t ril_bss_{idx}_buf[{c}];");
                let _ = writeln!(
                    out,
                    "static _Alignas(8) RilIrqRing ril_bss_{idx} = {{ ril_bss_{idx}_buf, UINT32_C({c}), 0u, 0u, 0u }};"
                );
            }
        }
    }
    out.push('\n');
}

/// Computes the C11-live reachable function set over `c_live_rpo` blocks after C11-specific
/// nounwind pruning so dead unwind thunks (e.g. unreachable `defer` pads) are never emitted as
/// unused `static` functions under strict `-Werror=unused-function`.
fn compute_c_live_reachable(
    program: &Program,
    reachable: &[bool],
    c_fn_nounwind: &[bool],
    options: &CEmitOptions,
) -> Vec<bool> {
    let n = program.functions.len();
    let mut live = vec![false; n];
    let mut queue = std::collections::VecDeque::new();
    let enqueue = |fid: lang_mir::FunctionId,
                   vis: &mut [bool],
                   q: &mut std::collections::VecDeque<lang_mir::FunctionId>| {
        if reachable.get(fid.0).copied().unwrap_or(false)
            && let Some(slot) = vis.get_mut(fid.0)
            && !*slot
        {
            *slot = true;
            q.push_back(fid);
        }
    };
    if options.is_executable || (program.exports.is_empty() && program.interrupts.is_empty()) {
        enqueue(program.entry, &mut live, &mut queue);
    }
    for exp in &program.exports {
        enqueue(exp.function, &mut live, &mut queue);
    }
    for isr in &program.interrupts {
        enqueue(isr.function, &mut live, &mut queue);
    }
    while let Some(fid) = queue.pop_front() {
        let Some(func) = program.functions.get(fid.0) else {
            continue;
        };
        for bid in c_live_rpo(func, c_fn_nounwind) {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                if let Instruction::FunctionAddress(target) = inst {
                    enqueue(*target, &mut live, &mut queue);
                }
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator
                && let Target::Function(callee)
                | Target::FunctionWithEnv {
                    function: callee, ..
                } = target
            {
                enqueue(*callee, &mut live, &mut queue);
            }
        }
    }
    live
}

pub(crate) fn emit_program(
    program: &Program,
    reachable: &[bool],
    decl_headers: &[(String, String)],
    runtime_header: &str,
    options: &CEmitOptions,
) -> Result<(String, Option<String>), Diagnostic> {
    // C11-specific nounwind analysis and live-CFG reachability (pruning dead unwind pads/thunks).
    let c_fn_nounwind = compute_c_fn_nounwind(program, reachable);
    let c_reachable = compute_c_live_reachable(program, reachable, &c_fn_nounwind, options);
    let reachable = c_reachable.as_slice();

    let mut out = String::new();
    let _ = writeln!(
        out,
        "/* Generated by Ril C11 zero-GC backend (`--target c`) */"
    );
    if options.freestanding {
        let _ = writeln!(out, "#ifndef RIL_FREESTANDING");
        let _ = writeln!(out, "#define RIL_FREESTANDING 1");
        let _ = writeln!(out, "#endif\n");
    }
    if options.inline_runtime {
        out.push_str(runtime_header);
        out.push('\n');
    } else {
        let _ = writeln!(out, "#include \"ril_core_rt.h\"\n");
    }

    // Companion `ffi(c)` contract headers & validating boundary wrappers.
    ffi::emit_c_target_wrappers(program, decl_headers, &mut out)?;

    // Collect static byte/text literals referenced by reachable functions.
    let mut inline_blobs: BTreeMap<(usize, usize, usize), String> = BTreeMap::new();
    let mut rodata_used_as_text: BTreeSet<usize> = BTreeSet::new();
    let mut blob_idx = 0usize;
    for (fid, func) in program.functions.iter().enumerate() {
        if !reachable.get(fid).copied().unwrap_or(false) {
            continue;
        }
        for bid in c_live_rpo(func, &c_fn_nounwind) {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (iidx, (_, inst)) in block.instructions.iter().enumerate() {
                match inst {
                    Instruction::StaticText(idx) => {
                        rodata_used_as_text.insert(*idx);
                    }
                    Instruction::Text(bytes) => {
                        let name = format!("ril_lit_{blob_idx}");
                        blob_idx += 1;
                        emit_bytes_array(&mut out, &name, bytes, true);
                        inline_blobs.insert((fid, bid.0, iidx), name);
                    }
                    Instruction::Bytes(bytes) => {
                        let name = format!("ril_lit_{blob_idx}");
                        blob_idx += 1;
                        emit_bytes_array(&mut out, &name, bytes, false);
                        inline_blobs.insert((fid, bid.0, iidx), name);
                    }
                    _ => {}
                }
            }
        }
    }
    for (idx, blob) in program.rodata.iter().enumerate() {
        let name = format!("ril_rodata_{idx}");
        emit_bytes_array(&mut out, &name, &blob.bytes, false);
        if rodata_used_as_text.contains(&idx) {
            let sc = std::str::from_utf8(&blob.bytes).map_or(0u32, |s| {
                u32::try_from(s.chars().count()).unwrap_or(u32::MAX)
            });
            let _ = writeln!(
                out,
                "static const RilStaticBytes ril_rodata_str_{idx} = {{ {{ NULL, RIL_KIND_STATIC_STR, RIL_FLAG_UNMANAGED, 0u, {sc}u }}, {name}_data, {}u }};",
                blob.bytes.len()
            );
        }
    }
    if !program.rodata.is_empty() || !inline_blobs.is_empty() {
        out.push('\n');
    }

    // Controlled `.bss` static slots (`Sys::Static::*`).
    emit_static_slots(&mut out, program);

    // Forward declarations for all reachable MIR functions.
    for (fid, func) in program.functions.iter().enumerate() {
        if reachable.get(fid).copied().unwrap_or(false) {
            let _ = writeln!(out, "{};", c_fn_proto(func));
        }
    }
    out.push('\n');

    // Function definitions.
    for (fid, func) in program.functions.iter().enumerate() {
        if reachable.get(fid).copied().unwrap_or(false) {
            emit_function(&mut out, program, fid, func, &inline_blobs, &c_fn_nounwind)?;
            out.push('\n');
        }
    }

    // Optional public library exports & header.
    let (hdr, wrappers) = header::emit_exports(program, options)?;
    out.push_str(&wrappers);

    // Exported bare-metal interrupt handlers (`meta(Sys::Interrupt::("SYM"))`).
    if !program.interrupts.is_empty() {
        let fn_uses_rt = compute_fn_uses_rt(program, reachable, &c_fn_nounwind);
        let _ = writeln!(
            out,
            "/* --- Exported interrupt handlers (`Sys::Interrupt`) --- */"
        );
        for isr in &program.interrupts {
            let Some(func) = program.functions.get(isr.function.0) else {
                continue;
            };
            let _ = writeln!(out, "void {}(void) {{", isr.symbol);
            if fn_uses_rt.get(isr.function.0).copied().unwrap_or(true) {
                let _ = writeln!(out, "    RilCoreRuntime rt;");
                let _ = writeln!(out, "    ril_core_rt_init(&rt);");
                let _ = writeln!(out, "    (void){}(&rt, RIL_TAG_UNIT);", func.symbol);
                let _ = writeln!(out, "    ril_core_rt_destroy(&rt);");
            } else {
                let _ = writeln!(out, "    (void){}(NULL, RIL_TAG_UNIT);", func.symbol);
            }
            let _ = writeln!(out, "}}\n");
        }
    }

    // Executable `main()` entry wrapper.
    if options.is_executable {
        let Some(entry_fn) = program.functions.get(program.entry.0) else {
            return Err(Diagnostic::unsupported(
                "missing entry function for executable C target",
            ));
        };
        let _ = writeln!(out, "int main(void) {{");
        let _ = writeln!(out, "    RilCoreRuntime rt;");
        let _ = writeln!(out, "    ril_core_rt_init(&rt);");
        if entry_fn.ret_abi.is_f64() {
            let _ = writeln!(out, "    (void){}(&rt, RIL_TAG_UNIT);", entry_fn.symbol);
            let _ = writeln!(
                out,
                "    int32_t code = ril_nogc_finish(&rt, RIL_TAG_UNIT);"
            );
        } else if entry_fn.ret_abi == ScalarAbi::Value {
            let _ = writeln!(
                out,
                "    uint64_t res = {}(&rt, RIL_TAG_UNIT);",
                entry_fn.symbol
            );
            let _ = writeln!(out, "    int32_t code = ril_nogc_finish(&rt, res);");
        } else {
            let _ = writeln!(out, "    (void){}(&rt, RIL_TAG_UNIT);", entry_fn.symbol);
            let _ = writeln!(
                out,
                "    int32_t code = ril_nogc_finish(&rt, RIL_TAG_UNIT);"
            );
        }
        let _ = writeln!(out, "    ril_core_rt_destroy(&rt);");
        let _ = writeln!(out, "    return (int)code;");
        let _ = writeln!(out, "}}");
    }

    Ok((out, hdr))
}

fn emit_function(
    out: &mut String,
    program: &Program,
    fid: usize,
    func: &Function,
    inline_blobs: &BTreeMap<(usize, usize, usize), String>,
    c_fn_nounwind: &[bool],
) -> Result<(), Diagnostic> {
    let _ = writeln!(out, "/* {} */", func.name);
    let _ = writeln!(out, "{} {{", c_fn_proto(func));
    let _ = writeln!(out, "    (void)rt;");
    let _ = writeln!(out, "    (void)env;");

    // Collect live registers via fixpoint over reachable blocks (ignoring dead unwind edges)
    // so emitted C11 has zero `-Wunused-variable`, `-Wunused-but-set-variable`, or `-Wunused-label`.
    let rpo = c_live_rpo(func, c_fn_nounwind);
    let mut read_regs: BTreeSet<usize> = BTreeSet::new();
    let mut used_labels: BTreeSet<usize> = BTreeSet::new();
    let mut used_slots: BTreeSet<usize> = BTreeSet::new();

    for &bid in &rpo {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (_, inst) in &block.instructions {
            if matches!(
                inst,
                Instruction::StackStore { .. } | Instruction::RuntimeCall { .. }
            ) {
                inst.visit_reads(|r| {
                    read_regs.insert(r.0);
                });
            }
            if let Instruction::StackStore { slot: s, .. } = inst {
                used_slots.insert(*s);
            }
        }
        if let Some(term) = &block.terminator {
            match term {
                Terminator::Return(r) => {
                    read_regs.insert(r.0);
                }
                Terminator::Jump(t, _) => {
                    used_labels.insert(t.0);
                }
                Terminator::Branch { condition, yes, no } => {
                    read_regs.insert(condition.0);
                    used_labels.insert(yes.0);
                    used_labels.insert(no.0);
                }
                Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    unwind,
                    ..
                } => {
                    match target {
                        Target::FunctionWithEnv { environment, .. } => {
                            read_regs.insert(environment.0);
                        }
                        Target::Indirect {
                            address,
                            environment,
                        } => {
                            read_regs.insert(address.0);
                            read_regs.insert(environment.0);
                        }
                        _ => {}
                    }
                    for &arg in arguments {
                        read_regs.insert(arg.0);
                    }
                    used_labels.insert(normal.0);
                    let callee_nounwind = match target {
                        Target::Function(f) | Target::FunctionWithEnv { function: f, .. } => {
                            c_fn_nounwind.get(f.0).copied().unwrap_or(false)
                        }
                        Target::Runtime(op) => c_op_is_nounwind(*op),
                        Target::Foreign(_) => true,
                        _ => false,
                    };
                    if !callee_nounwind && unwind != normal {
                        used_labels.insert(unwind.0);
                    }
                }
                Terminator::Unreachable => {}
            }
        }
    }
    loop {
        let before = read_regs.len();
        for &bid in &rpo {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for &(dst, ref inst) in &block.instructions {
                if read_regs.contains(&dst.0) {
                    inst.visit_reads(|r| {
                        read_regs.insert(r.0);
                    });
                    if let Instruction::StackLoad(s) = inst {
                        used_slots.insert(*s);
                    }
                }
            }
            if let Some(Terminator::Jump(target, args)) = &block.terminator
                && let Some(tblock) = func.blocks.get(target.0)
            {
                for (&param, &arg) in tblock.params.iter().zip(args.iter()) {
                    if read_regs.contains(&param.0) {
                        read_regs.insert(arg.0);
                    }
                }
            }
        }
        if read_regs.len() == before {
            break;
        }
    }

    // Declare only live SSA registers as C locals.
    for &r in &read_regs {
        let ty = func.reg_types.get(r).copied().unwrap_or(MirTy::Any);
        let _ = writeln!(out, "    {} r{r} = {};", c_reg_type(ty), c_reg_zero(ty));
    }

    // Declare only used mutable stack slots.
    for &s in &used_slots {
        let ty = func.stack_slots.get(s).copied().unwrap_or(MirTy::Any);
        let _ = writeln!(out, "    {} slot_{s} = {};", c_reg_type(ty), c_reg_zero(ty));
    }

    // Declare all fixed-size non-escaping stack arrays at function scope so jumps never skip them.
    let mut stack_arr_ids: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut next_stk = 0usize;
    for &bid in &rpo {
        if let Some(block) = func.blocks.get(bid.0) {
            for (iidx, (_, inst)) in block.instructions.iter().enumerate() {
                if let Instruction::StackArrayInit { count, elem } = inst {
                    let sid = next_stk;
                    next_stk += 1;
                    stack_arr_ids.insert((bid.0, iidx), sid);
                    let slots = (*count).max(1);
                    match elem {
                        StackArrayElem::F64 => {
                            let _ = writeln!(out, "    double stk_data_{sid}[{slots}];");
                            let _ = writeln!(out, "    RilF64Vec stk_vec_{sid};");
                        }
                        StackArrayElem::U8 | StackArrayElem::I8 => {
                            let _ =
                                writeln!(out, "    _Alignas(8) uint8_t stk_data_{sid}[{slots}];");
                            let _ = writeln!(out, "    RilRawVec stk_vec_{sid};");
                        }
                        StackArrayElem::U16 | StackArrayElem::I16 => {
                            let _ =
                                writeln!(out, "    _Alignas(8) uint16_t stk_data_{sid}[{slots}];");
                            let _ = writeln!(out, "    RilRawVec stk_vec_{sid};");
                        }
                        StackArrayElem::U32 | StackArrayElem::I32 | StackArrayElem::F32 => {
                            let _ =
                                writeln!(out, "    _Alignas(8) uint32_t stk_data_{sid}[{slots}];");
                            let _ = writeln!(out, "    RilRawVec stk_vec_{sid};");
                        }
                        StackArrayElem::Value | StackArrayElem::U64 | StackArrayElem::I64 => {
                            let _ = writeln!(out, "    uint64_t stk_data_{sid}[{slots}];");
                            let _ = writeln!(out, "    RilRawVec stk_vec_{sid};");
                        }
                    }
                } else if let Instruction::StackCompositeInit {
                    kind,
                    len,
                    ptr_mask,
                    ..
                } = inst
                {
                    let sid = next_stk;
                    next_stk += 1;
                    stack_arr_ids.insert((bid.0, iidx), sid);
                    let prefix_words = usize::from(*ptr_mask != 0);
                    let node_words = match kind {
                        lang_mir::StackCompositeKind::Tag if *len == 1 => 3,
                        lang_mir::StackCompositeKind::Tag if *len == 2 => 4,
                        _ => 3 + *len,
                    };
                    let total_words = (prefix_words + node_words).max(1);
                    let _ = writeln!(
                        out,
                        "    _Alignas(8) uint64_t stk_comp_{sid}[{total_words}];"
                    );
                } else if let Instruction::StackSretBuf(bytes) = inst {
                    let sid = next_stk;
                    next_stk += 1;
                    stack_arr_ids.insert((bid.0, iidx), sid);
                    let words = ((*bytes as usize).div_ceil(8)).max(1);
                    let _ = writeln!(out, "    _Alignas(8) uint64_t stk_sret_{sid}[{words}];");
                } else if let Instruction::BoxF64(_) = inst {
                    let sid = next_stk;
                    next_stk += 1;
                    stack_arr_ids.insert((bid.0, iidx), sid);
                    let _ = writeln!(out, "    _Alignas(8) RilF64Box stk_f64_{sid};");
                }
            }
        }
    }

    // Bind incoming entry-block parameters.
    if let Some(entry) = func.blocks.first() {
        for (i, &reg) in entry.params.iter().enumerate() {
            if read_regs.contains(&reg.0) {
                let _ = writeln!(out, "    r{} = arg_{i};", reg.0);
            } else {
                let _ = writeln!(out, "    (void)arg_{i};");
            }
        }
    }

    // Emit basic blocks in RPO order.
    for &bid in &rpo {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        if used_labels.contains(&bid.0) {
            let _ = writeln!(out, "bb_{}: ;", bid.0);
        }
        for (iidx, (dst, inst)) in block.instructions.iter().enumerate() {
            emit_instruction(
                out,
                program,
                func,
                fid,
                bid.0,
                iidx,
                *dst,
                read_regs.contains(&dst.0),
                inst,
                &stack_arr_ids,
                inline_blobs,
            )?;
        }
        if let Some(term) = &block.terminator {
            emit_terminator(out, program, func, term, &read_regs, c_fn_nounwind)?;
        } else {
            let _ = writeln!(out, "    ril_unreachable();");
        }
    }

    let _ = writeln!(out, "}}");
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_instruction(
    out: &mut String,
    program: &Program,
    func: &Function,
    fid: usize,
    bid: usize,
    iidx: usize,
    dst: Register,
    dst_live: bool,
    inst: &Instruction,
    stack_arr_ids: &BTreeMap<(usize, usize), usize>,
    inline_blobs: &BTreeMap<(usize, usize, usize), String>,
) -> Result<(), Diagnostic> {
    let d = dst.0;
    let assign = |out: &mut String, rhs: &str| {
        if dst_live {
            let _ = writeln!(out, "    r{d} = {rhs};");
        } else {
            let _ = writeln!(out, "    (void)({rhs});");
        }
    };
    if !dst_live
        && !matches!(
            inst,
            Instruction::StackStore { .. } | Instruction::RuntimeCall { .. }
        )
    {
        return Ok(());
    }
    match inst {
        Instruction::Handle(v) | Instruction::RawU64(v) => {
            assign(out, &format!("UINT64_C({v})"));
        }
        Instruction::ConstSmallInt(n) => {
            assign(out, &format!("ril_tag_int({})", format_i64_literal(*n)));
        }
        Instruction::Environment => {
            assign(out, "env");
        }
        Instruction::FunctionAddress(target) => {
            let Some(tf) = program.functions.get(target.0) else {
                return Err(Diagnostic::unsupported(format!(
                    "invalid FunctionAddress {target:?}"
                )));
            };
            assign(out, &format!("(uint64_t)(uintptr_t)&{}", tf.symbol));
        }
        Instruction::FloatConst(bits) => {
            assign(out, &format!("ril_u64_to_f64(UINT64_C({bits}))"));
        }
        Instruction::BitcastF64ToU64(v) => {
            assign(out, &format!("ril_f64_to_u64(r{})", v.0));
        }
        Instruction::BitcastU64ToF64(v) => {
            assign(out, &format!("ril_u64_to_f64(r{})", v.0));
        }
        Instruction::UnboxF64(v) => {
            assign(out, &format!("ril_unbox_f64(r{})", v.0));
        }
        Instruction::IntToF64(v) => {
            let rhs = match func.reg_types.get(v.0).copied() {
                Some(MirTy::IntU32 | MirTy::IntU64) => format!("(double)r{}", v.0),
                Some(MirTy::IntI32) => format!("(double)r{}", v.0),
                Some(MirTy::IntI64) => format!("(double)(int64_t)r{}", v.0),
                _ => format!("(double)ril_untag_int(r{})", v.0),
            };
            assign(out, &rhs);
        }
        Instruction::F32Const(bits) => {
            assign(out, &format!("ril_u32_to_f32(UINT32_C({bits}))"));
        }
        Instruction::BoxF32(v) => {
            assign(out, &format!("ril_tag_f32(r{})", v.0));
        }
        Instruction::UnboxF32(v) => {
            assign(out, &format!("ril_untag_f32(r{})", v.0));
        }
        Instruction::F32BinOp { op, left, right } => {
            let sym = match op {
                FloatBinOp::Add => "+",
                FloatBinOp::Sub => "-",
                FloatBinOp::Mul => "*",
                FloatBinOp::Div => "/",
            };
            assign(out, &format!("(float)(r{} {sym} r{})", left.0, right.0));
        }
        Instruction::F32Cmp { op, left, right } => {
            let sym = match op {
                FloatCmpOp::Eq => "==",
                FloatCmpOp::Ne => "!=",
                FloatCmpOp::Lt => "<",
                FloatCmpOp::Le => "<=",
                FloatCmpOp::Gt => ">",
                FloatCmpOp::Ge => ">=",
            };
            assign(
                out,
                &format!(
                    "(r{} {sym} r{}) ? RIL_TAG_TRUE : RIL_TAG_FALSE",
                    left.0, right.0
                ),
            );
        }
        Instruction::F32UnaryOp { op, value } => {
            let v = value.0;
            let rhs = match op {
                FloatUnaryOp::Neg => format!("-r{v}"),
                FloatUnaryOp::Sqrt => format!("ril_f32_sqrt(r{v})"),
                FloatUnaryOp::Floor => format!("ril_f32_floor(r{v})"),
                FloatUnaryOp::Ceil => format!("ril_f32_ceil(r{v})"),
                FloatUnaryOp::Trunc => format!("ril_f32_trunc(r{v})"),
            };
            assign(out, &rhs);
        }
        Instruction::IntToF32(v) => {
            let rhs = match func.reg_types.get(v.0).copied() {
                Some(MirTy::IntU32 | MirTy::IntU64) => format!("(float)r{}", v.0),
                Some(MirTy::IntI32) => format!("(float)r{}", v.0),
                Some(MirTy::IntI64) => format!("(float)(int64_t)r{}", v.0),
                _ => format!("(float)ril_untag_int(r{})", v.0),
            };
            assign(out, &rhs);
        }
        Instruction::F32ToF64(v) => {
            assign(out, &format!("(double)r{}", v.0));
        }
        Instruction::F64ToF32(v) => {
            assign(out, &format!("(float)r{}", v.0));
        }
        Instruction::BitcastF32ToU32(v) => {
            assign(out, &format!("(uint64_t)ril_f32_to_u32(r{})", v.0));
        }
        Instruction::BitcastU32ToF32(v) => {
            assign(out, &format!("ril_u32_to_f32((uint32_t)r{})", v.0));
        }
        Instruction::StaticSlotAddr(idx) => {
            assign(out, &format!("ril_encode_ptr((void *)&ril_bss_{idx})"));
        }
        Instruction::ConstU32(n) => {
            assign(out, &format!("UINT32_C({n})"));
        }
        Instruction::ConstI32(n) => {
            assign(out, &format_i32_literal(*n));
        }
        Instruction::UnboxU32(v) => {
            assign(out, &format!("(uint32_t)ril_untag_int(r{})", v.0));
        }
        Instruction::UnboxI32(v) => {
            assign(out, &format!("(int32_t)ril_untag_int(r{})", v.0));
        }
        Instruction::U32ToSmallInt(v) => {
            assign(out, &format!("ril_tag_int((int64_t)(uint64_t)r{})", v.0));
        }
        Instruction::I32ToSmallInt(v) => {
            assign(out, &format!("ril_tag_int((int64_t)r{})", v.0));
        }
        Instruction::U32BinOp { op, left, right } => {
            let helper = match op {
                IntBinOp::Add => "ril_u32_add",
                IntBinOp::Sub => "ril_u32_sub",
                IntBinOp::Mul => "ril_u32_mul",
                IntBinOp::Div => "ril_u32_div",
                IntBinOp::Rem => "ril_u32_rem",
                IntBinOp::BitAnd => "ril_u32_and",
                IntBinOp::BitOr => "ril_u32_or",
                IntBinOp::BitXor => "ril_u32_xor",
                IntBinOp::Shl => "ril_u32_shl",
                IntBinOp::Shr => "ril_u32_shr",
                IntBinOp::Eq => "ril_u32_eq",
                IntBinOp::Ne => "ril_u32_ne",
                IntBinOp::Lt => "ril_u32_lt",
                IntBinOp::Le => "ril_u32_le",
                IntBinOp::Gt => "ril_u32_gt",
                IntBinOp::Ge => "ril_u32_ge",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::I32BinOp { op, left, right } => {
            let helper = match op {
                IntBinOp::Add => "ril_i32_add",
                IntBinOp::Sub => "ril_i32_sub",
                IntBinOp::Mul => "ril_i32_mul",
                IntBinOp::Div => "ril_i32_div",
                IntBinOp::Rem => "ril_i32_rem",
                IntBinOp::BitAnd => "ril_i32_and",
                IntBinOp::BitOr => "ril_i32_or",
                IntBinOp::BitXor => "ril_i32_xor",
                IntBinOp::Shl => "ril_i32_shl",
                IntBinOp::Shr => "ril_i32_shr",
                IntBinOp::Eq => "ril_i32_eq",
                IntBinOp::Ne => "ril_i32_ne",
                IntBinOp::Lt => "ril_i32_lt",
                IntBinOp::Le => "ril_i32_le",
                IntBinOp::Gt => "ril_i32_gt",
                IntBinOp::Ge => "ril_i32_ge",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::I32Neg(v) => {
            assign(out, &format!("ril_i32_neg(r{})", v.0));
        }
        Instruction::U32WrapOp { op, left, right } => {
            let helper = match op {
                WrapBinOp::Add => "ril_u32_add",
                WrapBinOp::Sub => "ril_u32_sub",
                WrapBinOp::Mul => "ril_u32_mul",
                WrapBinOp::SatAdd => "ril_u32_sat_add",
                WrapBinOp::SatSub => "ril_u32_sat_sub",
                WrapBinOp::Rotl => "ril_u32_rotl",
                WrapBinOp::Rotr => "ril_u32_rotr",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::U32BitUnary { op, value } => {
            let helper = match op {
                BitUnaryOp::Clz => "ril_u32_clz",
                BitUnaryOp::Ctz => "ril_u32_ctz",
                BitUnaryOp::Popcount => "ril_u32_popcount",
                BitUnaryOp::Bswap => "ril_u32_bswap",
                BitUnaryOp::RevBits => "ril_u32_revbits",
            };
            assign(out, &format!("{helper}(r{})", value.0));
        }
        Instruction::ConstU64(n) => {
            assign(out, &format!("UINT64_C({n})"));
        }
        Instruction::ConstI64(n) => {
            assign(out, &format!("(uint64_t)({})", format_i64_literal(*n)));
        }
        Instruction::U64ToSmallInt(v) | Instruction::I64ToSmallInt(v) => {
            assign(out, &format!("ril_tag_int((int64_t)r{})", v.0));
        }
        Instruction::UnboxU64(v) | Instruction::UnboxI64(v) => {
            assign(out, &format!("(uint64_t)ril_untag_int(r{})", v.0));
        }
        Instruction::U64BinOp { op, left, right } => {
            let helper = match op {
                IntBinOp::Add => "ril_u64_add",
                IntBinOp::Sub => "ril_u64_sub",
                IntBinOp::Mul => "ril_u64_mul",
                IntBinOp::Div => "ril_u64_div",
                IntBinOp::Rem => "ril_u64_rem",
                IntBinOp::BitAnd => "ril_u64_and",
                IntBinOp::BitOr => "ril_u64_or",
                IntBinOp::BitXor => "ril_u64_xor",
                IntBinOp::Shl => "ril_u64_shl",
                IntBinOp::Shr => "ril_u64_shr",
                IntBinOp::Eq => "ril_u64_eq",
                IntBinOp::Ne => "ril_u64_ne",
                IntBinOp::Lt => "ril_u64_lt",
                IntBinOp::Le => "ril_u64_le",
                IntBinOp::Gt => "ril_u64_gt",
                IntBinOp::Ge => "ril_u64_ge",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::I64BinOp { op, left, right } => {
            let helper = match op {
                IntBinOp::Add => "ril_i64_add",
                IntBinOp::Sub => "ril_i64_sub",
                IntBinOp::Mul => "ril_i64_mul",
                IntBinOp::Div => "ril_i64_div",
                IntBinOp::Rem => "ril_i64_rem",
                IntBinOp::BitAnd => "ril_i64_and",
                IntBinOp::BitOr => "ril_i64_or",
                IntBinOp::BitXor => "ril_i64_xor",
                IntBinOp::Shl => "ril_i64_shl",
                IntBinOp::Shr => "ril_i64_shr",
                IntBinOp::Eq => "ril_i64_eq",
                IntBinOp::Ne => "ril_i64_ne",
                IntBinOp::Lt => "ril_i64_lt",
                IntBinOp::Le => "ril_i64_le",
                IntBinOp::Gt => "ril_i64_gt",
                IntBinOp::Ge => "ril_i64_ge",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::I64Neg(v) => {
            assign(out, &format!("ril_i64_neg(r{})", v.0));
        }
        Instruction::U64WrapOp { op, left, right } => {
            let helper = match op {
                WrapBinOp::Add => "ril_u64_add",
                WrapBinOp::Sub => "ril_u64_sub",
                WrapBinOp::Mul => "ril_u64_mul",
                WrapBinOp::SatAdd => "ril_u64_sat_add",
                WrapBinOp::SatSub => "ril_u64_sat_sub",
                WrapBinOp::Rotl => "ril_u64_rotl",
                WrapBinOp::Rotr => "ril_u64_rotr",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::U64BitUnary { op, value } => {
            let helper = match op {
                BitUnaryOp::Clz => "ril_u64_clz",
                BitUnaryOp::Ctz => "ril_u64_ctz",
                BitUnaryOp::Popcount => "ril_u64_popcount",
                BitUnaryOp::Bswap => "ril_u64_bswap",
                BitUnaryOp::RevBits => "ril_u64_revbits",
            };
            assign(out, &format!("{helper}(r{})", value.0));
        }
        Instruction::FloatBinOp { op, left, right } => {
            let sym = match op {
                FloatBinOp::Add => "+",
                FloatBinOp::Sub => "-",
                FloatBinOp::Mul => "*",
                FloatBinOp::Div => "/",
            };
            assign(out, &format!("r{} {sym} r{}", left.0, right.0));
        }
        Instruction::FloatCmp { op, left, right } => {
            let sym = match op {
                FloatCmpOp::Eq => "==",
                FloatCmpOp::Ne => "!=",
                FloatCmpOp::Lt => "<",
                FloatCmpOp::Le => "<=",
                FloatCmpOp::Gt => ">",
                FloatCmpOp::Ge => ">=",
            };
            assign(
                out,
                &format!(
                    "(r{} {sym} r{}) ? RIL_TAG_TRUE : RIL_TAG_FALSE",
                    left.0, right.0
                ),
            );
        }
        Instruction::FloatUnaryOp { op, value } => {
            let v = value.0;
            let rhs = match op {
                FloatUnaryOp::Neg => format!("-r{v}"),
                FloatUnaryOp::Sqrt => format!("ril_f64_sqrt(r{v})"),
                FloatUnaryOp::Floor => format!("ril_f64_floor(r{v})"),
                FloatUnaryOp::Ceil => format!("ril_f64_ceil(r{v})"),
                FloatUnaryOp::Trunc => format!("ril_f64_trunc(r{v})"),
            };
            assign(out, &rhs);
        }
        Instruction::IntBinOp { op, left, right } => {
            let helper = match op {
                IntBinOp::Add => "ril_iadd",
                IntBinOp::Sub => "ril_isub",
                IntBinOp::Mul => "ril_imul",
                IntBinOp::Div => "ril_idiv",
                IntBinOp::Rem => "ril_irem",
                IntBinOp::BitAnd => "ril_iand",
                IntBinOp::BitOr => "ril_ior",
                IntBinOp::BitXor => "ril_ixor",
                IntBinOp::Shl => "ril_ishl",
                IntBinOp::Shr => "ril_ishr",
                IntBinOp::Eq => "ril_icmp_eq",
                IntBinOp::Ne => "ril_icmp_ne",
                IntBinOp::Lt => "ril_icmp_lt",
                IntBinOp::Le => "ril_icmp_le",
                IntBinOp::Gt => "ril_icmp_gt",
                IntBinOp::Ge => "ril_icmp_ge",
            };
            assign(out, &format!("{helper}(r{}, r{})", left.0, right.0));
        }
        Instruction::IntUnaryOp { op, value } => {
            let helper = match op {
                IntUnaryOp::Neg => "ril_ineg",
                IntUnaryOp::BitNot => "ril_ibitnot",
            };
            assign(out, &format!("{helper}(r{})", value.0));
        }
        Instruction::RefineSmallInt(v) | Instruction::I64ToU64(v) | Instruction::U64ToI64(v) => {
            assign(out, &format!("r{}", v.0));
        }
        Instruction::BoolNot(v) => {
            assign(
                out,
                &format!("(r{} == RIL_TAG_FALSE) ? RIL_TAG_TRUE : RIL_TAG_FALSE", v.0),
            );
        }
        Instruction::EqConst { value, constant } => {
            assign(
                out,
                &format!(
                    "(r{} == UINT64_C({constant})) ? RIL_TAG_TRUE : RIL_TAG_FALSE",
                    value.0
                ),
            );
        }
        Instruction::StackLoad(slot) => {
            assign(out, &format!("slot_{slot}"));
        }
        Instruction::StackStore { slot, value } => {
            let _ = writeln!(out, "    slot_{slot} = r{};", value.0);
            if dst_live {
                let _ = writeln!(out, "    r{d} = RIL_TAG_UNIT;");
            }
        }
        Instruction::StackArrayInit { count, elem } => {
            let Some(&sid) = stack_arr_ids.get(&(bid, iidx)) else {
                return Err(Diagnostic::unsupported("missing stack array declaration"));
            };
            let (kind, aux) = match elem {
                StackArrayElem::Value => ("RIL_KIND_ARRAY", "0u"),
                StackArrayElem::F64 => ("RIL_KIND_FLOAT_ARRAY", "0u"),
                StackArrayElem::U64 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_U64"),
                StackArrayElem::I64 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_I64"),
                StackArrayElem::U8 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_U8"),
                StackArrayElem::I8 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_I8"),
                StackArrayElem::U16 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_U16"),
                StackArrayElem::I16 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_I16"),
                StackArrayElem::U32 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_U32"),
                StackArrayElem::I32 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_I32"),
                StackArrayElem::F32 => ("RIL_KIND_PACKED_ARRAY", "RIL_PACKED_F32"),
            };
            let _ = writeln!(out, "    stk_vec_{sid}.header.next = NULL;");
            let _ = writeln!(out, "    stk_vec_{sid}.header.kind = {kind};");
            let _ = writeln!(out, "    stk_vec_{sid}.header.flags = RIL_FLAG_UNMANAGED;");
            let _ = writeln!(out, "    stk_vec_{sid}.header.age = 0u;");
            let _ = writeln!(out, "    stk_vec_{sid}.header.aux = {aux};");
            if *elem == StackArrayElem::F64 {
                let _ = writeln!(out, "    stk_vec_{sid}.ptr = stk_data_{sid};");
            } else {
                let _ = writeln!(
                    out,
                    "    stk_vec_{sid}.ptr = (uint64_t *)(void *)stk_data_{sid};"
                );
            }
            let _ = writeln!(out, "    stk_vec_{sid}.len = {count}u;");
            let _ = writeln!(out, "    stk_vec_{sid}.cap = {count}u;");
            assign(out, &format!("(uint64_t)(uintptr_t)&stk_vec_{sid}"));
        }
        Instruction::StackCompositeInit {
            kind,
            len,
            aux,
            ptr_mask,
        } => {
            let Some(&sid) = stack_arr_ids.get(&(bid, iidx)) else {
                return Err(Diagnostic::unsupported(
                    "missing stack composite declaration",
                ));
            };
            let has_nested = *ptr_mask != 0;
            let hdr_word = usize::from(has_nested);
            let (kind_c, write_len) = match kind {
                lang_mir::StackCompositeKind::Record => ("RIL_KIND_RECORD", true),
                lang_mir::StackCompositeKind::Tuple
                | lang_mir::StackCompositeKind::ScopedEnvironment(_) => ("RIL_KIND_TUPLE", true),
                lang_mir::StackCompositeKind::Tag => match len {
                    1 => ("RIL_KIND_TAG1", false),
                    2 => ("RIL_KIND_TAG2", false),
                    _ => ("RIL_KIND_TAG_N", true),
                },
            };
            if has_nested {
                let _ = writeln!(out, "    stk_comp_{sid}[0] = {ptr_mask}ULL;");
            }
            let flags_c = if has_nested {
                "(RIL_FLAG_UNMANAGED | RIL_FLAG_HAS_NESTED_PTRS)"
            } else {
                "RIL_FLAG_UNMANAGED"
            };
            if write_len {
                let _ = writeln!(out, "    {{");
                let _ = writeln!(
                    out,
                    "        RilSeqHeader _stk_seq = {{ {{ NULL, {kind_c}, {flags_c}, 0u, {aux}u }}, {len}u }};"
                );
                let _ = writeln!(
                    out,
                    "        ril_memcpy(&stk_comp_{sid}[{hdr_word}], &_stk_seq, sizeof(RilSeqHeader));"
                );
                let _ = writeln!(out, "    }}");
            } else {
                let _ = writeln!(out, "    {{");
                let _ = writeln!(
                    out,
                    "        RilHeader _stk_hdr = {{ NULL, {kind_c}, {flags_c}, 0u, {aux}u }};"
                );
                let _ = writeln!(
                    out,
                    "        ril_memcpy(&stk_comp_{sid}[{hdr_word}], &_stk_hdr, sizeof(RilHeader));"
                );
                let _ = writeln!(out, "    }}");
            }
            assign(
                out,
                &format!("(uint64_t)(uintptr_t)&stk_comp_{sid}[{hdr_word}]"),
            );
        }
        Instruction::StackSretBuf(_) => {
            let Some(&sid) = stack_arr_ids.get(&(bid, iidx)) else {
                return Err(Diagnostic::unsupported(
                    "missing stack sret buffer declaration",
                ));
            };
            assign(out, &format!("(uint64_t)(uintptr_t)stk_sret_{sid}"));
        }
        Instruction::StaticText(idx) => {
            assign(out, &format!("(uint64_t)(uintptr_t)&ril_rodata_str_{idx}"));
        }
        Instruction::StaticBytes(idx) => {
            assign(out, &format!("(uint64_t)(uintptr_t)&ril_rodata_{idx}"));
        }
        Instruction::Text(_) | Instruction::Bytes(_) => {
            let Some(name) = inline_blobs.get(&(fid, bid, iidx)) else {
                return Err(Diagnostic::unsupported("missing inline blob symbol"));
            };
            assign(out, &format!("(uint64_t)(uintptr_t)&{name}"));
        }
        Instruction::RuntimeCall { op, arguments } => {
            let callee = runtime_op_c_name(*op)?;
            let mut args = vec!["rt".to_owned()];
            for arg in arguments {
                args.push(format!("r{}", arg.0));
            }
            if op.meta().ret == lang_abi::ops::AbiTy::Void {
                let _ = writeln!(out, "    {callee}({});", args.join(", "));
                if dst_live {
                    let _ = writeln!(out, "    r{d} = RIL_TAG_UNIT;");
                }
            } else {
                assign(out, &format!("{callee}({})", args.join(", ")));
            }
        }
        Instruction::BoxF64(value) => {
            let Some(&sid) = stack_arr_ids.get(&(bid, iidx)) else {
                return Err(Diagnostic::unsupported("missing stack f64 declaration"));
            };
            let _ = writeln!(out, "    stk_f64_{sid}.header.next = NULL;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.kind = RIL_KIND_F64;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.flags = RIL_FLAG_UNMANAGED;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.age = 0u;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.aux = 0u;");
            let _ = writeln!(out, "    stk_f64_{sid}.value = r{};", value.0);
            assign(out, &format!("(uint64_t)(uintptr_t)&stk_f64_{sid}"));
        }
        Instruction::Integer(_)
        | Instruction::Float(_)
        | Instruction::BoxU64(_)
        | Instruction::BoxI64(_) => {
            return Err(Diagnostic::unsupported(format!(
                "GC-only instruction `{inst:?}` cannot be emitted by C11 backend"
            )));
        }
    }
    Ok(())
}

fn emit_jump_assignments(
    out: &mut String,
    func: &Function,
    target: BlockId,
    args: &[Register],
    read_regs: &BTreeSet<usize>,
) -> Result<(), Diagnostic> {
    let Some(tblock) = func.blocks.get(target.0) else {
        return Err(Diagnostic::unsupported(format!(
            "invalid jump target {target:?}"
        )));
    };
    let live_pairs: Vec<(Register, Register)> = tblock
        .params
        .iter()
        .copied()
        .zip(args.iter().copied())
        .filter(|(p, _)| read_regs.contains(&p.0))
        .collect();
    if live_pairs.is_empty() {
        return Ok(());
    }
    if live_pairs.len() == 1
        && let Some(&(param, arg)) = live_pairs.first()
    {
        if param != arg {
            let _ = writeln!(out, "    r{} = r{};", param.0, arg.0);
        }
        return Ok(());
    }
    // Parallel copy via scoped temps prevents clobbering cycles like `Jump(bb, [b, a])`.
    let _ = writeln!(out, "    {{");
    for (i, &(_, arg)) in live_pairs.iter().enumerate() {
        let ty = func.reg_types.get(arg.0).copied().unwrap_or(MirTy::Any);
        let _ = writeln!(out, "        {} _phi_{i} = r{};", c_reg_type(ty), arg.0);
    }
    for (i, &(param, _)) in live_pairs.iter().enumerate() {
        let _ = writeln!(out, "        r{} = _phi_{i};", param.0);
    }
    let _ = writeln!(out, "    }}");
    Ok(())
}

fn emit_terminator(
    out: &mut String,
    program: &Program,
    func: &Function,
    term: &Terminator,
    read_regs: &BTreeSet<usize>,
    c_fn_nounwind: &[bool],
) -> Result<(), Diagnostic> {
    match term {
        Terminator::Return(r) => {
            let _ = writeln!(out, "    return r{};", r.0);
        }
        Terminator::Jump(target, args) => {
            emit_jump_assignments(out, func, *target, args, read_regs)?;
            let _ = writeln!(out, "    goto bb_{};", target.0);
        }
        Terminator::Branch { condition, yes, no } => {
            let _ = writeln!(
                out,
                "    if (r{} == RIL_TAG_TRUE) goto bb_{}; else goto bb_{};",
                condition.0, yes.0, no.0
            );
        }
        Terminator::Unreachable => {
            let _ = writeln!(out, "    ril_unreachable();");
        }
        Terminator::Invoke {
            target,
            arguments,
            normal,
            unwind,
            cleanup,
            keep_result,
        } => {
            let (call_expr, callee_ret_f64, callee_nounwind) = match target {
                Target::Function(fid) => {
                    let Some(cf) = program.functions.get(fid.0) else {
                        return Err(Diagnostic::unsupported(format!("invalid callee {fid:?}")));
                    };
                    let mut args = vec!["rt".to_owned(), "RIL_TAG_UNIT".to_owned()];
                    for a in arguments {
                        args.push(format!("r{}", a.0));
                    }
                    (
                        format!("{}({})", cf.symbol, args.join(", ")),
                        cf.ret_abi.is_f64(),
                        c_fn_nounwind.get(fid.0).copied().unwrap_or(false),
                    )
                }
                Target::FunctionWithEnv {
                    function: fid,
                    environment,
                } => {
                    let Some(cf) = program.functions.get(fid.0) else {
                        return Err(Diagnostic::unsupported(format!("invalid callee {fid:?}")));
                    };
                    let mut args = vec!["rt".to_owned(), format!("r{}", environment.0)];
                    for a in arguments {
                        args.push(format!("r{}", a.0));
                    }
                    (
                        format!("{}({})", cf.symbol, args.join(", ")),
                        cf.ret_abi.is_f64(),
                        c_fn_nounwind.get(fid.0).copied().unwrap_or(false),
                    )
                }
                Target::Runtime(op) => {
                    let cname = runtime_op_c_name(*op)?;
                    let mut args = vec!["rt".to_owned()];
                    for a in arguments {
                        args.push(format!("r{}", a.0));
                    }
                    let meta = op.meta();
                    (
                        format!("{cname}({})", args.join(", ")),
                        meta.ret == lang_abi::ops::AbiTy::F64,
                        c_op_is_nounwind(*op),
                    )
                }
                Target::Foreign(fid) => {
                    let Some(ffn) = program.foreign_fns.get(fid.0) else {
                        return Err(Diagnostic::unsupported(format!(
                            "invalid foreign fn {fid:?}"
                        )));
                    };
                    if ffn.decl_target != "c" {
                        return Err(Diagnostic::unsupported(format!(
                            "C11 backend only supports `ffi(c)` foreign functions (found `{}`)",
                            ffn.decl_target
                        )));
                    }
                    let mut args = vec!["rt".to_owned()];
                    for a in arguments {
                        args.push(format!("r{}", a.0));
                    }
                    (
                        format!("{}({})", ffi::c_wrapper_symbol(ffn), args.join(", ")),
                        ffi::c_wrapper_returns_f64(ffn),
                        true,
                    )
                }
                Target::Indirect { .. } | Target::Draft(_) => {
                    return Err(Diagnostic::unsupported(
                        "indirect/draft invocation is unsupported on C11 zero-GC target",
                    ));
                }
            };

            let normal_param = if *keep_result {
                func.blocks
                    .get(normal.0)
                    .and_then(|b| b.params.first().copied())
                    .filter(|r| read_regs.contains(&r.0))
            } else {
                None
            };
            if *cleanup {
                let _ = writeln!(out, "    {{");
                let _ = writeln!(out, "        uint64_t _cl = ril_cleanup_enter(rt);");
                if let Some(res_reg) = normal_param {
                    let res_ty = func.reg_types.get(res_reg.0).copied().unwrap_or(MirTy::Any);
                    if (res_ty == MirTy::RawF64) == callee_ret_f64 {
                        let _ = writeln!(out, "        r{} = {call_expr};", res_reg.0);
                    } else if callee_ret_f64 {
                        let _ =
                            writeln!(out, "        r{} = ril_f64_to_u64({call_expr});", res_reg.0);
                    } else {
                        let _ =
                            writeln!(out, "        r{} = ril_u64_to_f64({call_expr});", res_reg.0);
                    }
                } else {
                    let _ = writeln!(out, "        (void){call_expr};");
                }
                let _ = writeln!(out, "        ril_cleanup_leave(rt, _cl);");
                let _ = writeln!(out, "    }}");
            } else if let Some(res_reg) = normal_param {
                let res_ty = func.reg_types.get(res_reg.0).copied().unwrap_or(MirTy::Any);
                if (res_ty == MirTy::RawF64) == callee_ret_f64 {
                    let _ = writeln!(out, "    r{} = {call_expr};", res_reg.0);
                } else if callee_ret_f64 {
                    let _ = writeln!(out, "    r{} = ril_f64_to_u64({call_expr});", res_reg.0);
                } else {
                    let _ = writeln!(out, "    r{} = ril_u64_to_f64({call_expr});", res_reg.0);
                }
            } else {
                let _ = writeln!(out, "    (void){call_expr};");
            }
            if (!callee_nounwind || *cleanup) && unwind != normal {
                let _ = writeln!(out, "    if (rt->unwinding) goto bb_{};", unwind.0);
            }
            let _ = writeln!(out, "    goto bb_{};", normal.0);
        }
    }
    Ok(())
}
