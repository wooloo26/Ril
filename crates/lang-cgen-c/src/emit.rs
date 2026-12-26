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

/// Returns blocks reachable from `BlockId(0)` ignoring dead unwind edges of `nounwind` callees.
pub(crate) fn live_rpo(program: &Program, func: &Function) -> Vec<BlockId> {
    let mut order = Vec::new();
    let mut visited = BTreeSet::new();
    let mut stack = vec![(BlockId(0), false)];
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
                        ..
                    } => {
                        stack.push((*normal, false));
                        let callee_nounwind = match target {
                            Target::Function(f) | Target::FunctionWithEnv { function: f, .. } => {
                                program.functions.get(f.0).is_some_and(|cf| cf.nounwind)
                            }
                            Target::Runtime(op) => op.meta().nounwind,
                            Target::Foreign(_) => true,
                            _ => false,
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

fn c_reg_type(ty: MirTy) -> &'static str {
    match ty {
        MirTy::RawF64 => "double",
        MirTy::RawF32 => "float",
        _ => "uint64_t",
    }
}

fn c_reg_zero(ty: MirTy) -> &'static str {
    match ty {
        MirTy::RawF64 => "0.0",
        MirTy::RawF32 => "0.0f",
        _ => "0",
    }
}

fn c_fn_proto(func: &Function) -> String {
    let ret = if func.ret_abi.is_f64() {
        "double"
    } else {
        "uint64_t"
    };
    let mut s = format!(
        "static {ret} {}(RilNogcRuntime *rt, uint64_t env",
        func.symbol
    );
    for i in 0..func.arity {
        let pty = if func
            .param_abi
            .get(i)
            .copied()
            .unwrap_or(ScalarAbi::Value)
            .is_f64()
        {
            "double"
        } else {
            "uint64_t"
        };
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
        RuntimeOp::SyncFence => "ril_sync_fence",
        RuntimeOp::AtomicInitStack => "ril_atomic_init_stack",
        RuntimeOp::AtomicAlloc => "ril_atomic_alloc",
        RuntimeOp::AtomicFree => "ril_atomic_free",
        RuntimeOp::AtomicLoad => "ril_atomic_load",
        RuntimeOp::AtomicStore => "ril_atomic_store",
        RuntimeOp::AtomicSwap => "ril_atomic_swap",
        RuntimeOp::AtomicFetchAdd => "ril_atomic_fetch_add",
        RuntimeOp::AtomicFetchSub => "ril_atomic_fetch_sub",
        RuntimeOp::AtomicCas => "ril_atomic_cas",
        RuntimeOp::AtomicFence => "ril_atomic_fence",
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
        RuntimeOp::RingSubmitRead => "ril_ring_submit_read",
        RuntimeOp::RingSubmitWrite => "ril_ring_submit_write",
        RuntimeOp::RingWait => "ril_ring_wait",
        RuntimeOp::RingFinish => "ril_ring_finish",
        RuntimeOp::RingCancel => "ril_ring_cancel",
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
        RuntimeOp::MathRoundF32Raw => "ril_math_round_f32_raw",
        RuntimeOp::MathPowF32Raw => "ril_math_pow_f32_raw",
        RuntimeOp::MathExpF32Raw => "ril_math_exp_f32_raw",
        RuntimeOp::MathLnF32Raw => "ril_math_ln_f32_raw",
        RuntimeOp::MathSinF32Raw => "ril_math_sin_f32_raw",
        RuntimeOp::MathCosF32Raw => "ril_math_cos_f32_raw",
        RuntimeOp::MathTanF32Raw => "ril_math_tan_f32_raw",
        RuntimeOp::MathAtan2F32Raw => "ril_math_atan2_f32_raw",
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
        RuntimeOp::SysArenaNew => "ril_sys_arena_new",
        RuntimeOp::SysArenaUsed => "ril_sys_arena_used",
        RuntimeOp::SysArenaCap => "ril_sys_arena_cap",
        RuntimeOp::SysArenaFree => "ril_sys_arena_free",
        RuntimeOp::SysWriteBuf => "ril_sys_write_buf",
        RuntimeOp::SysReadBuf => "ril_sys_read_buf",
        RuntimeOp::SysFdOpen => "ril_sys_fd_open",
        RuntimeOp::SysFdClose => "ril_sys_fd_close",
        RuntimeOp::SysFdPoll => "ril_sys_fd_poll",
        RuntimeOp::SysFdIoctl => "ril_sys_fd_ioctl",
        RuntimeOp::SysClzU32 => "ril_sys_clz_u32",
        RuntimeOp::SysCtzU32 => "ril_sys_ctz_u32",
        RuntimeOp::SysPopcountU32 => "ril_sys_popcount_u32",
        RuntimeOp::SysExit => "ril_sys_exit",
        RuntimeOp::TimeNowMs => "ril_time_now_ms",
        RuntimeOp::TimeNowNs => "ril_time_now_ns",
        RuntimeOp::TimeSleepMs => "ril_time_sleep_ms",
        RuntimeOp::FfiSameHandle => "ril_ffi_same_handle",
        RuntimeOp::Panic => "ril_panic",
        _ => {
            return Err(Diagnostic::unsupported(format!(
                "unsupported runtime op `{op:?}` in C11 backend"
            )));
        }
    })
}

fn emit_bytes_array(out: &mut String, name: &str, bytes: &[u8]) {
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
    let _ = writeln!(
        out,
        "static const RilStaticBytes {name} = {{ {{ NULL, RIL_KIND_STATIC_BYTES, RIL_FLAG_NON_GC, 0u, 0u }}, {name}_data, {}u }};",
        bytes.len()
    );
}

fn format_i64_literal(n: i64) -> String {
    if n == i64::MIN {
        "(-INT64_C(9223372036854775807) - 1)".to_owned()
    } else {
        format!("INT64_C({n})")
    }
}

pub(crate) fn emit_program(
    program: &Program,
    reachable: &[bool],
    decl_headers: &[(String, String)],
    runtime_header: &str,
    options: &CEmitOptions,
) -> Result<(String, Option<String>), Diagnostic> {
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
        let _ = writeln!(out, "#include \"ril_nogc_rt.h\"\n");
    }

    // Companion `decl c` contract headers & validating boundary wrappers.
    ffi::emit_c_target_wrappers(program, decl_headers, &mut out)?;

    // Collect static byte/text literals referenced by reachable functions.
    let mut inline_blobs: BTreeMap<(usize, usize, usize), String> = BTreeMap::new();
    let mut blob_idx = 0usize;
    for (idx, blob) in program.rodata.iter().enumerate() {
        let name = format!("ril_rodata_{idx}");
        emit_bytes_array(&mut out, &name, &blob.bytes);
    }
    for (fid, func) in program.functions.iter().enumerate() {
        if !reachable.get(fid).copied().unwrap_or(false) {
            continue;
        }
        for bid in live_rpo(program, func) {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (iidx, (_, inst)) in block.instructions.iter().enumerate() {
                if let Instruction::Text(bytes) | Instruction::Bytes(bytes) = inst {
                    let name = format!("ril_lit_{blob_idx}");
                    blob_idx += 1;
                    emit_bytes_array(&mut out, &name, bytes);
                    inline_blobs.insert((fid, bid.0, iidx), name);
                }
            }
        }
    }
    if !program.rodata.is_empty() || !inline_blobs.is_empty() {
        out.push('\n');
    }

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
            emit_function(&mut out, program, fid, func, &inline_blobs)?;
            out.push('\n');
        }
    }

    // Optional public library exports & header.
    let (hdr, wrappers) = header::emit_exports(program, options)?;
    out.push_str(&wrappers);

    // Executable `main()` entry wrapper.
    if options.is_executable {
        let Some(entry_fn) = program.functions.get(program.entry.0) else {
            return Err(Diagnostic::unsupported(
                "missing entry function for executable C target",
            ));
        };
        let _ = writeln!(out, "int main(void) {{");
        let _ = writeln!(out, "    RilNogcRuntime rt;");
        let _ = writeln!(out, "    ril_nogc_rt_init(&rt);");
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
        let _ = writeln!(out, "    ril_nogc_rt_destroy(&rt);");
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
) -> Result<(), Diagnostic> {
    let _ = writeln!(out, "/* {} */", func.name);
    let _ = writeln!(out, "{} {{", c_fn_proto(func));
    let _ = writeln!(out, "    (void)rt;");
    let _ = writeln!(out, "    (void)env;");

    // Collect live registers via fixpoint over reachable blocks (ignoring dead unwind edges)
    // so emitted C11 has zero `-Wunused-variable`, `-Wunused-but-set-variable`, or `-Wunused-label`.
    let rpo = live_rpo(program, func);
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
                            program.functions.get(f.0).is_some_and(|cf| cf.nounwind)
                        }
                        Target::Runtime(op) => op.meta().nounwind,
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
                    let _ = writeln!(out, "    uint64_t stk_comp_{sid}[{total_words}];");
                } else if let Instruction::StackSretBuf(bytes) = inst {
                    let sid = next_stk;
                    next_stk += 1;
                    stack_arr_ids.insert((bid.0, iidx), sid);
                    let words = ((*bytes as usize).div_ceil(8)).max(1);
                    let _ = writeln!(out, "    uint64_t stk_sret_{sid}[{words}];");
                } else if let Instruction::BoxF64(_) = inst {
                    let sid = next_stk;
                    next_stk += 1;
                    stack_arr_ids.insert((bid.0, iidx), sid);
                    let _ = writeln!(out, "    RilF64 stk_f64_{sid};");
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
            emit_terminator(out, program, func, term, &read_regs)?;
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
                Some(MirTy::IntU64) => format!("(double)r{}", v.0),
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
                Some(MirTy::IntU64) => format!("(float)r{}", v.0),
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
            let _ = writeln!(out, "    stk_vec_{sid}.header.flags = RIL_FLAG_NON_GC;");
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
                lang_mir::StackCompositeKind::Tuple => ("RIL_KIND_TUPLE", true),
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
                "(RIL_FLAG_NON_GC | RIL_FLAG_HAS_NESTED_PTRS)"
            } else {
                "RIL_FLAG_NON_GC"
            };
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
            if write_len {
                let _ = writeln!(out, "    stk_comp_{sid}[{}] = {len}u;", hdr_word + 2);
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
        Instruction::StaticText(idx) | Instruction::StaticBytes(idx) => {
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
            assign(out, &format!("{callee}({})", args.join(", ")));
        }
        Instruction::BoxF64(value) => {
            let Some(&sid) = stack_arr_ids.get(&(bid, iidx)) else {
                return Err(Diagnostic::unsupported("missing stack f64 declaration"));
            };
            let _ = writeln!(out, "    stk_f64_{sid}.header.next = NULL;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.kind = RIL_KIND_F64;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.flags = RIL_FLAG_NON_GC;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.age = 0u;");
            let _ = writeln!(out, "    stk_f64_{sid}.header.aux = 0u;");
            let _ = writeln!(
                out,
                "    stk_f64_{sid}.bits = ril_f64_to_u64(r{});",
                value.0
            );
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
                        cf.nounwind,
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
                        cf.nounwind,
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
                        meta.nounwind,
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
                            "C11 backend only supports `decl c` foreign functions (found `{}`)",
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
