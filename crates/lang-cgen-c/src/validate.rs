//! Reachability analysis and strict zero-GC validation for `--target c`.

use std::collections::VecDeque;

use lang_mir::{Function, FunctionId, Instruction, MirTy, Program, Target, Terminator};
use lang_source::diag::Diagnostic;

/// Computes which MIR functions are reachable from `program.entry` and all `program.exports`.
pub(crate) fn reachable_functions(program: &Program) -> Vec<bool> {
    let n = program.functions.len();
    let mut visited = vec![false; n];
    if n == 0 {
        return visited;
    }
    let mut queue = VecDeque::new();
    let enqueue = |fid: FunctionId, vis: &mut [bool], q: &mut VecDeque<FunctionId>| {
        if let Some(slot) = vis.get_mut(fid.0)
            && !*slot
        {
            *slot = true;
            q.push_back(fid);
        }
    };
    if program.entry.0 < n {
        enqueue(program.entry, &mut visited, &mut queue);
    }
    for exp in &program.exports {
        enqueue(exp.function, &mut visited, &mut queue);
    }
    while let Some(fid) = queue.pop_front() {
        let Some(func) = program.functions.get(fid.0) else {
            continue;
        };
        let live_blocks = crate::emit::live_rpo(program, func);
        for bid in live_blocks {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                if let Instruction::FunctionAddress(target) = inst {
                    enqueue(*target, &mut visited, &mut queue);
                }
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                match target {
                    Target::Function(f) | Target::FunctionWithEnv { function: f, .. } => {
                        enqueue(*f, &mut visited, &mut queue);
                    }
                    Target::Indirect { .. }
                    | Target::Draft(_)
                    | Target::Runtime(_)
                    | Target::Foreign(_) => {}
                }
            }
        }
    }
    visited
}

fn is_os_host_op(op: lang_abi::ops::RuntimeOp) -> bool {
    matches!(
        op,
        lang_abi::ops::RuntimeOp::TimeNowNs
            | lang_abi::ops::RuntimeOp::TimeNowMs
            | lang_abi::ops::RuntimeOp::TimeSleepMs
            | lang_abi::ops::RuntimeOp::SysWriteBuf
            | lang_abi::ops::RuntimeOp::SysReadBuf
            | lang_abi::ops::RuntimeOp::SysFdOpen
            | lang_abi::ops::RuntimeOp::SysFdClose
            | lang_abi::ops::RuntimeOp::SysFdPoll
            | lang_abi::ops::RuntimeOp::SysFdIoctl
            | lang_abi::ops::RuntimeOp::SysExit
            | lang_abi::ops::RuntimeOp::AtomicAlloc
            | lang_abi::ops::RuntimeOp::AtomicFree
            | lang_abi::ops::RuntimeOp::ParAvailable
            | lang_abi::ops::RuntimeOp::MutexNew
            | lang_abi::ops::RuntimeOp::MutexLock
            | lang_abi::ops::RuntimeOp::MutexTryLock
            | lang_abi::ops::RuntimeOp::MutexUnlock
            | lang_abi::ops::RuntimeOp::MutexSet
            | lang_abi::ops::RuntimeOp::MutexFree
            | lang_abi::ops::RuntimeOp::ChanNew
            | lang_abi::ops::RuntimeOp::ChanSend
            | lang_abi::ops::RuntimeOp::ChanRecv
            | lang_abi::ops::RuntimeOp::ChanCloseTx
            | lang_abi::ops::RuntimeOp::ChanCloseRx
            | lang_abi::ops::RuntimeOp::RingSubmitRead
            | lang_abi::ops::RuntimeOp::RingSubmitWrite
            | lang_abi::ops::RuntimeOp::RingWait
            | lang_abi::ops::RuntimeOp::RingFinish
            | lang_abi::ops::RuntimeOp::RingCancel
    )
}

/// Validates that every reachable function in `program` is strictly zero-GC and supported by C11.
pub(crate) fn validate_program(
    program: &Program,
    freestanding: bool,
) -> Result<Vec<bool>, Diagnostic> {
    let reachable = reachable_functions(program);
    for (idx, &is_live) in reachable.iter().enumerate() {
        if !is_live {
            continue;
        }
        let Some(func) = program.functions.get(idx) else {
            continue;
        };
        validate_function(program, func, freestanding)?;
    }
    Ok(reachable)
}

fn validate_function(
    program: &Program,
    func: &Function,
    freestanding: bool,
) -> Result<(), Diagnostic> {
    for bid in crate::emit::live_rpo(program, func) {
        let Some(block) = func.blocks.get(bid.0) else {
            continue;
        };
        for (dst, inst) in &block.instructions {
            match inst {
                Instruction::Integer(_) => {
                    return Err(Diagnostic::unsupported(format!(
                        "C target forbids arbitrary-precision BigInt literal in `{}`",
                        func.name
                    )));
                }
                Instruction::Float(_) | Instruction::BoxU64(_) | Instruction::BoxI64(_) => {
                    return Err(Diagnostic::unsupported(format!(
                        "C target forbids heap-boxed scalar operation `{inst:?}` in `{}`",
                        func.name
                    )));
                }
                Instruction::IntToF64(arg) | Instruction::IntToF32(arg)
                    if !matches!(
                        func.reg_types.get(arg.0),
                        Some(MirTy::SmallInt | MirTy::IntU64 | MirTy::IntI64)
                    ) =>
                {
                    return Err(Diagnostic::unsupported(format!(
                        "C target requires statically proved machine int for IntToF64 in `{}`",
                        func.name
                    )));
                }
                Instruction::IntBinOp { op, left, right } => {
                    let is_eq = matches!(op, lang_mir::IntBinOp::Eq | lang_mir::IntBinOp::Ne);
                    let is_cmp = is_eq
                        || matches!(
                            op,
                            lang_mir::IntBinOp::Lt
                                | lang_mir::IntBinOp::Le
                                | lang_mir::IntBinOp::Gt
                                | lang_mir::IntBinOp::Ge
                        );
                    let lhs_ok = func.reg_types.get(left.0) == Some(&MirTy::SmallInt);
                    let rhs_ok = func.reg_types.get(right.0) == Some(&MirTy::SmallInt);
                    let dst_ok = is_cmp || func.reg_types.get(dst.0) == Some(&MirTy::SmallInt);
                    let ok = if is_eq {
                        lhs_ok || rhs_ok
                    } else {
                        lhs_ok && rhs_ok && dst_ok
                    };
                    if !ok {
                        return Err(Diagnostic::unsupported(format!(
                            "C target forbids BigInt-capable integer op `{inst:?}` in `{}`",
                            func.name
                        )));
                    }
                }
                Instruction::IntUnaryOp { value, .. } => {
                    let arg_ok = func.reg_types.get(value.0) == Some(&MirTy::SmallInt);
                    let dst_ok = func.reg_types.get(dst.0) == Some(&MirTy::SmallInt);
                    if !(arg_ok && dst_ok) {
                        return Err(Diagnostic::unsupported(format!(
                            "C target forbids BigInt-capable unary int op `{inst:?}` in `{}`",
                            func.name
                        )));
                    }
                }
                Instruction::RuntimeCall { op, .. } if freestanding && is_os_host_op(*op) => {
                    return Err(Diagnostic::unsupported(format!(
                        "freestanding C11 target forbids OS host operation `{op:?}` in `{}`",
                        func.name
                    )));
                }
                Instruction::RuntimeCall { op, .. } if !op.is_nogc_safe() => {
                    return Err(Diagnostic::unsupported(format!(
                        "C target forbids GC runtime op `{op:?}` in `{}`",
                        func.name
                    )));
                }
                _ => {}
            }
        }
        if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
            match target {
                Target::Function(_) | Target::FunctionWithEnv { .. } | Target::Foreign(_) => {}
                Target::Runtime(op) if freestanding && is_os_host_op(*op) => {
                    return Err(Diagnostic::unsupported(format!(
                        "freestanding C11 target forbids OS host call `{op:?}` in `{}`",
                        func.name
                    )));
                }
                Target::Runtime(op) if op.is_nogc_safe() => {}
                Target::Runtime(op) => {
                    return Err(Diagnostic::unsupported(format!(
                        "C target forbids GC runtime call `{op:?}` in `{}`",
                        func.name
                    )));
                }
                Target::Indirect { .. } | Target::Draft(_) => {
                    return Err(Diagnostic::unsupported(format!(
                        "C target forbids indirect/draft invocation in `{}`",
                        func.name
                    )));
                }
            }
        }
    }
    Ok(())
}
