//! Strict zero-GC and freestanding validation for `--target c` over `ProgramAnalysis::reachable`.

use lang_mir::{Function, Instruction, MirTy, Program, Target, Terminator, live_rpo};
use lang_source::diag::Diagnostic;

fn is_os_host_op(op: lang_abi::ops::RuntimeOp) -> bool {
    op.is_os_host()
}

/// Validates that every reachable function in `program` is strictly zero-GC and supported by C11.
pub(crate) fn validate_program(
    program: &Program,
    reachable: &[bool],
    freestanding: bool,
) -> Result<(), Diagnostic> {
    for (idx, &is_live) in reachable.iter().enumerate() {
        if !is_live {
            continue;
        }
        let Some(func) = program.functions.get(idx) else {
            continue;
        };
        validate_function(program, func, freestanding)?;
    }
    Ok(())
}

fn validate_function(
    program: &Program,
    func: &Function,
    freestanding: bool,
) -> Result<(), Diagnostic> {
    for bid in live_rpo(program, func) {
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
                        // Equality compares encoded words. A known immediate
                        // can never equal a boxed integer or a tag with a payload.
                        [left, right].iter().any(|reg| {
                            matches!(
                                func.reg_types.get(reg.0),
                                Some(MirTy::SmallInt | MirTy::Unit | MirTy::Bool)
                            )
                        })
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
                Instruction::RuntimeCall { op, .. } if !op.is_core_rt() => {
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
                Target::Runtime(op) if op.is_core_rt() => {}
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
