//! Unified whole-program MIR reachability, runtime feature slicing, and runtime profile analysis.
//!
//! Single source of truth consumed by `lang-mir` (`verify_mem_contracts`), `lang-cgen-native`
//! (Cranelift AOT/JIT runtime selection), and `lang-cgen-c` (C11 validation & header slicing).

use std::collections::{BTreeSet, VecDeque};

use lang_abi::features::RuntimeFeatures;

use crate::{
    BlockId, Function, FunctionId, Instruction, IntBinOp, IntUnaryOp, MirTy, Program, Register,
    Target, Terminator,
};

/// Selected native runtime library profile for a lowered MIR `Program`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RuntimeProfile {
    /// Core zero-GC runtime (`lang-rt-core` / `liblrt_core.a`): no GC, no BigInt, no `corosensei`.
    Core,
    /// Full managed runtime (`lang-rt` / `liblrt.a`): Immix GC + BigInt + `corosensei` + core interop.
    Managed,
}

/// Whole-program MIR facts computed once over reachable functions and live CFG blocks.
#[derive(Clone, Debug)]
pub struct ProgramAnalysis {
    /// Bitset of `FunctionId`s reachable from `program.entry` and `program.exports` via `live_rpo`.
    pub reachable: Vec<bool>,
    /// Transitive embedded runtime feature mask required by reachable functions.
    pub features: RuntimeFeatures,
    /// Selected native runtime profile (`Core` vs `Managed`).
    pub runtime_profile: RuntimeProfile,
}

impl ProgramAnalysis {
    /// Computes reachability, required runtime features, and runtime profile in one coherent pass.
    pub fn compute(program: &Program) -> Self {
        let reachable = reachable_functions(program);
        let features = crate::features::required_runtime_features(program, Some(&reachable));
        let runtime_profile = if program_is_pure_core(program, &reachable) {
            RuntimeProfile::Core
        } else {
            RuntimeProfile::Managed
        };
        Self {
            reachable,
            features,
            runtime_profile,
        }
    }

    pub const fn uses_core_runtime(&self) -> bool {
        matches!(self.runtime_profile, RuntimeProfile::Core)
    }
}

/// Returns blocks reachable from `BlockId(0)` in reverse post-order, pruning dead unwind edges
/// of statically `nounwind` callees and runtime operations.
pub fn live_rpo(program: &Program, func: &Function) -> Vec<BlockId> {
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
                        cleanup,
                        ..
                    } => {
                        stack.push((*normal, false));
                        let callee_nounwind = !*cleanup
                            && match target {
                                Target::Function(f)
                                | Target::FunctionWithEnv { function: f, .. } => {
                                    program.functions.get(f.0).is_some_and(|cf| cf.nounwind)
                                }
                                Target::Runtime(op) => op.is_nounwind(),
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

/// Returns the bitset of `FunctionId`s reachable from `program.entry` and `program.exports`,
/// traversing only `live_rpo` blocks (so dead unwind pads do not pull in unreachable callees).
pub fn reachable_functions(program: &Program) -> Vec<bool> {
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
    for isr in &program.interrupts {
        enqueue(isr.function, &mut visited, &mut queue);
    }
    while let Some(fid) = queue.pop_front() {
        let Some(func) = program.functions.get(fid.0) else {
            continue;
        };
        for bid in live_rpo(program, func) {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                if let Instruction::FunctionAddress(target) = inst {
                    enqueue(*target, &mut visited, &mut queue);
                }
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator
                && let Target::Function(callee)
                | Target::FunctionWithEnv {
                    function: callee, ..
                } = target
            {
                enqueue(*callee, &mut visited, &mut queue);
            }
        }
    }
    visited
}

fn is_nonzero_smallint_const(function: &Function, reg: Register) -> bool {
    for block in &function.blocks {
        for &(dst, ref inst) in &block.instructions {
            if dst == reg {
                return matches!(inst, Instruction::ConstSmallInt(k) if *k != 0);
            }
        }
    }
    false
}

/// Returns `true` when `IntBinOp` / `IntUnaryOp` compiles to pure inline `SmallInt` machine
/// instructions with zero BigInt slow path and zero GC safepoint.
pub fn int_op_is_small_inline(function: &Function, dst: Register, inst: &Instruction) -> bool {
    match inst {
        Instruction::IntBinOp { op, left, right } => {
            let both_small = function.reg_types.get(left.0) == Some(&MirTy::SmallInt)
                && function.reg_types.get(right.0) == Some(&MirTy::SmallInt);
            let res_small = function.reg_types.get(dst.0) == Some(&MirTy::SmallInt);
            match op {
                IntBinOp::Eq
                | IntBinOp::Ne
                | IntBinOp::Lt
                | IntBinOp::Le
                | IntBinOp::Gt
                | IntBinOp::Ge
                | IntBinOp::BitAnd
                | IntBinOp::BitOr
                | IntBinOp::BitXor => both_small,
                IntBinOp::Add | IntBinOp::Sub | IntBinOp::Mul | IntBinOp::Shl | IntBinOp::Shr => {
                    both_small && res_small
                }
                IntBinOp::Div | IntBinOp::Rem => {
                    both_small && res_small && is_nonzero_smallint_const(function, *right)
                }
            }
        }
        Instruction::IntUnaryOp { op, value } => {
            let arg_small = function.reg_types.get(value.0) == Some(&MirTy::SmallInt);
            let res_small = function.reg_types.get(dst.0) == Some(&MirTy::SmallInt);
            match op {
                IntUnaryOp::BitNot => arg_small,
                IntUnaryOp::Neg => arg_small && res_small,
            }
        }
        _ => true,
    }
}

fn program_is_pure_core(program: &Program, reachable: &[bool]) -> bool {
    for (idx, &is_live) in reachable.iter().enumerate() {
        if !is_live {
            continue;
        }
        let Some(func) = program.functions.get(idx) else {
            return false;
        };
        for bid in live_rpo(program, func) {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (dst, inst) in &block.instructions {
                match inst {
                    Instruction::Float(_)
                    | Instruction::BoxU64(_)
                    | Instruction::BoxI64(_)
                    | Instruction::Integer(_) => return false,
                    Instruction::IntToF64(arg) | Instruction::IntToF32(arg)
                        if !matches!(
                            func.reg_types.get(arg.0),
                            Some(
                                MirTy::SmallInt
                                    | MirTy::IntU32
                                    | MirTy::IntI32
                                    | MirTy::IntU64
                                    | MirTy::IntI64
                            )
                        ) =>
                    {
                        return false;
                    }
                    Instruction::IntBinOp { .. } | Instruction::IntUnaryOp { .. }
                        if !int_op_is_small_inline(func, *dst, inst) =>
                    {
                        return false;
                    }
                    Instruction::RuntimeCall { op, .. } if !op.is_core_rt() => return false,
                    _ => {}
                }
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                match target {
                    Target::Function(_) | Target::FunctionWithEnv { .. } | Target::Foreign(_) => {}
                    Target::Runtime(op) if op.is_core_rt() => {}
                    Target::Runtime(_) | Target::Draft(_) | Target::Indirect { .. } => {
                        return false;
                    }
                }
            }
        }
    }
    true
}
