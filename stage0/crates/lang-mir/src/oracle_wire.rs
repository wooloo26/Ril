//! Canonical JSON wire exporter for Lean 4 MIR Translation Validation (`formal/HornOracle.lean`
//! `mir-stack-escape` mode <-> `formal/AccessModel/StackEscape.lean`).
//!
//! Bridges the real lowered `lang_mir::Program` directly to the verified Lean 4 stack-escape
//! checker with exact semantic parity to `crates/lang-mir/src/verify.rs`:
//! 1. **CFG reachability parity (Gap 1)**: prunes dead unwind edges of statically `nounwind`
//!    callees/runtime ops by collapsing `unwind := normal`, matching `analysis::live_rpo`.
//! 2. **GC-container store parity (Gap 2)**: emits synthetic `gc_store(val)` wire instructions
//!    for every value checked by `verify_mem_contracts::check_no_stack_in_gc` across both
//!    straight-line `Instruction::RuntimeCall` and block-splitting `Terminator::Invoke`.

use lang_abi::ops::RuntimeOp;
use serde::{Deserialize, Serialize};

use super::{
    Block, Function, Instruction, MemDomain, MemPolicy, Program, Register, Target, Terminator,
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireMirProgram {
    pub callee_sret_bytes: Vec<usize>,
    pub functions: Vec<WireMirFn>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireMirFn {
    pub id: usize,
    pub name: String,
    pub policy: String,
    pub sret_bytes: usize,
    pub reg_domains: Vec<String>,
    pub blocks: Vec<WireMirBlock>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireMirBlock {
    pub params: Vec<usize>,
    pub insts: Vec<(usize, WireMirInst)>,
    pub term: WireMirTerminator,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireMirInst {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub op: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<usize>,
}

impl WireMirInst {
    fn simple(kind: &str) -> Self {
        Self {
            kind: kind.to_owned(),
            op: None,
            slot: None,
            value: None,
        }
    }

    fn runtime_call(op: RuntimeOp) -> Self {
        Self {
            kind: "runtime_call".to_owned(),
            op: Some(encode_stack_runtime_op(op).to_owned()),
            slot: None,
            value: None,
        }
    }

    fn stack_load(slot: usize) -> Self {
        Self {
            kind: "stack_load".to_owned(),
            op: None,
            slot: Some(slot),
            value: None,
        }
    }

    fn stack_store(slot: usize, value: usize) -> Self {
        Self {
            kind: "stack_store".to_owned(),
            op: None,
            slot: Some(slot),
            value: Some(value),
        }
    }

    fn gc_store(value: usize) -> Self {
        Self {
            kind: "gc_store".to_owned(),
            op: None,
            slot: None,
            value: Some(value),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireMirCallTarget {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub op: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireMirTerminator {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub args: Option<Vec<usize>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cond: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub yes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub no: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call_target: Option<WireMirCallTarget>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub normal: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unwind: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub keep_result: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reg: Option<usize>,
}

impl WireMirTerminator {
    fn unreachable() -> Self {
        Self {
            kind: "unreachable".to_owned(),
            target: None,
            args: None,
            cond: None,
            yes: None,
            no: None,
            call_target: None,
            normal: None,
            unwind: None,
            keep_result: None,
            reg: None,
        }
    }
}

const fn encode_policy(policy: MemPolicy) -> &'static str {
    match policy {
        MemPolicy::StrictFlat => "strict_flat",
        MemPolicy::StrictArena => "strict_arena",
        MemPolicy::InferredUnmanaged => "inferred_unmanaged",
        MemPolicy::Managed => "managed",
    }
}

const fn encode_domain(domain: MemDomain) -> &'static str {
    match domain {
        MemDomain::Scalar => "scalar",
        MemDomain::Stack => "stack",
        MemDomain::Arena => "arena",
        MemDomain::ManualBuf => "manual_buf",
        MemDomain::Static => "static_data",
        MemDomain::GcHeap => "gc_heap",
        MemDomain::Any => "any",
    }
}

const fn encode_stack_runtime_op(op: RuntimeOp) -> &'static str {
    match op {
        RuntimeOp::SretCopy => "sret_copy",
        RuntimeOp::ArraySplitView => "array_split_view",
        RuntimeOp::SliceViewFromBytes => "slice_view_from_bytes",
        RuntimeOp::SliceViewFromSysBuf => "slice_view_from_sys_buf",
        _ => "other",
    }
}

/// Exact mirror of `verify_mem_contracts::check_no_stack_in_gc` in `crates/lang-mir/src/verify.rs`:
/// appends every value operand stored into a GC-managed object as a synthetic `gc_store(val)`.
fn collect_gc_store_values(
    func: &Function,
    op: RuntimeOp,
    args: &[Register],
    out: &mut Vec<Register>,
) {
    let dom_of = |r: Register| func.reg_domains.get(r.0).copied().unwrap_or(MemDomain::Any);
    match op {
        RuntimeOp::Record1
        | RuntimeOp::Record2
        | RuntimeOp::Record3
        | RuntimeOp::Record4
        | RuntimeOp::Tag1
        | RuntimeOp::Tag2
        | RuntimeOp::Tag3
        | RuntimeOp::Tag4 => {
            out.extend(args.iter().skip(1).copied());
        }
        RuntimeOp::Tuple1 | RuntimeOp::Tuple2 | RuntimeOp::Tuple3 | RuntimeOp::Tuple4 => {
            out.extend(args.iter().copied());
        }
        RuntimeOp::Closure => {
            if let [_, _, env] = args {
                out.push(*env);
            }
        }
        RuntimeOp::RecordSet | RuntimeOp::Store => {
            if let [container, _, val] = args
                && dom_of(*container) == MemDomain::GcHeap
            {
                out.push(*val);
            }
        }
        RuntimeOp::Append => {
            if let [container, val] = args
                && dom_of(*container) == MemDomain::GcHeap
            {
                out.push(*val);
            }
        }
        _ => {}
    }
}

fn export_block(program: &Program, func: &Function, block: &Block) -> WireMirBlock {
    let synthetic_dst = func.registers;
    let mut insts = Vec::with_capacity(block.instructions.len());
    let mut gc_vals = Vec::new();
    for &(dst, ref inst) in &block.instructions {
        let wire_inst = match inst {
            Instruction::StackCompositeInit { .. } => WireMirInst::simple("stack_composite_init"),
            Instruction::StackArrayInit { .. } => WireMirInst::simple("stack_array_init"),
            Instruction::StackSretBuf(_) => WireMirInst::simple("stack_sret_buf"),
            Instruction::BoxF64(_) => WireMirInst::simple("box_f64"),
            Instruction::RuntimeCall { op, arguments } => {
                gc_vals.clear();
                collect_gc_store_values(func, *op, arguments, &mut gc_vals);
                for &val in &gc_vals {
                    insts.push((synthetic_dst, WireMirInst::gc_store(val.0)));
                }
                WireMirInst::runtime_call(*op)
            }
            Instruction::StackLoad(slot) => WireMirInst::stack_load(*slot),
            Instruction::StackStore { slot, value } => WireMirInst::stack_store(*slot, value.0),
            _ => WireMirInst::simple("other"),
        };
        insts.push((dst.0, wire_inst));
    }

    let term = match &block.terminator {
        None | Some(Terminator::Unreachable) => WireMirTerminator::unreachable(),
        Some(Terminator::Jump(target, args)) => WireMirTerminator {
            kind: "jump".to_owned(),
            target: Some(target.0),
            args: Some(args.iter().map(|r| r.0).collect()),
            ..WireMirTerminator::unreachable()
        },
        Some(Terminator::Branch { condition, yes, no }) => WireMirTerminator {
            kind: "branch".to_owned(),
            cond: Some(condition.0),
            yes: Some(yes.0),
            no: Some(no.0),
            ..WireMirTerminator::unreachable()
        },
        Some(Terminator::Invoke {
            target,
            arguments,
            normal,
            unwind,
            cleanup,
            keep_result,
        }) => {
            if let Target::Runtime(op) = target {
                gc_vals.clear();
                collect_gc_store_values(func, *op, arguments, &mut gc_vals);
                for &val in &gc_vals {
                    insts.push((synthetic_dst, WireMirInst::gc_store(val.0)));
                }
            }
            // Exact mirror of `analysis::live_rpo` nounwind pruning (Gap 1).
            let callee_nounwind = !*cleanup
                && match target {
                    Target::Function(f) | Target::FunctionWithEnv { function: f, .. } => {
                        program.functions.get(f.0).is_some_and(|cf| cf.nounwind)
                    }
                    Target::Runtime(op) => op.is_nounwind(),
                    Target::Foreign(_) => true,
                    Target::Indirect { .. } | Target::Draft(_) => false,
                };
            let eff_unwind = if callee_nounwind { *normal } else { *unwind };
            let call_target = match target {
                Target::Runtime(op) => WireMirCallTarget {
                    kind: "runtime".to_owned(),
                    op: Some(encode_stack_runtime_op(*op).to_owned()),
                    callee: None,
                },
                Target::Function(fid) | Target::FunctionWithEnv { function: fid, .. } => {
                    WireMirCallTarget {
                        kind: "fn_call".to_owned(),
                        op: None,
                        callee: Some(fid.0),
                    }
                }
                Target::Draft(_) | Target::Foreign(_) | Target::Indirect { .. } => {
                    WireMirCallTarget {
                        kind: "other".to_owned(),
                        op: None,
                        callee: None,
                    }
                }
            };
            WireMirTerminator {
                kind: "invoke".to_owned(),
                args: Some(arguments.iter().map(|r| r.0).collect()),
                call_target: Some(call_target),
                normal: Some(normal.0),
                unwind: Some(eff_unwind.0),
                keep_result: Some(*keep_result),
                ..WireMirTerminator::unreachable()
            }
        }
        Some(Terminator::Return(reg)) => WireMirTerminator {
            kind: "ret".to_owned(),
            reg: Some(reg.0),
            ..WireMirTerminator::unreachable()
        },
    };

    WireMirBlock {
        params: block.params.iter().map(|r| r.0).collect(),
        insts,
        term,
    }
}

fn export_fn(program: &Program, id: usize, func: &Function) -> WireMirFn {
    WireMirFn {
        id,
        name: func.name.clone(),
        policy: encode_policy(func.mem_policy).to_owned(),
        sret_bytes: func.sret_bytes as usize,
        reg_domains: func
            .reg_domains
            .iter()
            .map(|&d| encode_domain(d).to_owned())
            .collect(),
        blocks: func
            .blocks
            .iter()
            .map(|b| export_block(program, func, b))
            .collect(),
    }
}

/// Exports all reachable functions of `program` (matching `verify_mem_contracts`) to the
/// Lean 4 `horn-oracle mir-stack-escape` JSON wire schema.
pub fn export_program_reachable(program: &Program) -> WireMirProgram {
    let reachable = crate::analysis::reachable_functions(program);
    let callee_sret_bytes = program
        .functions
        .iter()
        .map(|f| f.sret_bytes as usize)
        .collect();
    let functions = program
        .functions
        .iter()
        .enumerate()
        .filter(|(idx, _)| reachable.get(*idx).copied().unwrap_or(false))
        .map(|(idx, func)| export_fn(program, idx, func))
        .collect();
    WireMirProgram {
        callee_sret_bytes,
        functions,
    }
}

/// Exports every function of `program` unconditionally (useful for synthetic MIR test programs).
pub fn export_program_all(program: &Program) -> WireMirProgram {
    let callee_sret_bytes = program
        .functions
        .iter()
        .map(|f| f.sret_bytes as usize)
        .collect();
    let functions = program
        .functions
        .iter()
        .enumerate()
        .map(|(idx, func)| export_fn(program, idx, func))
        .collect();
    WireMirProgram {
        callee_sret_bytes,
        functions,
    }
}

#[cfg(test)]
mod tests {
    use lang_source::target::{CompileTarget, NoProfile};

    use super::*;
    use crate::{BlockId, FunctionId, MirTy, ScalarAbi, StackCompositeKind};

    fn empty_program(functions: Vec<Function>) -> Program {
        Program {
            target: CompileTarget::Native,
            no: NoProfile::NONE,
            target_triple: None,
            entry: FunctionId(0),
            functions,
            source_locs: Vec::new(),
            rodata: Vec::new(),
            tag_names: Vec::new(),
            record_shapes: Vec::new(),
            foreign_fns: Vec::new(),
            exports: Vec::new(),
            statics: Vec::new(),
            interrupts: Vec::new(),
        }
    }

    #[test]
    fn oracle_wire_prunes_nounwind_edges_and_emits_gc_stores_and_roundtrips() {
        let mut callee = Function {
            name: "pure_helper".to_owned(),
            symbol: "pure_helper".to_owned(),
            source_loc: None,
            arity: 0,
            param_abi: Vec::new(),
            wide_int_params: Vec::new(),
            ret_abi: ScalarAbi::Value,
            registers: 1,
            reg_types: vec![MirTy::Unit],
            reg_domains: vec![MemDomain::Scalar],
            stack_slots: Vec::new(),
            inline_always: false,
            nounwind: true,
            sret_bytes: 0,
            pending_sret_bytes: 0,
            mem_policy: MemPolicy::InferredUnmanaged,
            draft_root_shapes: Vec::new(),
            blocks: vec![Block {
                params: Vec::new(),
                instructions: vec![(Register(0), Instruction::Handle(0))],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        };
        callee.sret_bytes = 24;

        let main_fn = Function {
            name: "main".to_owned(),
            symbol: "main".to_owned(),
            source_loc: None,
            arity: 0,
            param_abi: Vec::new(),
            wide_int_params: Vec::new(),
            ret_abi: ScalarAbi::Value,
            registers: 3,
            reg_types: vec![MirTy::Array, MirTy::Obj, MirTy::Unit],
            reg_domains: vec![MemDomain::GcHeap, MemDomain::Stack, MemDomain::Scalar],
            stack_slots: Vec::new(),
            inline_always: false,
            nounwind: false,
            sret_bytes: 0,
            pending_sret_bytes: 0,
            mem_policy: MemPolicy::Managed,
            draft_root_shapes: Vec::new(),
            blocks: vec![
                Block {
                    params: Vec::new(),
                    instructions: vec![
                        (
                            Register(0),
                            Instruction::RuntimeCall {
                                op: RuntimeOp::ArrayNew,
                                arguments: Vec::new(),
                            },
                        ),
                        (
                            Register(1),
                            Instruction::StackCompositeInit {
                                kind: StackCompositeKind::Tuple,
                                len: 1,
                                aux: 0,
                                ptr_mask: 0,
                            },
                        ),
                    ],
                    terminator: Some(Terminator::Invoke {
                        target: Target::Function(FunctionId(1)),
                        arguments: Vec::new(),
                        normal: BlockId(1),
                        unwind: BlockId(2),
                        cleanup: false,
                        keep_result: false,
                    }),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Invoke {
                        target: Target::Runtime(RuntimeOp::Append),
                        arguments: vec![Register(0), Register(1)],
                        normal: BlockId(2),
                        unwind: BlockId(2),
                        cleanup: false,
                        keep_result: false,
                    }),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: vec![(Register(2), Instruction::Handle(0))],
                    terminator: Some(Terminator::Return(Register(2))),
                    source_loc: None,
                },
            ],
        };

        let prog = empty_program(vec![main_fn, callee]);
        let wire = export_program_reachable(&prog);
        assert_eq!(wire.callee_sret_bytes, vec![0, 24]);
        assert_eq!(wire.functions.len(), 2);
        // Gap 1: nounwind callee collapses `unwind` (2) -> `normal` (1).
        assert_eq!(wire.functions[0].blocks[0].term.normal, Some(1));
        assert_eq!(wire.functions[0].blocks[0].term.unwind, Some(1));
        // Gap 2: `Invoke(Runtime(Append), [GcHeap, Stack])` emits synthetic `gc_store(1)`.
        assert!(
            wire.functions[0].blocks[1]
                .insts
                .iter()
                .any(|(_, i)| i.kind == "gc_store" && i.value == Some(1))
        );
        // JSON roundtrip.
        let json = serde_json::to_string(&wire).expect("serialize WireMirProgram");
        let decoded: WireMirProgram =
            serde_json::from_str(&json).expect("deserialize WireMirProgram");
        assert_eq!(wire, decoded);
    }
}
