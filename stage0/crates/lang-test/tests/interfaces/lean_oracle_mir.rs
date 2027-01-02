#![allow(clippy::expect_used, clippy::panic)]

use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
};

use lang_driver::{CompileOptions, Compiler, Driver};
use lang_mir::{
    Block, BlockId, Function, FunctionId, Instruction, MemDomain, MemPolicy, MirTy, Program,
    Register, RuntimeOp, ScalarAbi, StackCompositeKind, Target, Terminator,
    oracle_wire::{WireMirProgram, export_program_all, export_program_reachable},
    verify_mem_contracts,
};
use lang_source::target::{CompileTarget, NoProfile};
use lang_test::{CaseMode, Stage, Unit, VirtualPackage};
use serde::Deserialize;

use super::lean_oracle::{query, require_horn_oracle};

#[derive(Debug, Deserialize)]
struct LeanMirVerdict {
    id: usize,
    name: String,
    stack_escape_ok: bool,
    managed_gc_stores_ok: bool,
    strict_arena_ok: bool,
}

fn check_mir_with_lean(oracle: &OsStr, wire_json: &[u8]) -> Result<Vec<LeanMirVerdict>, String> {
    let output = query(oracle, "mir-stack-escape", wire_json).map_err(|e| e.to_string())?;
    serde_json::from_slice(&output).map_err(|e| e.to_string())
}

fn check_mir_batch_with_lean(
    oracle: &OsStr,
    wire_json: &[u8],
) -> Result<Vec<Vec<LeanMirVerdict>>, String> {
    let output = query(oracle, "mir-stack-escape-batch", wire_json).map_err(|e| e.to_string())?;
    serde_json::from_slice(&output).map_err(|e| e.to_string())
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn compiled_mir_programs_agree_with_lean_stack_escape_oracle() {
    let oracle = require_horn_oracle();

    let programs: [(&str, &str); 4] = [
        (
            "managed_derive_and_closures",
            r#"
type Point = .{ x: int, y: f64 }

fn bump(p: Point) -> Point {
    p |> derive(d) { d.x = d.x + 1; d.y = d.y + 0.5 }
}

fn fresh_loop(n: Nat) -> int {
    var acc = 0
    per 0..n as i {
        let p = Point.{ x: i, y: 1.0 }
        let q = p |> derive(d) { d.x = d.x * 2 }
        acc += q.x
    }
    acc
}

fn main() -> () {
    let p0 = Point.{ x: 5, y: 1.5 }
    let p1 = bump(p0)
    let _ = p1.x + fresh_loop(4)
}
"#,
        ),
        (
            "strict_flat_sret_and_stack_arrays",
            r#"
@no(gc)
use std/bits
use std/core::U32

type Vec2 = .{ x: U32, y: U32 }

fn make_vec(a: U32, b: U32) -> Vec2 {
    Vec2.{ x: a, y: b }
}

fn sum_local(v: Vec2) -> U32 {
    let xs: []U32 = [1, 2, 3, 4]
    var acc: U32 = 0
    per xs as x {
        acc = Bits::wrapping_add_u32(acc, x)
    }
    Bits::wrapping_add_u32(acc, Bits::wrapping_add_u32(v.x, v.y))
}

fn main() -> () {
    let v = make_vec(3, 4)
    let _ = sum_local(v)
}
"#,
        ),
        (
            "strict_arena_scoped_and_inferred_unmanaged",
            r#"
use std/bits
use std/sys
use std/core::U32

fn pure_add(a: U32, b: U32) -> U32 {
    Bits::wrapping_add_u32(a, b)
}

fn arena_work() @no(gc) -> !<U32, Sys::AllocError> {
    Sys::Arena::scoped(1024, \ref _ -> {
        let mut xs: []U32 = Array::with_capacity(4)
        Array::push(mut xs, 10)
        Array::push(mut xs, 20)
        var sum: U32 = 0
        per ref xs as v {
            sum = Bits::wrapping_add_u32(sum, v)
        }
        sum
    })
}

fn main() -> () {
    let base = pure_add(7, 8)
    let _ = match arena_work() {
        Ok(v) -> Bits::wrapping_add_u32(base, v)
        Err(_) -> base
    }
}
"#,
        ),
        (
            "interproc_stack_promote_win1_win2_win3",
            r#"
use std/core::I32

type Cfg = .{ scale: int, bias: f64 }
type Acc = .{ var total: int, var count: int }

fn sum_rec(c: Cfg, n: Nat) -> int
where recur(n)
{
    if n == 0 {
        if c.bias == 2.0 { 2 } else { 0 }
    } else {
        c.scale * n + sum_rec(c, n - 1)
    }
}

mut fn bump_acc(mut a: Acc, d: int) -> () {
    a.total += d
    a.count += 1
}

fn first_pos(xs: []I32) -> ?I32 {
    per xs as x {
        if x > 0 { return Some(x) }
    }
    None
}

fn main() -> () {
    let cfg = Cfg.{ scale: 3, bias: 2.0 }
    let r1 = sum_rec(cfg, 4)
    let mut a = Acc.{ var total: 10, var count: 0 }
    bump_acc(mut a, 5)
    let fixed: []I32 = [0, -1, 7]
    let f = first_pos(fixed) ?? 0
    let _ = r1 + a.total + a.count + f
}
"#,
        ),
    ];

    let mut total_checked_fns = 0usize;
    for (name, source) in programs {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

        for opt_stack_promote in [false, true] {
            let mir = Driver
                .with_options(CompileOptions {
                    opt_stack_promote,
                    ..CompileOptions::default()
                })
                .lower(&pkg)
                .unwrap_or_else(|diags| {
                    panic!("{name} (opt={opt_stack_promote}) MIR lower failed: {diags:?}")
                });

            // Rust MIR verifier MUST accept.
            verify_mem_contracts(&mir).unwrap_or_else(|err| {
                panic!("{name} (opt={opt_stack_promote}) Rust verify_mem_contracts failed: {err:?}")
            });

            // Lean 4 verified `StackEscape` checker MUST accept every reachable function.
            let wire = export_program_reachable(&mir);
            assert!(
                !wire.functions.is_empty(),
                "{name} (opt={opt_stack_promote}) exported zero reachable functions"
            );
            let wire_json = serde_json::to_vec(&wire).expect("serialize WireMirProgram");
            let verdicts = check_mir_with_lean(&oracle, &wire_json).expect("Lean mir oracle");
            assert_eq!(verdicts.len(), wire.functions.len());
            for v in &verdicts {
                assert!(
                    v.stack_escape_ok && v.managed_gc_stores_ok && v.strict_arena_ok,
                    "{name} (opt={opt_stack_promote}) Lean oracle rejected fn #{} `{}`: {v:?}",
                    v.id,
                    v.name
                );
            }
            total_checked_fns += verdicts.len();
        }
    }
    assert!(
        total_checked_fns >= 12,
        "expected substantial MIR translation validation coverage, checked {total_checked_fns} functions"
    );
}

fn make_program(functions: Vec<Function>) -> Program {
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

fn make_fn(
    name: &str,
    mem_policy: MemPolicy,
    reg_types: Vec<MirTy>,
    reg_domains: Vec<MemDomain>,
    blocks: Vec<Block>,
) -> Function {
    Function {
        name: name.to_owned(),
        symbol: name.to_owned(),
        source_loc: None,
        arity: 0,
        param_abi: Vec::new(),
        wide_int_params: Vec::new(),
        ret_abi: ScalarAbi::Value,
        registers: reg_types.len(),
        reg_types,
        reg_domains,
        stack_slots: Vec::new(),
        inline_always: false,
        nounwind: false,
        sret_bytes: 0,
        pending_sret_bytes: 0,
        mem_policy,
        draft_root_shapes: Vec::new(),
        blocks,
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn negative_mir_contract_mutations_agree_between_rust_and_lean() {
    let oracle = require_horn_oracle();

    // Case 1: StrictFlat sret=0 direct StackCompositeInit return -> REJECT (stack_escape)
    let c1_direct_ret = make_program(vec![make_fn(
        "c1_direct_ret",
        MemPolicy::StrictFlat,
        vec![MirTy::Obj],
        vec![MemDomain::Stack],
        vec![Block {
            params: Vec::new(),
            instructions: vec![(
                Register(0),
                Instruction::StackCompositeInit {
                    kind: StackCompositeKind::Tuple,
                    len: 2,
                    aux: 0,
                    ptr_mask: 0,
                },
            )],
            terminator: Some(Terminator::Return(Register(0))),
            source_loc: None,
        }],
    )]);

    // Case 2: StrictFlat sret=0 merged Any+Stack return -> REJECT (stack_escape)
    let mut f2 = make_fn(
        "c2_merged_ret",
        MemPolicy::StrictFlat,
        vec![MirTy::Bool, MirTy::Obj, MirTy::Obj, MirTy::Obj],
        vec![
            MemDomain::Scalar,
            MemDomain::Any,
            MemDomain::Stack,
            MemDomain::Any,
        ],
        vec![
            Block {
                params: vec![Register(0), Register(1)],
                instructions: Vec::new(),
                terminator: Some(Terminator::Branch {
                    condition: Register(0),
                    yes: BlockId(1),
                    no: BlockId(2),
                }),
                source_loc: None,
            },
            Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(2),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 2,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Jump(BlockId(3), vec![Register(2)])),
                source_loc: None,
            },
            Block {
                params: Vec::new(),
                instructions: Vec::new(),
                terminator: Some(Terminator::Jump(BlockId(3), vec![Register(1)])),
                source_loc: None,
            },
            Block {
                params: vec![Register(3)],
                instructions: Vec::new(),
                terminator: Some(Terminator::Return(Register(3))),
                source_loc: None,
            },
        ],
    );
    f2.arity = 2;
    f2.param_abi = vec![ScalarAbi::Value, ScalarAbi::Value];
    let c2_merged_ret = make_program(vec![f2]);

    // Case 3: Managed storing merged Any+Stack into Record1 -> REJECT (managed_gc_stores)
    let mut f3 = make_fn(
        "c3_managed_gc_record1",
        MemPolicy::Managed,
        vec![
            MirTy::Bool,
            MirTy::Obj,
            MirTy::Obj,
            MirTy::Obj,
            MirTy::Obj,
            MirTy::Obj,
        ],
        vec![
            MemDomain::Scalar,
            MemDomain::Any,
            MemDomain::Stack,
            MemDomain::Any,
            MemDomain::Scalar,
            MemDomain::GcHeap,
        ],
        vec![
            Block {
                params: vec![Register(0), Register(1)],
                instructions: Vec::new(),
                terminator: Some(Terminator::Branch {
                    condition: Register(0),
                    yes: BlockId(1),
                    no: BlockId(2),
                }),
                source_loc: None,
            },
            Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(2),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 1,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Jump(BlockId(3), vec![Register(2)])),
                source_loc: None,
            },
            Block {
                params: Vec::new(),
                instructions: Vec::new(),
                terminator: Some(Terminator::Jump(BlockId(3), vec![Register(1)])),
                source_loc: None,
            },
            Block {
                params: vec![Register(3)],
                instructions: vec![
                    (Register(4), Instruction::RawU64(0)),
                    (
                        Register(5),
                        Instruction::RuntimeCall {
                            op: RuntimeOp::Record1,
                            arguments: vec![Register(4), Register(3)],
                        },
                    ),
                ],
                terminator: Some(Terminator::Return(Register(5))),
                source_loc: None,
            },
        ],
    );
    f3.arity = 2;
    f3.param_abi = vec![ScalarAbi::Value, ScalarAbi::Value];
    let c3_managed_gc_record1 = make_program(vec![f3]);

    // Case 4: InferredUnmanaged storing Stack into GC Append (Gap 3 parity!) -> REJECT
    let c4_inferred_gc_append = make_program(vec![make_fn(
        "c4_inferred_gc_append",
        MemPolicy::InferredUnmanaged,
        vec![MirTy::Array, MirTy::Obj, MirTy::Unit],
        vec![MemDomain::GcHeap, MemDomain::Stack, MemDomain::Scalar],
        vec![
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
                    target: Target::Runtime(RuntimeOp::Append),
                    arguments: vec![Register(0), Register(1)],
                    normal: BlockId(1),
                    unwind: BlockId(1),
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
    )]);

    // Case 5: StrictArena surviving BoxF64 -> REJECT (strict_arena)
    let c5_strict_arena_box = make_program(vec![make_fn(
        "c5_strict_arena_box",
        MemPolicy::StrictArena,
        vec![MirTy::RawF64, MirTy::F64],
        vec![MemDomain::Scalar, MemDomain::Stack],
        vec![Block {
            params: Vec::new(),
            instructions: vec![
                (Register(0), Instruction::FloatConst(1.5f64.to_bits())),
                (Register(1), Instruction::BoxF64(Register(0))),
            ],
            terminator: Some(Terminator::Return(Register(1))),
            source_loc: None,
        }],
    )]);

    // Case 6: Positive — StrictFlat sret=40 returning StackCompositeInit -> ACCEPT
    let mut f6 = make_fn(
        "c6_sret_ok",
        MemPolicy::StrictFlat,
        vec![MirTy::Obj],
        vec![MemDomain::Stack],
        vec![Block {
            params: Vec::new(),
            instructions: vec![(
                Register(0),
                Instruction::StackCompositeInit {
                    kind: StackCompositeKind::Tuple,
                    len: 2,
                    aux: 0,
                    ptr_mask: 0,
                },
            )],
            terminator: Some(Terminator::Return(Register(0))),
            source_loc: None,
        }],
    );
    f6.sret_bytes = 40;
    let c6_sret_ok = make_program(vec![f6]);

    // Case 7: Positive — nounwind call prunes unwind block that would return Stack (Gap 1 parity!) -> ACCEPT
    let mut f7_callee = make_fn(
        "c7_nounwind_callee",
        MemPolicy::StrictFlat,
        vec![MirTy::Unit],
        vec![MemDomain::Scalar],
        vec![Block {
            params: Vec::new(),
            instructions: vec![(Register(0), Instruction::Handle(0))],
            terminator: Some(Terminator::Return(Register(0))),
            source_loc: None,
        }],
    );
    f7_callee.nounwind = true;
    let f7_caller = make_fn(
        "c7_nounwind_caller",
        MemPolicy::StrictFlat,
        vec![MirTy::Unit, MirTy::Obj],
        vec![MemDomain::Scalar, MemDomain::Stack],
        vec![
            Block {
                params: Vec::new(),
                instructions: Vec::new(),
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
                instructions: vec![(Register(0), Instruction::Handle(0))],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            },
            Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(1),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 1,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Return(Register(1))),
                source_loc: None,
            },
        ],
    );
    let c7_nounwind_prunes_dead_unwind = make_program(vec![f7_caller, f7_callee]);

    let cases: [(&str, Program, (bool, bool, bool)); 7] = [
        ("c1_direct_ret", c1_direct_ret, (false, true, true)),
        ("c2_merged_ret", c2_merged_ret, (false, true, true)),
        (
            "c3_managed_gc_record1",
            c3_managed_gc_record1,
            (true, false, true),
        ),
        (
            "c4_inferred_gc_append",
            c4_inferred_gc_append,
            (true, false, true),
        ),
        (
            "c5_strict_arena_box",
            c5_strict_arena_box,
            (false, true, false),
        ),
        ("c6_sret_ok", c6_sret_ok, (true, true, true)),
        (
            "c7_nounwind_prunes_dead_unwind",
            c7_nounwind_prunes_dead_unwind,
            (true, true, true),
        ),
    ];

    for (label, prog, (exp_esc, exp_gc, exp_arena)) in cases {
        let rust_ok = verify_mem_contracts(&prog).is_ok();
        let expected_all_ok = exp_esc && exp_gc && exp_arena;
        assert_eq!(
            rust_ok, expected_all_ok,
            "{label}: Rust verify_mem_contracts returned ok={rust_ok}, expected {expected_all_ok}"
        );

        let wire = export_program_all(&prog);
        let wire_json = serde_json::to_vec(&wire).expect("serialize wire");
        let verdicts = check_mir_with_lean(&oracle, &wire_json).expect("Lean mir oracle");
        let v0 = verdicts.first().expect("verdict for entry fn");
        assert_eq!(
            (
                v0.stack_escape_ok,
                v0.managed_gc_stores_ok,
                v0.strict_arena_ok
            ),
            (exp_esc, exp_gc, exp_arena),
            "{label}: Lean verdict mismatch: {v0:?}"
        );
        let lean_all_ok = verdicts
            .iter()
            .all(|v| v.stack_escape_ok && v.managed_gc_stores_ok && v.strict_arena_ok);
        assert_eq!(
            rust_ok, lean_all_ok,
            "{label}: Rust vs Lean overall verdict diverged"
        );
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn corpus_mir_programs_agree_with_lean_stack_escape_oracle_batch() {
    let oracle = require_horn_oracle();
    let root = repo_root();

    let mut corpus: Vec<(String, VirtualPackage)> = Vec::new();

    // 1. All standalone benchmarks under `dev/benches/nogc` and `dev/benches/gc`.
    for (dir_rel, no_prof) in [
        ("dev/benches/nogc", NoProfile::NOGC),
        ("dev/benches/gc", NoProfile::NONE),
    ] {
        let dir = root.join(dir_rel);
        if let Ok(rd) = fs::read_dir(&dir) {
            let mut paths: Vec<PathBuf> = rd
                .filter_map(|e| e.ok().map(|x| x.path()))
                .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("ril"))
                .collect();
            paths.sort();
            for p in paths {
                if let Ok(bytes) = fs::read(&p) {
                    let stem = p
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("bench")
                        .to_owned();
                    let mut pkg = VirtualPackage::new(Unit::Bin);
                    pkg.no = no_prof;
                    pkg.insert(pkg.entry.clone(), bytes);
                    corpus.push((format!("{dir_rel}/{stem}"), pkg));
                }
            }
        }
    }

    // 2. Repository tools loaded as full packages.
    for tool_rel in ["dev/tools/commit_msg", "dev/tools/doc_check"] {
        let tool_dir = root.join(tool_rel);
        if let Ok(pkg) = lang_driver::load_package(&tool_dir, Unit::Bin) {
            corpus.push((tool_rel.to_owned(), pkg));
        }
    }

    // 3. Deterministically sampled passing `@run` cases from `tests/*.ril` across diverse suites.
    let suites = lang_test::discover(&root.join("tests")).expect("discover tests/*.ril");
    let mut suite_picked = 0usize;
    for suite in suites {
        let mut per_suite = 0usize;
        for case in suite.cases {
            if per_suite >= 6 || suite_picked >= 70 {
                break;
            }
            if matches!(case.mode, CaseMode::RunPass)
                && case.stage == Stage::Run
                && case.pkg.unit == Unit::Bin
                && case.pkg.target == CompileTarget::Native
            {
                corpus.push((format!("tests/{}::{}", suite.name, case.id), case.pkg));
                per_suite += 1;
                suite_picked += 1;
            }
        }
    }

    assert!(
        corpus.len() >= 60,
        "expected >= 60 real corpus programs, collected {}",
        corpus.len()
    );

    let mut labels: Vec<String> = Vec::with_capacity(corpus.len() * 2);
    let mut wire_batch: Vec<WireMirProgram> = Vec::with_capacity(corpus.len() * 2);

    for opt_stack_promote in [false, true] {
        let compiler = Compiler::incremental(CompileOptions {
            opt_stack_promote,
            ..CompileOptions::default()
        });
        for (name, pkg) in &corpus {
            let mir = compiler.lower(pkg).unwrap_or_else(|diags| {
                panic!("{name} (opt={opt_stack_promote}) MIR lower failed: {diags:?}")
            });
            verify_mem_contracts(&mir).unwrap_or_else(|err| {
                panic!("{name} (opt={opt_stack_promote}) Rust verify_mem_contracts failed: {err:?}")
            });
            let wire = export_program_reachable(&mir);
            assert!(
                !wire.functions.is_empty(),
                "{name} (opt={opt_stack_promote}) exported 0 functions"
            );
            labels.push(format!("{name} (opt={opt_stack_promote})"));
            wire_batch.push(wire);
        }
    }

    let wire_json = serde_json::to_vec(&wire_batch).expect("serialize batch WireMirProgram");
    let batch_verdicts =
        check_mir_batch_with_lean(&oracle, &wire_json).expect("Lean mir-stack-escape-batch");
    assert_eq!(batch_verdicts.len(), wire_batch.len());

    let mut total_fns = 0usize;
    for ((label, wire), verdicts) in labels.iter().zip(&wire_batch).zip(&batch_verdicts) {
        assert_eq!(
            verdicts.len(),
            wire.functions.len(),
            "{label}: verdict count mismatch"
        );
        for v in verdicts {
            assert!(
                v.stack_escape_ok && v.managed_gc_stores_ok && v.strict_arena_ok,
                "{label}: Lean oracle rejected fn #{} `{}`: {v:?}",
                v.id,
                v.name
            );
        }
        total_fns += verdicts.len();
    }
    assert!(
        total_fns >= 300,
        "expected >= 300 Lean-verified functions across corpus batch, got {total_fns}"
    );
}
