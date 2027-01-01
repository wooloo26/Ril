#![forbid(unsafe_code)]

use std::process::Command;

use lang_driver::{CompileOptions, Driver};
use lang_test::{Stage, Unit, VirtualPackage, run_worker};

fn check_aot_equivalence(source: &str, expected_stdout: &str) -> Result<(), String> {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let base = Driver.with_options(CompileOptions {
        opt_stack_promote: false,
        ..CompileOptions::default()
    });
    let opt = Driver.with_options(CompileOptions {
        opt_stack_promote: true,
        ..CompileOptions::default()
    });

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    for (label, compiler) in [("base", &base), ("opt", &opt)] {
        let exe = tmp.path().join(format!("bin_{label}"));
        compiler
            .compile_aot(&pkg, &exe)
            .map_err(|diags| format!("{label} compile failed: {diags:?}"))?;
        let aot = run_worker(&mut Command::new(&exe)).map_err(|err| err.to_string())?;
        if !aot.status.success() {
            return Err(format!(
                "{label} AOT failed: {}",
                String::from_utf8_lossy(&aot.stderr)
            ));
        }
        let stdout = String::from_utf8_lossy(&aot.stdout);
        if stdout != expected_stdout {
            return Err(format!(
                "{label} AOT stdout mismatch: got {stdout:?}, expected {expected_stdout:?}"
            ));
        }
    }
    Ok(())
}

#[test]
fn promoted_nested_records_tuples_arrays_and_tags_eliminate_heap_ops() {
    let source = r#"
use std/io
type Point = .{ var x: int, var y: int }
type Pair = .{ a: Point, b: Point }
fn main() @io -> () {
    with Io::output_host()
    let total = loop 0..50 as i..end, 0 as total {
        let mut p = Point.{ var x: i, var y: i + 1 }
        if i % 2 == 0 {
            p.x += p.y
        } else {
            p.y += p.x
        }
        let seg = Pair.{ a: Point.{ var x: p.x, var y: p.y }, b: Point.{ var x: 3, var y: 4 } }
        let arr = [seg.a.x, seg.b.y]
        let tag = Some((arr[0], arr[1]))
        let next = match tag {
            Some((u, v)) -> total + u + v + len(arr)
            None -> total
        }
        recur((i + 1)..end, next)
    } else {
        total
    }
    Io::println(String::repr(total))
}
"#;
    check_aot_equivalence(source, "2150\n").unwrap();

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let base_mir = Driver
        .with_options(CompileOptions {
            opt_stack_promote: false,
            ..CompileOptions::default()
        })
        .lower(&pkg)
        .unwrap()
        .format_pretty();
    let opt_mir = Driver
        .with_options(CompileOptions {
            opt_stack_promote: true,
            ..CompileOptions::default()
        })
        .lower(&pkg)
        .unwrap()
        .format_pretty();
    assert!(base_mir.contains("lrt_record"));
    assert!(base_mir.contains("lrt_tuple"));
    assert!(base_mir.contains("lrt_array"));
    assert!(base_mir.contains("lrt_tag"));
    assert!(!opt_mir.contains("lrt_record"));
    assert!(!opt_mir.contains("lrt_tuple"));
    assert!(!opt_mir.contains("lrt_array"));
    assert!(!opt_mir.contains("lrt_tag"));
    assert!(!opt_mir.contains("lrt_is_tag"));
}

#[test]
fn escaping_and_loop_carried_objects_preserve_identity_and_gc_roots() {
    let source = r#"
use std/io
type Node = .{ var label: str, var value: int }
mut fn bump(mut n: Node) -> int {
    n.value += 10
    n.value
}
fn main() @io -> () {
    with Io::host()
    -- Loop-carried alias must NOT merge distinct iterations' allocations.
    let (prev, sum) = loop 1..5 as i..end, Node.{ var label: "init", var value: 0 } as prev, 0 as sum {
        let cur = Node.{ var label: "step_{i}", var value: i }
        recur((i + 1)..end, cur, sum + prev.value * 10 + cur.value)
    } else {
        (prev, sum)
    }

    -- Promoted mutable record holding heap strings updated conditionally across allocations.
    let mut box = Node.{ var label: "a{0}", var value: 1 }
    loop 0..8 as i..end {
        let transient = "iter_{i}"
        if i == 2 {
            box.label = transient
        }
        let _ = "pressure_{i}"
        box.value += 1
        recur((i + 1)..end)
    }

    -- Escaping to function call and array keeps heap identity.
    let escaped = {
        let mut e = Node.{ var label: "esc", var value: 5 }
        let _ = bump(mut e)
        e
    }
    let bumped = escaped.value
    let items = [escaped]
    Io::println("{sum}:{prev.label}:{box.label}:{box.value}:{bumped}:{items[0].value}")
}
"#;
    check_aot_equivalence(source, "70:step_4:iter_2:9:15:15\n").unwrap();
}

#[test]
fn f64_field_record_promotes_to_untraced_raw_stack_slots_under_gc_stress() {
    let source = r#"
use std/io
type Vec2 = .{ var x: f64, var y: f64, label: str }
fn main() @io -> () {
    with Io::host()
    let mut v = Vec2.{ var x: 1.5, var y: 2.25, label: "ok" }
    loop 0..20 as i..end {
        let tmp = "step_{i}"
        v.x = v.x + 0.5
        v.y = v.y * 1.0 + 0.25
        let _ = tmp
        recur((i + 1)..end)
    }
    Io::println("{v.label}:{v.x}:{v.y}")
}
"#;
    check_aot_equivalence(source, "ok:11.5:7.25\n").unwrap();
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let base_mir = Driver
        .with_options(CompileOptions {
            opt_stack_promote: false,
            ..CompileOptions::default()
        })
        .lower(&pkg)
        .unwrap()
        .format_pretty();
    let opt_mir = Driver
        .with_options(CompileOptions {
            opt_stack_promote: true,
            ..CompileOptions::default()
        })
        .lower(&pkg)
        .unwrap()
        .format_pretty();
    assert!(base_mir.contains("lrt_record"), "{base_mir}");
    assert!(!opt_mir.contains("lrt_record"), "{opt_mir}");
}

#[test]
fn stack_promotion_preserves_compile_diagnostics_identically() {
    let cases = [
        (Unit::Lib, Stage::Type, "fn bad() -> int { \"nope\" }"),
        (
            Unit::Lib,
            Stage::Access,
            "type Cell = .{ var count: int }\nref fn bad(ref c: Cell) -> () { c.count += 1 }",
        ),
        (
            Unit::Lib,
            Stage::Access,
            "fn make() -> !<int, str> { Ok(1) }\nfn bad() -> () { let _ = make() }",
        ),
    ];
    let base = Driver.with_options(CompileOptions {
        opt_stack_promote: false,
        ..CompileOptions::default()
    });
    let opt = Driver.with_options(CompileOptions {
        opt_stack_promote: true,
        ..CompileOptions::default()
    });
    for (unit, stage, source) in cases {
        let mut pkg = VirtualPackage::new(unit);
        pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
        let base_diags = base.check(&pkg, stage).result.diagnostics;
        let opt_diags = opt.check(&pkg, stage).result.diagnostics;
        assert!(!base_diags.is_empty());
        assert_eq!(base_diags, opt_diags);
    }
}

#[test]
fn immediate_tuple_destructuring_elides_the_inlined_return_buffer() {
    let source = r#"
pub fn parts(value: U8) @no(alloc) -> (U8, U8) {
    (value / 16, value % 16)
}
pub fn rotate(value: U8) @no(alloc) -> int {
    let (high, low) = parts(value)
    low * 16 + high
}
"#;
    let mut package = VirtualPackage::new(Unit::Lib);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    package.target = lang_source::target::CompileTarget::C;
    package.no = lang_source::target::NoProfile::NOGC;
    let (typed, analysis) = Driver.analyze(&package).unwrap();
    let mir = lang_mir::lower_library_with_options(
        &typed,
        lang_mir::LowerOptions {
            stack_promote: true,
            no: package.no,
            lowering_plan: Some(&analysis.lowering_plan),
        },
    )
    .unwrap();
    use lang_mir::{Instruction, RuntimeOp, Target, Terminator};
    let caller = mir
        .functions
        .iter()
        .find(|f| f.symbol.contains("_rotate_"))
        .unwrap();
    for block in &caller.blocks {
        for (_, instruction) in &block.instructions {
            assert!(
                !matches!(
                    instruction,
                    Instruction::StackCompositeInit { .. }
                        | Instruction::StackSretBuf(_)
                        | Instruction::RuntimeCall {
                            op: RuntimeOp::SretCopy,
                            ..
                        }
                ),
                "{}",
                mir.format_pretty()
            );
        }
        assert!(
            !matches!(
                block.terminator,
                Some(Terminator::Invoke {
                    target: Target::Runtime(RuntimeOp::Load | RuntimeOp::Store),
                    ..
                })
            ),
            "{}",
            mir.format_pretty()
        );
    }
    // The out-of-line definition still has to copy into its caller's buffer.
    let parts = mir
        .functions
        .iter()
        .find(|f| f.symbol.contains("_parts_"))
        .unwrap();
    assert!(
        parts
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|(_, instruction)| {
                matches!(
                    instruction,
                    Instruction::RuntimeCall {
                        op: RuntimeOp::SretCopy,
                        ..
                    }
                )
            })
    );
}

#[test]
fn tuple_return_keeps_call_order_and_single_evaluation() {
    let source = r#"
use std/io
type Counter = .{ var visits: U8 }
mut fn pair(mut counter: Counter) @no(alloc) -> (U8, U8) {
    let previous = counter.visits
    if previous < 255 { counter.visits += 1 }
    (previous, counter.visits)
}
mut fn read(mut counter: Counter) @no(alloc) -> int {
    let (first, second) = pair(mut counter)
    let (third, fourth) = pair(mut counter)
    1000 * first + 100 * second + 10 * third + fourth
}
fn main() @io -> () {
    with Io::output_host()
    let mut counter = Counter.{ var visits: 1 }
    let result = read(mut counter)
    Io::println("{result} {counter.visits}")
}
"#;
    check_aot_equivalence(source, "1223 3\n").unwrap();
}
