#![forbid(unsafe_code)]

use std::process::Command;

use lang_driver::{CompileOptions, Driver};
use lang_mir::{Function, Target, Terminator};
use lang_test::{Unit, VirtualPackage, run_worker};

fn run_aot(source: &str, expected_stdout: &str) -> Result<(), String> {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    for (label, opt) in [("base", false), ("opt", true)] {
        let compiler = Driver.with_options(CompileOptions {
            opt_stack_promote: opt,
            ..CompileOptions::default()
        });
        let exe = tmp.path().join(format!("r0_{label}"));
        compiler
            .compile_aot(&pkg, &exe)
            .map_err(|diags| format!("{label} compile failed: {diags:?}"))?;
        let mut cmd = Command::new(&exe);
        cmd.env("RIL_GC_STRESS", "1");
        let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "{label} AOT failed: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        if stdout != expected_stdout {
            return Err(format!(
                "{label} stdout mismatch: got {stdout:?}, expected {expected_stdout:?}"
            ));
        }
    }
    Ok(())
}

#[test]
fn b1_defer_unwinds_in_lifo_order_with_sibling_handlers() -> Result<(), String> {
    let source = r#"
use std/panic
eff Log {
    fn tag() -> str
    fn emit(msg: str) -> ()
}

use std/io

opaque type Res(.{ id: int })

fn close_res(ref r: Res) @Log -> () {
    Log::emit("{Log::tag()}:{r.id}")
}

fn work(fail: bool) @Log -> () {
    let r = Res::(.{ id: 7 })
    defer close_res(ref r)
    with Log::tag = \-> "inner"
    Log::emit(Log::tag())
    if fail {
        panic("boom")
    }
}

fn main() @io -> () {
    with Io::with_host
    with Log::tag = \-> "outer"
    with Log::emit = \msg -> Io::println(msg)
    work(false)
    let outcome = Panic::recover(\-> {
        with Log::tag = \-> "outer"
        with Log::emit = \msg -> {
            if msg == "inner:7" {
                panic("wrong handler")
            }
        }
        work(true)
    })
    match outcome {
        Ok(_) -> Io::println("unexpected")
        Err(_) -> Io::println("recovered")
    }
}
"#;
    run_aot(source, "inner\nouter:7\nrecovered\n")
}

#[test]
fn b2_derive_abort_under_panic_preserves_base_and_recovers() -> Result<(), String> {
    let source = r#"
use std/io
use std/panic
type Box = .{ x: int }

fn main() @io -> () {
    with Io::with_host
    let base = Box.{ x: 10 }
    let res = Panic::recover(\-> {
        derive(base, \mut d -> {
            d.x = 99
            panic("abort draft")
        })
    })
    match res {
        Ok(_) -> Io::println("unexpected ok")
        Err(_) -> Io::println(String::repr(base.x))
    }
}
"#;
    run_aot(source, "10\n")
}

#[test]
fn b3_closure_captures_record_shorthand_and_transitive_local_up() -> Result<(), String> {
    let source = r#"
use std/io
type Point = .{ x: int, y: int }
type Counter = .{ var n: int }

fn call_twice(f: fn() & -> int) -> int {
    f() + f()
}

fn main() @io -> () {
    var x = 3
    let y = 4
    let ref make = \-> Point.{ x, y }
    x = 10
    let p = make()
    let mut counter = Counter.{ n: 5 }
    counter.n += 1
    let sum = call_twice(\-> read_n())
    with Io::with_host
    Io::println(String::repr(p.x + p.y + sum))
    where
        fn read_n() &up(ref counter) -> int {
            counter.n
        }
}
"#;
    run_aot(source, "26\n")
}

#[test]
fn b4_closure_captures_destructured_var_bindings() -> Result<(), String> {
    let source = r#"
use std/io
fn main() @io -> () {
    with Io::with_host
    let (var a, _) = (1, 2)
    let ^mut inc_a = \-> {
        a += 5
        a
    }
    let r1 = inc_a()
    let r2 = match Some(10) {
        Some(var z) -> {
            let ^mut bump = \-> {
                z += 3
                z
            }
            let _ = bump()
            bump()
        }
        None -> 0
    }
    Io::println(String::repr(r1 + a + r2))
}
"#;
    run_aot(source, "28\n")
}

#[test]
fn b5_eight_arg_closure_does_not_root_raw_arity_or_code_address() -> Result<(), String> {
    let source = r#"
use std/io
fn main() @io -> () {
    with Io::with_host
    let add8 = \a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int ->
        a + b + c + d + e + f + g + h
    Io::println(String::repr(add8(1, 2, 3, 4, 5, 6, 7, 8)))
}
"#;
    run_aot(source, "36\n")
}

#[test]
fn b6_ctl_continuations_abort_cleanly_and_run_lifo_defers() -> Result<(), String> {
    let source = r#"
use std/io
eff Stop {
    ctl halt(v: int) -> never
}

fn main() @io -> () {
    with Io::with_host
    let acc = recur 0..100 as i..end, 0 as acc {
        if i < end {
            var cleaned = 0
            let v = with {
                ctl Stop::halt = \n -> n
                defer { cleaned += 1 }
                Stop::halt(i)
            }
            assert(cleaned == 1)
            recur((i + 1)..end, acc + v)
        } else {
            acc
        }
    }
    Io::println(String::repr(acc))
}
"#;
    run_aot(source, "4950\n")
}

fn find_mir_fn<'a>(program: &'a lang_mir::Program, name: &str) -> Result<&'a Function, String> {
    let suffix = format!("::{name}");
    program
        .functions
        .iter()
        .find(|f| f.name == name || f.name.ends_with(&suffix))
        .ok_or_else(|| format!("missing MIR function '{name}'"))
}

fn reachable_runtime_calls(func: &Function) -> Vec<&'static str> {
    let mut calls = Vec::new();
    for bid in func.rpo() {
        if let Some(block) = func.blocks.get(bid.0)
            && let Some(Terminator::Invoke {
                target: Target::Runtime(sym),
                ..
            }) = &block.terminator
        {
            calls.push(*sym);
        }
    }
    calls
}

fn has_reachable_indirect_call(func: &Function) -> bool {
    func.rpo().into_iter().any(|bid| {
        func.blocks.get(bid.0).is_some_and(|block| {
            matches!(
                block.terminator,
                Some(Terminator::Invoke {
                    target: Target::Indirect { .. },
                    ..
                })
            )
        })
    })
}

fn has_reachable_named_call(
    program: &lang_mir::Program,
    func: &Function,
    callee_suffix: &str,
) -> bool {
    func.rpo().into_iter().any(|bid| {
        func.blocks.get(bid.0).is_some_and(|block| {
            let Some(Terminator::Invoke { target, .. }) = &block.terminator else {
                return false;
            };
            let callee_id = match target {
                Target::Function(fid) | Target::FunctionWithEnv { function: fid, .. } => *fid,
                _ => return false,
            };
            program.functions.get(callee_id.0).is_some_and(|callee| {
                callee.name == callee_suffix || callee.name.ends_with(callee_suffix)
            })
        })
    })
}

#[test]
fn abort_only_ctl_with_combinator_specializes_mir_and_unwinds_defer_and_derive_under_gc_stress()
-> Result<(), String> {
    let source = r#"
use std/io
use std/panic

eff Stop {
    ctl halt(val: int) -> never
}

type Cell = .{ val: int }

fn sum_combinators(xs: []int) -> int {
    var total = 0
    Range::each(0, 10, \i -> {
        total += i
    })
    Array::each(xs, \x -> {
        total += x
    })
    total
}

fn find_with_abort_ctl(limit: int, xs: []int, mut log: []str) -> int {
    with ctl Stop::halt = \v -> v
    defer Array::push(mut log, "outer")
    defer Array::push(mut log, "inner")
    Range::each(0, limit, \i -> {
        if i == 17 {
            Stop::halt(i * 10)
        }
    })
    Array::each(xs, \x -> {
        if x == 42 {
            Stop::halt(x * 10)
        }
    })
    -1
}

fn derive_with_specialized_ctl_and_abort(base: Cell) -> new (int, int) {
    let updated = derive(base, \mut d -> {
        d.val = with {
            ctl Stop::halt = \v -> v
            Range::each(0, 50, \i -> {
                if i == 17 {
                    Stop::halt(i * 10)
                }
            })
            -1
        }
    })
    let aborted = Panic::recover(\-> {
        derive(base, \mut d -> {
            d.val = 999
            let hit = with {
                ctl Stop::halt = \v -> v
                Range::each(0, 50, \i -> {
                    if i == 17 {
                        Stop::halt(i * 10)
                    }
                })
                -1
            }
            if hit == 170 {
                panic("abort draft")
            }
        })
    })
    match aborted {
        Ok(_) -> (-1, -1)
        Err(_) -> (updated.val, base.val)
    }
}

fn main() @io -> () {
    with Io::with_host
    let xs = [10, 20, 42, 5]
    let sum = sum_combinators(xs)
    let mut log1: []str = []
    let r1 = find_with_abort_ctl(100, xs, mut log1)
    let mut log2: []str = []
    let r2 = find_with_abort_ctl(10, xs, mut log2)
    let mut log3: []str = []
    let r3 = find_with_abort_ctl(5, [1, 2, 3], mut log3)
    let (derived_val, base_val) = derive_with_specialized_ctl_and_abort(Cell.{ val: 10 })
    let s1 = String::join(ref log1, ",")
    let s2 = String::join(ref log2, ",")
    let s3 = String::join(ref log3, ",")
    Io::println("{sum}:{r1}:{s1}:{r2}:{s2}:{r3}:{s3}:{derived_val}:{base_val}")
}
"#;

    // Part 1: Verify MIR closure devirtualization/inlining and abort-only `with ctl` specialization.
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    for (label, opt) in [("base", false), ("opt", true)] {
        let mir = Driver
            .with_options(CompileOptions {
                opt_stack_promote: opt,
                ..CompileOptions::default()
            })
            .lower(&pkg)
            .map_err(|diags| format!("{label} MIR lower failed: {diags:?}"))?;

        let sum_fn = find_mir_fn(&mir, "sum_combinators")?;
        let sum_rt = reachable_runtime_calls(sum_fn);
        if sum_rt.contains(&"lrt_closure")
            || sum_rt.contains(&"lrt_closure_address")
            || sum_rt.contains(&"lrt_closure_environment")
            || has_reachable_indirect_call(sum_fn)
        {
            return Err(format!(
                "{label} expected combinator closures devirtualized & eliminated in sum_combinators, got runtime calls: {sum_rt:?}"
            ));
        }
        if has_reachable_named_call(&mir, sum_fn, "::Range::each")
            || has_reachable_named_call(&mir, sum_fn, "::each")
        {
            return Err(format!(
                "{label} expected Range::each and Array::each inlined in sum_combinators"
            ));
        }

        let find_fn = find_mir_fn(&mir, "find_with_abort_ctl")?;
        let find_rt = reachable_runtime_calls(find_fn);
        if find_rt.contains(&"lrt_with_ctl_fast")
            || find_rt.contains(&"lrt_with_ctl")
            || find_rt.contains(&"lrt_perform_ctl")
        {
            return Err(format!(
                "{label} expected abort-only ctl specialized away in find_with_abort_ctl, got runtime calls: {find_rt:?}"
            ));
        }
        if has_reachable_named_call(&mir, find_fn, "::Range::each")
            || has_reachable_named_call(&mir, find_fn, "::each")
        {
            return Err(format!(
                "{label} expected Range::each and Array::each inlined in find_with_abort_ctl"
            ));
        }

        let derive_fn = find_mir_fn(&mir, "derive_with_specialized_ctl_and_abort")?;
        let derive_rt = reachable_runtime_calls(derive_fn);
        if derive_rt.contains(&"lrt_with_ctl_fast")
            || derive_rt.contains(&"lrt_with_ctl")
            || derive_rt.contains(&"lrt_perform_ctl")
        {
            return Err(format!(
                "{label} expected local abort-only ctl specialized away in derive_with_specialized_ctl_and_abort, got runtime calls: {derive_rt:?}"
            ));
        }
        if has_reachable_named_call(&mir, derive_fn, "::Range::each") {
            return Err(format!(
                "{label} expected Range::each inlined in derive_with_specialized_ctl_and_abort"
            ));
        }
    }

    // Part 2: Execute AOT binary (both `base` and `opt`) under `RIL_GC_STRESS=1` to verify
    // LIFO `defer` unwinding on specialized direct-jump abort and `derive` `DraftAbort` isolation.
    run_aot(
        source,
        "122:170:inner,outer:420:inner,outer:-1:inner,outer:170:10\n",
    )
}
