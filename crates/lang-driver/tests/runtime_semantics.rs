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
eff Log {
    fn tag() -> str
    fn emit(msg: str) -> ()
}

use std/io

type(sub) nom Res(.{ var id: int })

ref fn close_res(ref r: Res) @Log -> () {
    Log::emit("{Log::tag()}:{r._.id}")
}

fn work(fail: bool) @Log -> () {
    let r = Res::(.{ var id: 7 })
    defer close_res(r)
    with Log::tag = \-> "inner"
    Log::emit(Log::tag())
    if fail {
        panic("boom")
    }
}

fn main() @io -> () {
    with Io::host()
    with Log::tag = \-> "outer"
    with Log::emit = \msg -> Io::println(msg)
    work(false)
    let outcome = Panic::recover(\-> {
        with Log::tag = \-> "outer"
        with Log::emit = \msg -> {
            if msg == "inner:7" {
                loop @diverge { recur() }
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
type Box = .{ x: int }

fn main() @io -> () {
    with Io::host()
    let base = Box.{ x: 10 }
    let res = Panic::recover(\-> {
        derive base {
            base.x = 99
            panic("abort draft")
        }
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

fn call_twice(f: fn() &.. -> int) -> int {
    f() + f()
}

fn main() @io -> () {
    var x = 3
    let y = 4
    let ref make = \-> Point.{ x, y }
    x = 10
    let p = make()
    let mut counter = Counter.{ var n: 5 }
    counter.n += 1
    let sum = call_twice(\-> read_n())
    with Io::host()
    Io::println(String::repr(p.x + p.y + sum))
    where
        ref fn read_n() &up(ref counter) -> int {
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
    with Io::host()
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
    with Io::host()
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
use std/test::assert
eff Stop {
    fn halt(v: int) @ctl -> never
}

fn main() @io -> () {
    with Io::host()
    let acc = loop 0..100 as i..end, 0 as acc {
        var cleaned = 0
        let v = {
            with @ctl Stop::halt = \n -> n
            defer { cleaned += 1 }
            Stop::halt(i)
        }
        assert(cleaned == 1)
        recur((i + 1)..end, acc + v)
    } else {
        acc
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
        if let Some(block) = func.blocks.get(bid.0) {
            for (_, inst) in &block.instructions {
                if let lang_mir::Instruction::RuntimeCall { op, .. } = inst {
                    calls.push(op.symbol());
                }
            }
            if let Some(Terminator::Invoke {
                target: Target::Runtime(op),
                ..
            }) = &block.terminator
            {
                calls.push(op.symbol());
            }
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

eff Stop {
    fn halt(val: int) @ctl -> never
}

type Cell = .{ val: int }

fn each_range(lo: int, hi: int, f: fn(int) @& -> ()) -> () {
    per lo..hi as i {
        f(i)
    }
}

fn sum_combinators(xs: []int) -> int {
    var total = 0
    each_range(0, 10, \i -> {
        total += i
    })
    Array::each(xs, \x -> {
        total += x
    })
    total
}

mut fn find_with_abort_ctl(limit: int, xs: []int, mut log: []str) -> int {
    with @ctl Stop::halt = \v -> v
    defer Array::push(mut log, "outer")
    defer Array::push(mut log, "inner")
    each_range(0, limit, \i -> {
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

fn derive_with_specialized_ctl_and_abort(base: Cell) -> (int, int) {
    let updated = derive(base, d) {
        d.val = {
            with @ctl Stop::halt = \v -> v
            each_range(0, 50, \i -> {
                if i == 17 {
                    Stop::halt(i * 10)
                }
            })
            -1
        }
    }
    let aborted = Panic::recover(\-> {
        derive(base, d) {
            d.val = 999
            let hit = {
                with @ctl Stop::halt = \v -> v
                each_range(0, 50, \i -> {
                    if i == 17 {
                        Stop::halt(i * 10)
                    }
                })
                -1
            }
            if hit == 170 {
                panic("abort draft")
            }
        }
    })
    match aborted {
        Ok(_) -> (-1, -1)
        Err(_) -> (updated.val, base.val)
    }
}

fn main() @io -> () {
    with Io::host()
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
        if has_reachable_named_call(&mir, sum_fn, "::each_range")
            || has_reachable_named_call(&mir, sum_fn, "::each")
        {
            return Err(format!(
                "{label} expected each_range and Array::each inlined in sum_combinators"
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
        if has_reachable_named_call(&mir, find_fn, "::each_range")
            || has_reachable_named_call(&mir, find_fn, "::each")
        {
            return Err(format!(
                "{label} expected each_range and Array::each inlined in find_with_abort_ctl"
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
        if has_reachable_named_call(&mir, derive_fn, "::each_range") {
            return Err(format!(
                "{label} expected each_range inlined in derive_with_specialized_ctl_and_abort"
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

#[test]
fn pure_fn_effects_devirtualize_specialize_and_elide_frames() -> Result<(), String> {
    let source = r#"
use std/io

eff Counter {
    fn get() -> int
    fn add(delta: int) -> ()
    fn add3(a: int, b: int, c: int) -> int
}

eff Scale {
    fn factor() -> int
}

fn sum_down(n: int |> Nat) @Counter -> int
where recur(n)
{
    if n <= 0 {
        Counter::get()
    } else {
        Counter::add(n)
        sum_down(n - 1)
    }
}

fn run_direct(n: int |> Nat) -> int {
    let mut state = .{ var acc: 0 }
    with {
        Counter::get = ^mut \-> state.acc
        Counter::add = ^mut \d -> { state.acc += d }
        Counter::add3 = ^mut \a, b, c -> {
            state.acc += a + b + c
            state.acc
        }
    }
    let s = sum_down(n)
    Counter::add3(1, 2, s)
}

type CounterHandle = .{
    ref get: fn() &up(ref) -> int,
    ^mut add: fn(int) &up -> (),
    ^mut add3: fn(int, int, int) &up -> int,
}

fn new_counter() &env -> new CounterHandle {
    let mut state = .{ var acc: 0 }
    CounterHandle.{ ref get, ^mut add, ^mut add3 }
where
    ref fn get() &up(ref state) -> int { state.acc }
    mut fn add(d: int) &up(mut state) -> () { state.acc += d }
    mut fn add3(a: int, b: int, c: int) &up(mut state) -> int {
        state.acc += a + b + c
        state.acc
    }
}

fn run_record(n: int |> Nat) -> int {
    with Counter = new_counter()
    sum_down(n)
}

eff Wide {
    fn a() -> int
    fn b() -> int
    fn c() -> int
    fn d() -> int
    fn e() -> int
    fn f() -> int
    fn g() -> int
    fn h() -> int
    fn bump(x: int) -> ()
}

type WideHandle = .{
    ref a: fn() &up(ref) -> int,
    ref b: fn() &up(ref) -> int,
    ref c: fn() &up(ref) -> int,
    ref d: fn() &up(ref) -> int,
    ref e: fn() &up(ref) -> int,
    ref f: fn() &up(ref) -> int,
    ref g: fn() &up(ref) -> int,
    ref h: fn() &up(ref) -> int,
    ^mut bump: fn(int) &up -> (),
}

fn new_wide() &env -> new WideHandle {
    let mut st = .{ var v: 1 }
    WideHandle.{
        ref a: fa,
        ref b: fb,
        ref c: fc,
        ref d: fd,
        ref e: fe,
        ref f: ff,
        ref g: fg,
        ref h: fh,
        ^mut bump: fbump,
    }
where
    ref fn fa() &up(ref st) -> int { st.v }
    ref fn fb() &up(ref st) -> int { st.v + 1 }
    ref fn fc() &up(ref st) -> int { st.v + 2 }
    ref fn fd() &up(ref st) -> int { st.v + 3 }
    ref fn fe() &up(ref st) -> int { st.v + 4 }
    ref fn ff() &up(ref st) -> int { st.v + 5 }
    ref fn fg() &up(ref st) -> int { st.v + 6 }
    ref fn fh() &up(ref st) -> int { st.v + 7 }
    mut fn fbump(x: int) &up(mut st) -> () { st.v += x }
}

fn use_wide() @Wide -> int {
    Wide::bump(2)
    Wide::a() + Wide::b() + Wide::c() + Wide::d() + Wide::e() + Wide::f() + Wide::g() + Wide::h()
}

fn run_wide_factory() -> int {
    with Wide = new_wide()
    use_wide()
}

fn scaled_sum(n: int |> Nat) @Counter @Scale -> int
where recur(n)
{
    if n <= 0 {
        Counter::get()
    } else {
        Counter::add(n * Scale::factor())
        scaled_sum(n - 1)
    }
}

fn run_multi_env(n: int |> Nat, k: int) -> int {
    let mut st = .{ var acc: 0 }
    let sc = .{ mult: k }
    with {
        Counter::get = ^mut \-> st.acc
        Counter::add = ^mut \d -> { st.acc += d }
        Counter::add3 = \a, b, c -> a + b + c
        Scale::factor = \-> sc.mult
    }
    scaled_sum(n)
}

fn run_shadowing() -> int {
    with Scale::factor = \-> 10
    let a = Scale::factor()
    let b = {
        with Scale::factor = \-> 3
        Scale::factor()
    }
    let c = Scale::factor()
    a * 100 + b * 10 + c
}

fn apply_indirect(f: fn() @Scale -> int) @Scale -> int {
    f()
}

fn run_escaping(flag: bool) -> int {
    let f = if flag {
        \-> Scale::factor() + 1
    } else {
        \-> Scale::factor() + 2
    }
    with Scale::factor = \-> 40
    apply_indirect(f)
}

fn main() @io -> () {
    with Io::host()
    let a = run_direct(5)
    let b = run_record(6)
    let c = run_multi_env(4, 3)
    let d = run_shadowing()
    let e = run_escaping(true)
    let f = run_wide_factory()
    Io::println("{a}:{b}:{c}:{d}:{e}:{f}")
}
"#;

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

        for fn_name in [
            "run_direct",
            "run_record",
            "run_wide_factory",
            "run_multi_env",
            "run_shadowing",
        ] {
            let func = find_mir_fn(&mir, fn_name)?;
            let rt = reachable_runtime_calls(func);
            for forbidden in [
                "lrt_call_fn_handler0",
                "lrt_call_fn_handler1",
                "lrt_call_fn_handler2",
                "lrt_handler_enter_fn",
                "lrt_handler_leave_fn",
                "lrt_handler_push_fn",
                "lrt_handler_push_fn_frame",
                "lrt_handler_pop",
            ] {
                if rt.contains(&forbidden) {
                    return Err(format!(
                        "{label} expected {forbidden} eliminated in {fn_name}, got runtime calls: {rt:?}"
                    ));
                }
            }
        }

        // Also check that every specialized `sum_down[effspec]` / `scaled_sum[effspec]` has
        // zero dynamic effect lookups!
        let mut saw_spec = false;
        for f in &mir.functions {
            if f.name.contains("[effspec]") {
                saw_spec = true;
                let rt = reachable_runtime_calls(f);
                for forbidden in [
                    "lrt_call_fn_handler0",
                    "lrt_call_fn_handler1",
                    "lrt_call_fn_handler2",
                    "lrt_handler_enter_fn",
                    "lrt_handler_leave_fn",
                ] {
                    if rt.contains(&forbidden) {
                        return Err(format!(
                            "{label} expected {forbidden} eliminated in specialized {}, got: {rt:?}",
                            f.name
                        ));
                    }
                }
            }
        }
        if !saw_spec {
            return Err(format!(
                "{label} expected at least one [effspec] clone in MIR"
            ));
        }
    }

    // run_direct(5): sum_down(5)=15, add3(1,2,15) -> 15+1+2+15 = 33
    // run_record(6): 21
    // run_multi_env(4, 3): (4+3+2+1)*3 = 30
    // run_shadowing(): 10*100 + 3*10 + 10 = 1040
    // run_escaping(true): 40 + 1 = 41
    // run_wide_factory(): st.v starts 1, bump(2) -> 3, sum(3..=10) = 52
    run_aot(source, "33:21:30:1040:41:52\n")
}

#[test]
fn wide_handlers_preserve_shared_and_independent_captures() -> Result<(), String> {
    use lang_source::target::{CompileTarget, NoProfile};

    // The self-hosted parser shares one state across more than 32 operations.
    // Distinct captures must work too, even when a GC frame is unavailable.
    for shared in [true, false] {
        let mut declarations = String::new();
        let mut locals = String::new();
        let mut handlers = String::new();
        let mut calls = String::new();
        for i in 0..36 {
            declarations.push_str(&format!("    fn cell_{i}() -> U32\n"));
            let value = format!("Bits::wrapping_add_u32(seed, {i})");
            let body = if shared {
                value
            } else {
                locals.push_str(&format!("    let p{i} = {value}\n"));
                format!("p{i}")
            };
            handlers.push_str(&format!("        Sheet::cell_{i} = \\-> {body}\n"));
            calls.push_str(&format!(
                "    sum = Bits::wrapping_add_u32(sum, Sheet::cell_{i}())\n"
            ));
        }
        let source = format!(
            r#"
use std/bits
eff Sheet {{
{declarations}
}}
fn read_all() @Sheet -> U32 {{
    var sum: U32 = 0
{calls}
    sum
}}
fn dispatch(seed: U32) -> U32 {{
{locals}
    with {{
{handlers}
    }}
    read_all()
}}
fn main() -> () {{
    if dispatch(1) != 666 || dispatch(2) != 702 {{ panic("wrong handler environment") }}
}}
"#
        );
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.no = NoProfile::NOGC;
        pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
        for target in [CompileTarget::Native, CompileTarget::C] {
            pkg.target = target;
            let mir = Driver
                .lower(&pkg)
                .map_err(|ds| format!("{target:?}: {ds:?}"))?;
            let read = mir
                .functions
                .iter()
                .find(|f| f.name.ends_with("read_all[effspec]"))
                .ok_or_else(|| "expected a direct specialization of the sheet".to_owned())?;
            assert_eq!(read.arity, if shared { 1 } else { 36 });
            assert!(!reachable_runtime_calls(read).contains(&"lrt_call_fn_handler0"));
        }
        // The managed ABI can pack distinct captures into one record.
        run_aot(&source, "")?;
    }
    Ok(())
}

#[test]
fn h1_ctl_unused_arm_pruning_demotes_stackful_and_isolates_callers() -> Result<(), String> {
    let source = r#"
use std/io

eff Dual {
    fn fast_op(x: int) @ctl -> int
    fn slow_op(x: int) @ctl -> int
}

-- Shared helper only calls fast_op; slow_op is never called on this path.
fn only_fast(n: int) @Dual -> int {
    Dual::fast_op(n) + Dual::fast_op(n + 1)
}

-- Another helper uses slow_op (genuinely stackful).
fn uses_slow(n: int) @Dual -> int {
    Dual::fast_op(n) + Dual::slow_op(n)
}

-- Fast caller installs BOTH arms (including a stackful slow_op arm),
-- but `only_fast` never invokes `slow_op`: H1 prunes `slow_op`, demotes
-- `WithCtl` -> `WithCtlFast`, and eliminates handler setup completely!
fn run_pruned_fast(x: int) -> int {
    with {
        @ctl Dual::fast_op = \v, k -> Ctl::resume(k, v * 2)
        @ctl Dual::slow_op = \v, k -> {
            let r = Ctl::resume(k, v + 10)
            r + 100
        }
    }
    only_fast(x)
}

-- Completely unused `with @ctl` frame around pure code is eliminated directly.
fn run_completely_unused(x: int) -> int {
    with @ctl Dual::slow_op = \v, k -> {
        let r = Ctl::resume(k, v)
        r + 999
    }
    x * 3
}

-- Stackful caller uses the genuinely non-tail slow_op arm; must remain intact!
fn run_stackful(x: int) -> int {
    with {
        @ctl Dual::fast_op = \v, k -> Ctl::resume(k, v * 2)
        @ctl Dual::slow_op = \v, k -> {
            let r = Ctl::resume(k, v + 10)
            r + 100
        }
    }
    uses_slow(x)
}

fn main() @io -> () {
    with Io::host()
    let a = run_pruned_fast(5)
    let b = run_completely_unused(7)
    let c = run_stackful(5)
    Io::println("{a}:{b}:{c}")
}
"#;

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let mir = Driver
        .with_options(CompileOptions::default())
        .lower(&pkg)
        .map_err(|diags| format!("MIR lower failed: {diags:?}"))?;

    for fn_name in ["run_pruned_fast", "run_completely_unused"] {
        let func = find_mir_fn(&mir, fn_name)?;
        let rt = reachable_runtime_calls(func);
        for forbidden in ["lrt_with_ctl", "lrt_with_ctl_fast"] {
            if rt.contains(&forbidden) {
                return Err(format!(
                    "expected {forbidden} eliminated in {fn_name}, got runtime calls: {rt:?}"
                ));
            }
        }
    }

    // run_pruned_fast(5): 5*2 + 6*2 = 22
    // run_completely_unused(7): 21
    // run_stackful(5): (5*2 + (5+10)) + 100 = 125
    run_aot(source, "22:21:125\n")
}

#[test]
fn h2_derive_tier1_inplace_tier2_bypass_and_soundness_guards() -> Result<(), String> {
    let source = r#"
use std/io

type Point = .{ x: int, y: f64 }
type Inner = .{ v: int }
type Outer = .{ inner: Inner, tag: int }

-- Tier 1: fresh local record consumed by derive, dead afterwards -> zero DraftOp
fn tier1_fresh(n: int) -> int {
    let p = Point.{ x: n, y: 1.5 }
    let q = p |> derive(d) { d.x = d.x + 10; d.y = d.y + 2.5 }
    q.x + if q.y == 4.0 { 4 } else { 0 }
}

-- Tier 1 inside loop: fresh per-iteration record reused in place
fn tier1_loop_fresh(n: int) -> int {
    var acc = 0
    per 0..n as i {
        let p = Point.{ x: i, y: 1.0 }
        let q = p |> derive(d) { d.x = d.x * 2 }
        acc += q.x
    }
    acc
}

-- Tier 2: parameter base (live in caller) with f64 field -> shallow root copy, zero DraftOp
fn tier2_param_f64(p: Point) -> Point {
    p |> derive(d) { d.x = d.x + 5; d.y = d.y * 2.0 }
}

-- Tier 2: live tuple base -> shallow root copy, zero DraftOp
fn tier2_tuple(t: (int, int)) -> (int, int) {
    t |> derive(d) { d.1 = d.0 + d.1 }
}

-- Soundness guard 1: nested child mutation must NOT corrupt shared base.inner
fn guard_nested_child() -> (int, int) {
    let base = Outer.{ inner: Inner.{ v: 10 }, tag: 1 }
    let updated = base |> derive(d) { d.inner.v = 99 }
    (base.inner.v, updated.inner.v)
}

-- Soundness guard 2: base defined outside loop must NOT be corrupted across iterations
fn guard_outer_loop_base() -> int {
    let base = Point.{ x: 3, y: 1.0 }
    var sum = 0
    per 0..4 as i {
        let next = base |> derive(d) { d.x = d.x + i }
        sum += next.x
    }
    sum + base.x
}

-- Soundness guard 3: panicking derive must leave live base untouched under Panic::recover
fn guard_panic_recover() -> int {
    let base = Point.{ x: 42, y: 2.0 }
    match Panic::recover(\-> {
        base |> derive(d) {
            d.x = 999
            panic("boom")
        }
    }) {
        Ok(_) -> -1
        Err(_) -> base.x
    }
}

fn main() @io -> () {
    with Io::host()
    let a = tier1_fresh(5)
    let b = tier1_loop_fresh(4)
    let orig = Point.{ x: 10, y: 3.5 }
    let moved = tier2_param_f64(orig)
    let my = if moved.y == 7.0 { 7 } else { 0 }
    let t0 = (7, 8)
    let t1 = tier2_tuple(t0)
    let (ov, nv) = guard_nested_child()
    let gl = guard_outer_loop_base()
    let gp = guard_panic_recover()
    Io::println("{a}:{b}:{orig.x}:{moved.x}:{my}:{t0.1}:{t1.1}:{ov}:{nv}:{gl}:{gp}")
}
"#;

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
        for fn_name in [
            "tier1_fresh",
            "tier1_loop_fresh",
            "tier2_param_f64",
            "tier2_tuple",
        ] {
            let func = find_mir_fn(&mir, fn_name)?;
            let has_draft = func.rpo().into_iter().any(|bid| {
                matches!(
                    func.blocks.get(bid.0).and_then(|b| b.terminator.as_ref()),
                    Some(Terminator::Invoke {
                        target: Target::Draft(_),
                        ..
                    })
                )
            });
            if has_draft {
                return Err(format!(
                    "{label} expected zero Target::Draft in {fn_name}, but DraftOp survived"
                ));
            }
        }
    }

    // a = (5+10) + 4 = 19
    // b = 0+2+4+6 = 12
    // orig.x = 10, moved.x = 15, my = 7
    // t0.1 = 8, t1.1 = 15
    // ov = 10, nv = 99
    // gl = (3+4+5+6) + 3 = 21
    // gp = 42
    run_aot(source, "19:12:10:15:7:8:15:10:99:21:42\n")
}

#[test]
fn m1_interproc_stack_promote_scalarizes_inlines_and_uses_summary_stack_arrays()
-> Result<(), String> {
    let source = r#"
use std/io
use std/core::I32

type Cfg = .{ scale: int, bias: f64 }
type Acc = .{ var total: int, var count: int }

-- Win 1: Recursive read-only record helper scalarized across direct call
fn sum_rec(c: Cfg, n: Nat) -> int
where recur(n)
{
    if n == 0 {
        if c.bias == 2.0 { 2 } else { 0 }
    } else {
        c.scale * n + sum_rec(c, n - 1)
    }
}

fn call_win1(n: Nat) -> int {
    let cfg = Cfg.{ scale: 3, bias: 2.0 }
    sum_rec(cfg, n)
}

-- Win 2: Non-escaping mut helper inlined & SROA'd
mut fn bump_acc(mut a: Acc, delta: int) -> () {
    a.total += delta
    a.count += 1
}

fn call_win2() -> int {
    let mut a = Acc.{ var total: 10, var count: 0 }
    bump_acc(mut a, 5)
    bump_acc(mut a, 7)
    a.total + a.count
}

-- Win 3a: Summary proves plain `xs` does not escape even though return type is non-scalar `?I32`
fn first_pos(xs: []I32) -> ?I32 {
    per xs as x {
        if x > 0 { return Some(x) }
    }
    None
}

-- Negative guard for Win 3a: mut helper that resizes array must NOT receive StackArrayInit
mut fn push_one(mut xs: []I32, v: I32) -> () {
    Array::push(mut xs, v)
}

fn call_win3a() -> (int, int) {
    let fixed: []I32 = [0, -2, 9, 4]
    let found = first_pos(fixed) ?? 0
    let mut grow: []I32 = [1, 2]
    push_one(mut grow, 3)
    (found, len(ref grow))
}

fn main() @io -> () {
    with Io::host()
    let r1 = call_win1(4)
    let r2 = call_win2()
    let (f, g) = call_win3a()
    Io::println("{r1}:{r2}:{f}:{g}")
}
"#;

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let mir = Driver
        .with_options(CompileOptions {
            opt_stack_promote: true,
            ..CompileOptions::default()
        })
        .lower(&pkg)
        .map_err(|diags| format!("opt MIR lower failed: {diags:?}"))?;

    // Win 1: `sum_rec` gets a `_sroa_p0_` scalarized worker and `call_win1` has zero Record allocs!
    let has_sroa_worker = mir.functions.iter().any(|f| f.name.contains("_sroa_p"));
    if !has_sroa_worker {
        return Err("expected Win 1 scalarized `_sroa_p` worker in MIR".into());
    }
    let call_win1 = find_mir_fn(&mir, "call_win1")?;
    let rt1 = reachable_runtime_calls(call_win1);
    for forbidden in ["lrt_record2", "lrt_record_new"] {
        if rt1.contains(&forbidden) {
            return Err(format!(
                "expected {forbidden} eliminated in call_win1, got {rt1:?}"
            ));
        }
    }

    // Win 2: `call_win2` eliminates local `Acc` heap allocation via targeted mini-inline + SROA!
    let call_win2 = find_mir_fn(&mir, "call_win2")?;
    let rt2 = reachable_runtime_calls(call_win2);
    for forbidden in ["lrt_record2", "lrt_record_new"] {
        if rt2.contains(&forbidden) {
            return Err(format!(
                "expected {forbidden} eliminated in call_win2, got {rt2:?}"
            ));
        }
    }

    // Win 3a: `call_win3a` uses StackArrayInit for `fixed` (`first_pos` returns `?int`),
    // while keeping `grow` heap-allocated because `push_one` resizes it!
    let call_win3a = find_mir_fn(&mir, "call_win3a")?;
    let stack_arr_inits = call_win3a
        .rpo()
        .into_iter()
        .flat_map(|bid| {
            call_win3a
                .blocks
                .get(bid.0)
                .into_iter()
                .flat_map(|b| b.instructions.iter())
        })
        .filter(|(_, inst)| matches!(inst, lang_mir::Instruction::StackArrayInit { .. }))
        .count();
    if stack_arr_inits != 1 {
        return Err(format!(
            "expected exactly 1 StackArrayInit in call_win3a (for `fixed`, NOT `grow`), got {stack_arr_inits}"
        ));
    }

    // r1 = 3*(4+3+2+1) + 2 = 32
    // r2 = (10+5+7) + 2 = 24
    // f = 9, g = 3
    run_aot(source, "32:24:9:3\n")
}
