#![allow(clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::path::PathBuf;
use std::process::Command;

use lang_cgen_py::{PyEmitOptions, PyOutput};
use lang_driver::Compiler;
use lang_session::{Unit, VirtualPackage};
use lang_source::{diag::Code, target::CompileTarget};

fn compile_ril_to_py(
    src: &str,
    unit: Unit,
    entry_name: &str,
) -> Result<PyOutput, Vec<lang_source::diag::Diagnostic>> {
    let mut pkg = VirtualPackage::new(unit);
    pkg.target = CompileTarget::Py;
    pkg.entry = PathBuf::from(entry_name);
    pkg.insert(PathBuf::from(entry_name), src.as_bytes().to_vec());
    let compiler = Compiler::default();
    let opts = PyEmitOptions {
        emit_pyi: unit == Unit::Lib,
        is_executable: unit != Unit::Lib,
        output_file_name: entry_name.replace(".ril", ".py"),
        test_batch: false,
    };
    compiler.compile_py(&pkg, &opts)
}

fn run_py(main_py: &str, extra_files: &[(&str, &str)]) -> (i32, String, String) {
    let dir = tempfile::tempdir().expect("tempdir");
    let entry = dir.path().join("main.py");
    std::fs::write(&entry, main_py).expect("write main.py");
    for (name, content) in extra_files {
        std::fs::write(dir.path().join(name), content).expect("write extra file");
    }
    let out = Command::new("python3")
        .arg(&entry)
        .output()
        .expect("spawn python3");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn py_e2e_core_semantics_trunc_div_nan_derive_recover_and_ctl() {
    let src = r#"
use std/io
use std/platform

eff Log {
    fn write(msg: str) -> ()
}

eff Yield {
    fn emit(x: int) @ctl -> int
}

mut fn run_ctl(mut log: []str) -> int {
    var total = 0
    with @ctl Yield::emit = \v, k -> {
        if v == 2 {
            Ctl::unwind(k)
            total
        } else {
            total = total + v
            Ctl::resume(k, v * 10)
        }
    }
    {
        defer Array::push(mut log, "coro_cleanup")
        let a = Yield::emit(1)
        let _ = Yield::emit(2)
        a + 999
    }
}

fn main() @io -> () {
    with Io::host()
    let big = 1000000000000000000000000000000 + 42
    let td = (-7) / 2
    let tr = (-7) % 2
    let nan = 0.0 / 0.0
    let nan_eq = nan == nan
    let mut m: [str: int] = [:]
    m["a"] = 10
    m["b"] = 20
    let base = .{ x: 1, y: 2 }
    let updated = derive(base, d) {
        d.x = 99
    }
    let rec = Panic::recover(\ -> {
        panic("boom_py")
    })
    let rec_str = match rec {
        Ok(_) -> "ok"
        Err((r)) -> Panic::message(r)
    }
    let mut ctl_log: []str = []
    let ctl_res = run_ctl(mut ctl_log)
    var eff_out = ""
    with Log::write = \s -> { eff_out = "{eff_out}{s}" }
    {
        Log::write("py_eff")
    }
    let ctl_log_s = String::join(ref ctl_log, ",")
    Io::println("big={big}")
    Io::println("trunc={td},{tr}")
    Io::println("nan_eq={nan_eq}")
    Io::println("target={Platform::TARGET}:{Platform::IS_PY}:{Platform::HAS_OS_HOST}")
    Io::println("derive={base.x},{updated.x}")
    Io::println("recover={rec_str}")
    Io::println("ctl={ctl_res}:{ctl_log_s}")
    Io::println("eff={eff_out}")
}
"#;
    let out = compile_ril_to_py(src, Unit::Bin, "core.ril")
        .unwrap_or_else(|diags| panic!("py compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "big=1000000000000000000000000000042",
            "trunc=-3,-1",
            "nan_eq=false",
            "target=py:true:true",
            "derive=1,99",
            "recover=boom_py",
            "ctl=1:coro_cleanup",
            "eff=py_eff",
        ]
    );
}

#[test]
fn py_e2e_decl_py_async_zerocopy_bytes_ffi_error_mut_rollback_and_traps() {
    // 1. Verify `^mut` is rejected on `decl py` with E0912.
    let bad_shared = r#"
ffi(py) PyBad {
    ^mut fn hold(^mut xs: []int) @io -> ()
}
fn main() @io -> () {
    let ^mut a = [1]
    PyBad::hold(^mut a)
}
"#;
    let err = compile_ril_to_py(bad_shared, Unit::Bin, "bad.ril")
        .expect_err("decl py must reject ^mut with E0912");
    assert!(
        err.iter().any(|d| d.code == Some(Code::E0912)),
        "expected E0912, got: {err:#?}"
    );

    // 2. Full async + zero-copy bytes + Ffi::Error + bool-as-int trap + surrogate trap + mut rollback.
    let src = r#"
use std/ffi
use std/io

ffi(py) PyAudio {
    fn async_echo(data: bytes) @io @Ffi::Async -> bytes
    fn bool_trap() @io -> !<int, Ffi::Error>
    fn surrogate_trap() @io -> !<str, Ffi::Error>
    mut fn mutate_then_throw(mut xs: []int) @io -> !<(), Ffi::Error>
    mut fn mutate_ok(mut xs: []int) @io -> ()
}

fn main() @io @Ffi::Async -> () {
    with Io::host()
    let raw = String::encode_utf8("pcm_ok")
    let echoed = PyAudio::async_echo(raw)
    let echoed_txt = match String::decode_utf8(echoed) {
        Some(s) -> s
        None -> "bad"
    }
    let bt = match PyAudio::bool_trap() {
        Ok(_) -> "UNEXPECTED_OK"
        Err(Ffi::Error::TypeMismatch(_)) -> "TypeMismatch"
        Err(Ffi::Error::HostThrow(_)) -> "HostThrow"
    }
    let st = match PyAudio::surrogate_trap() {
        Ok(_) -> "UNEXPECTED_OK"
        Err(Ffi::Error::TypeMismatch(_)) -> "TypeMismatch"
        Err(Ffi::Error::HostThrow(_)) -> "HostThrow"
    }
    let mut xs = [1, 2, 3]
    let rb = match PyAudio::mutate_then_throw(mut xs) {
        Ok() -> "ok"
        Err(Ffi::Error::HostThrow(info)) -> "{info.name}:{info.message}"
        Err(Ffi::Error::TypeMismatch(_)) -> "TypeMismatch"
    }
    let after_rb = if len(ref xs) == 3 { "{xs[0]},{xs[1]},{xs[2]}" } else { "bad" }
    PyAudio::mutate_ok(mut xs)
    let after_ok = if len(ref xs) == 3 { "{xs[0]},{xs[1]},{xs[2]}" } else { "bad" }
    Io::println("{echoed_txt}|{bt}|{st}|{rb}:{after_rb}|{after_ok}")
}
"#;
    let out = compile_ril_to_py(src, Unit::Bin, "audio.ril")
        .unwrap_or_else(|diags| panic!("py decl compile failed: {diags:#?}"));
    // Verify companion `audio.decl.pyi` uses `@staticmethod` Protocol.
    assert_eq!(out.ffi_contracts.len(), 1);
    assert_eq!(out.ffi_contracts[0].0, "audio.decl.pyi");
    assert!(
        out.ffi_contracts[0]
            .1
            .contains("class PyAudioContract(Protocol):")
    );
    assert!(out.ffi_contracts[0].1.contains("@staticmethod"));
    assert!(out.ffi_contracts[0].1.contains("async def async_echo("));

    let ffi_py = r#"
import asyncio

async def async_echo(data: bytes):
    await asyncio.sleep(0)
    # Return memoryview backed by immutable bytes (zero-copy path!)
    return memoryview(data)

def bool_trap():
    # Python bool is a subclass of int; Ril must reject True for int!
    return True

def surrogate_trap():
    return "bad_\ud800_str"

def mutate_then_throw(xs: list[int]):
    xs[0] = 999
    raise RuntimeError("host_boom")

def mutate_ok(xs: list[int]):
    xs[1] = 42
"#;
    let (code, stdout, stderr) = run_py(&out.py, &[("audio.ffi.py", ffi_py)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(
        stdout.trim(),
        "pcm_ok|TypeMismatch|TypeMismatch|RuntimeError:host_boom:1,2,3|1,42,3"
    );
}

#[test]
fn py_e2e_unit_lib_pyi_and_concurrent_asyncio_fiber_isolation() {
    let lib_src = r#"
pub fn add_bounded(a: int |> 0..=100, b: int |> 0..=100) -> int {
    a + b
}
"#;
    let out = compile_ril_to_py(lib_src, Unit::Lib, "math_mod.ril")
        .unwrap_or_else(|diags| panic!("py lib compile failed: {diags:#?}"));
    let pyi = out.pyi.expect("expected math_mod.pyi");
    assert!(
        pyi.contains("def add_bounded(a: int, b: int) -> int: ..."),
        "pyi:\n{pyi}"
    );

    let harness = r#"
import math_mod

ok = math_mod.add_bounded(15, 27)
blocked_range = False
blocked_bool = False
try:
    math_mod.add_bounded(999, 1)
except math_mod.RilBoundaryError:
    blocked_range = True
try:
    math_mod.add_bounded(True, 1)
except math_mod.RilBoundaryError:
    blocked_bool = True
print(f"ok={ok} range={blocked_range} bool={blocked_bool}")
"#;
    let (code, stdout, stderr) = run_py(harness, &[("math_mod.py", &out.py)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "ok=42 range=True bool=True");
}

#[test]
fn py_e2e_std_net_sim_and_async_host_loopback() {
    let source = r#"
use std/io
use std/net
use std/time

fn main() @io -> () {
    let sim_out = {
        with Time::simulate(500)
        let cfg = Net::SimulationConfig::(.{ dns: ["bot.local": ["10.0.0.7"]], latency_ms: 15 })
        Net::simulate(cfg, \ -> {
            let ips = match Net::resolve("bot.local") {
                Ok(xs) -> xs
                Err(e) -> panic(Net::message(e))
            }
            let ip = if len(ips) == 1 { ips[0] } else { "bad" }
            let t = Time::now_ms()
            "{ip}:{t}"
        })
    }
    let timeout_out = {
        with Time::simulate(500)
        let cfg = Net::SimulationConfig::(.{ dns: ["bot.local": ["10.0.0.7"]], latency_ms: 15 })
        let mut cleaned: []int = []
        let timed = Time::sleep_budget(5, \ -> {
            Net::simulate(cfg, \ -> {
                defer Array::push(mut cleaned, 1)
                match Net::resolve("bot.local") {
                    Ok(_) -> ()
                    Err(_) -> ()
                }
                "no"
            })
        })
        match timed {
            Time::Timeout::TimedOut -> if len(ref cleaned) == 1 && Time::now_ms() == 505 { "to" } else { "bad" }
            Time::Timeout::Completed(s) -> s
        }
    }

    let host_out = {
        with Net::host()
        let listener = match Net::Tcp::listen(Net::SocketAddress::(.{ host: "127.0.0.1", port: 0 })) {
            Ok(l) -> l
            Err(e) -> panic(Net::message(e))
        }
        defer Net::Tcp::close_listener(listener)
        let bound = match Net::Tcp::local_address(ref listener) {
            Ok(a) -> a
            Err(e) -> panic(Net::message(e))
        }
        let client = match Net::Tcp::connect(bound) {
            Ok(s) -> s
            Err(e) -> panic(Net::message(e))
        }
        defer Net::Tcp::close_stream(client)
        let (server, _) = match Net::Tcp::accept(ref listener) {
            Ok(pair) -> pair
            Err(e) -> panic(Net::message(e))
        }
        defer Net::Tcp::close_stream(server)
        let _ = match Net::Tcp::write(ref client, String::encode_utf8("py_tcp")) {
            Ok(n) -> n
            Err(e) -> panic(Net::message(e))
        }
        let got = match Net::Tcp::read(ref server, 32) {
            Ok(b) -> b
            Err(e) -> panic(Net::message(e))
        }
        String::decode_utf8(got) ?? "bad"
    }

    with Time::host()
    with Io::host()
    Time::sleep_ms(5)
    Io::println("{sim_out}:{timeout_out}|{host_out}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "net_py.ril")
        .unwrap_or_else(|diags| panic!("py net compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "10.0.0.7:515:to|py_tcp");

    // Also verify `Net::host` is rejected statically with E0911 on `js/browser`.
    let mut browser_pkg = VirtualPackage::new(Unit::Bin);
    browser_pkg.target = CompileTarget::JsBrowser;
    browser_pkg.no = CompileTarget::JsBrowser.default_no();
    browser_pkg.insert(browser_pkg.entry.clone(), source.as_bytes().to_vec());
    let browser_res = Compiler::default().check(&browser_pkg, lang_session::Stage::Access);
    assert!(
        browser_res
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0911)),
        "expected E0911 for Net::host on js/browser, got: {:#?}",
        browser_res.result.diagnostics
    );
}

#[test]
fn py_e2e_asyncio_cancellation_unwinds_ril_defers() {
    let lib_src = r#"
use std/ffi
use std/io
use std/time

ffi(py) PyHost {
    fn yield_once() @io @Ffi::Async -> ()
}

pub fn sleep_with_defer() @io @Ffi::Async -> () {
    with Io::host()
    with Time::host()
    defer Io::println("defer_ran")
    PyHost::yield_once()
    Time::sleep_ms(5000)
}
"#;
    let out = compile_ril_to_py(lib_src, Unit::Lib, "cancel_mod.ril")
        .unwrap_or_else(|diags| panic!("py cancel compile failed: {diags:#?}"));
    let ffi_py = r#"
import asyncio

async def yield_once():
    await asyncio.sleep(0)
"#;
    let harness = r#"
import asyncio
import cancel_mod

async def driver():
    task = asyncio.create_task(cancel_mod.sleep_with_defer())
    await asyncio.sleep(0.03)
    task.cancel()
    cancelled = False
    try:
        await task
    except asyncio.CancelledError:
        cancelled = True
    print(f"cancelled={cancelled}")

asyncio.run(driver())
"#;
    let (code, stdout, stderr) = run_py(
        harness,
        &[("cancel_mod.py", &out.py), ("cancel_mod.ffi.py", ffi_py)],
    );
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines, vec!["defer_ran", "cancelled=True"]);
}

#[test]
fn py_target_u64_i64_bitops_and_endian_parity() {
    let source = r#"
use std/io
use std/bits
use std/endian
use std/sys

fn main() @io -> () {
    let a |> U64 = 0xFEDCBA9876543210
    let b |> U64 = 0x0123456789ABCDEF
    let s0 = Bits::wrapping_add_u64(a, b)
    let s1 = Bits::wrapping_mul_u64(s0, 0x9E3779B97F4A7C15)
    let r = Bits::rotate_right_u64(b, 13)
    let bs = Bits::swap_bytes_u64(a)
    let c = Bits::count_ones_u64(s1) + Bits::leading_zeros_u64(bs) + Bits::trailing_zeros_u64(r)
    let out = Bits::wrapping_add_u64(macro(bits { int: {s1} xor {bs} }), c)
    let mut raw: [8]U8 = [per 0..8 as _ -> 0]
    Endian::write_u64_be(mut raw, 0, out)
    let roundtrip = Endian::read_u64_be(ref raw, 0)
    let min_i64 |> I64 = -9223372036854775808
    let shifted = macro(bits { int: {min_i64} shift_right 3 })
    with Io::output_host()
    Io::println("{roundtrip}:{shifted}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "u64_py.ril")
        .unwrap_or_else(|diags| panic!("u64 py compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");

    let a: u64 = 0xFEDC_BA98_7654_3210;
    let b: u64 = 0x0123_4567_89AB_CDEF;
    let s0 = a.wrapping_add(b);
    let s1 = s0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let c = u64::from(s1.count_ones())
        + u64::from(a.swap_bytes().leading_zeros())
        + u64::from(b.rotate_right(13).trailing_zeros());
    let expected = (s1 ^ a.swap_bytes()).wrapping_add(c);
    assert_eq!(stdout.trim(), format!("{expected}:{}", i64::MIN >> 3));
}

#[test]
fn py_target_f32_rounding_bitcast_and_math_parity() {
    let source = r#"
use std/io
use std/endian
use std/sys

fn main() @io -> () {
    let p24: f32 = 16777216.0
    let rounded = p24 + 1.0 == p24
    let r = Math::sqrt<f32>(9.0) + 1.5
    let bits = Float::to_bits_u32(r)
    let mut raw: [4]U8 = [per 0..4 as _ -> 0]
    Endian::write_f32_le(mut raw, 0, Float::from_bits_u32(bits))
    let rt_bits = Float::to_bits_u32(Endian::read_f32_le(ref raw, 0))
    let f64_bits = Float::to_bits_u64(Float::to_f64(r))
    let nan32 = Float::from_bits_u32(0x7FC01234)
    let nan64 = Float::from_bits_u64(0x7FF800000000ABCD)
    if Float::to_bits_u32(nan32) != 0x7FC01234 ||
        Float::to_bits_u64(nan64) != 0x7FF800000000ABCD ||
        Float::to_int_truncating(nan32) != None ||
        Float::to_int_truncating(-3.75) != Some(-3) {
        panic("bad floating-point conversion")
    }
    with Io::output_host()
    Io::println("{rounded}:{rt_bits}:{f64_bits}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "f32_py.ril")
        .unwrap_or_else(|diags| panic!("f32 py compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(
        stdout.trim(),
        format!("true:{}:{}", 4.5f32.to_bits(), 4.5f64.to_bits())
    );
}

#[test]
fn py_target_arena_fixed_oom_scoped_in_region_with_capacity_and_symbol_export() {
    let source = r#"
use std/io
use std/sys

type Log = .{ var a |> U8, var b |> U8 }

mut fn inner_fill(n |> U32, mut log: Log) -> U32 {
    defer { log.a = 9 }
    let mut xs: []U32 = Array::with_capacity(n)
    per 0..n as i {
        Array::push(mut xs, i)
    }
    if len(ref xs) == n && n > 0 { xs[n - 1] } else { 0 }
}

fn main() @io -> () {
    let mut small: [32]U8 = [per 0..32 as _ -> 0]
    let mut log: Log = Log.{ var a: 0, var b: 0 }
    let oom_res: !<U32, Sys::AllocError> = Sys::Arena::fixed(mut small, \ref _ -> {
        defer { log.b = 8 }
        inner_fill(32, mut log)
    })
    let oom_ok = match oom_res {
        Err(Sys::AllocError::OutOfMemory) -> log.a == 9 && log.b == 8
        _ -> false
    }

    let mut keep: []int = Array::with_capacity(4)
    let dual_res = Sys::Arena::scoped(1024, \ref outer -> {
        let scratch: []U32 = [3, 6, 9]
        per scratch as x {
            Sys::Arena::in_region(ref outer, \ -> {
                Array::push(mut keep, x + 1)
            })
        }
    })
    let dual_ok = match dual_res {
        Ok(()) -> keep == [4, 7, 10]
        Err(_) -> false
    }
    with Io::output_host()
    Io::println("{oom_ok}:{dual_ok}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "arena_py.ril")
        .unwrap_or_else(|diags| panic!("arena py compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "true:true");

    let lib_src = r#"
use std/ffi

meta[Ffi::Symbol::("py_custom_add")]
pub fn add_pair(a |> U32, b |> U32) -> int {
    a + b
}
"#;
    let lib_out = compile_ril_to_py(lib_src, Unit::Lib, "sym_py.ril")
        .unwrap_or_else(|diags| panic!("sym py lib compile failed: {diags:#?}"));
    let pyi = lib_out.pyi.expect("pyi expected");
    assert!(pyi.contains("def py_custom_add("), "pyi:\n{pyi}");
    let harness = r#"
from sym_py import py_custom_add
print(py_custom_add(19, 23))
"#;
    let (lcode, lout, lerr) = run_py(harness, &[("sym_py.py", &lib_out.py)]);
    assert_eq!(lcode, 0, "stderr:\n{lerr}\nstdout:\n{lout}");
    assert_eq!(lout.trim(), "42");
}

#[test]
fn py_target_par_join_split_mut_atomic_mutex_and_channel() {
    let source = r#"
use std/io
use std/parallel
use std/sync
use std/sys

type Counter = .{ var total: int }

mut fn par_double(mut xs: [n]int) @no(ctl, block) -> () {
    let m = len(ref xs)
    if m <= 2 {
        loop 0..m as i {
            xs[i] = xs[i] * 2
            recur(i + 1)
        }
    } else {
        let mid = m / 2
        Array::split_mut(mut xs, mid, \mut left, mut right -> {
            let _ = Parallel::join((\-> par_double(mut left), \-> par_double(mut right)))
            ()
        })
    }
}

fn main() @io -> () {
    with Io::host()
    with Sync::host()
    let mut arr = [1, 2, 3, 4, 5, 6]
    par_double(mut arr)
    let sum = arr[0] + arr[1] + arr[2] + arr[3] + arr[4] + arr[5]

    let cell = Sync::SharedCell::create(0)
    let res = Panic::recover(\-> {
        let _ = Parallel::join((
            \-> { panic("left_boom"); 0 },
            \-> { Sync::SharedCell::store(cell, 7); 1 },
        ))
        0
    })
    let ok_p = match res {
        Err(_) -> true
        Ok(_) -> false
    }
    let sibling_ran = if ok_p { Sync::SharedCell::load(cell) } else { 0 }

    let mval = match Sync::Mutex::scoped(Counter.{ var total: 10 }, \ref m -> {
        let _ = Parallel::join((
            \-> Sync::Mutex::lock(ref m, \mut c -> { c.total += 5 }),
            \-> Sync::Mutex::lock(ref m, \mut c -> { c.total += 7 }),
        ))
        Sync::Mutex::get(ref m).total
    }) {
        Ok(v) -> v
        Err(_) -> 0
    }

    let (tx, rx) = match Sync::Channel::create<[]int>(4) {
        Ok(p) -> p
        Err(_) -> panic("oom")
    }
    defer Sync::Channel::close_receiver(rx)
    let shared = [1, 2]
    match Sync::Channel::try_send(tx, shared) { Ok(()) -> (); Err(_) -> () }
    match Sync::Channel::try_send_new(tx, [3, 4]) { Ok(()) -> (); Err(_) -> () }
    Sync::Channel::close_sender(tx)
    let Ok(mut g1) = Sync::Channel::receive_new(ref rx) else {
        panic("closed")
    }
    if len(ref g1) > 0 { g1[0] = 88 }
    let Ok(mut g2) = Sync::Channel::receive_new(ref rx) else {
        panic("closed")
    }
    if len(ref g2) > 0 { g2[0] = 99 }
    let g1_0 = g1?[0] ?? 0
    let g2_0 = g2?[0] ?? 0
    let cpus = Parallel::available_parallelism()
    Io::println("{sum}:{sibling_ran}:{mval}:{shared[0]}:{g1_0}:{g2_0}:{cpus}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "par_py.ril")
        .unwrap_or_else(|diags| panic!("par py compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "42:7:22:1:88:99:1");
}

#[test]
fn py_e2e_seq_and_split_mut_on_sys_buffer() {
    let source = r#"
use std/io
use std/parallel
use std/bits
use std/sys

type Point = .{ x |> U32, y |> U32 }

mut fn scale_seq(mut xs: [k]U32, factor |> U32) -> () {
    let n = len(ref xs)
    if n <= 2 {
        loop 0..n as i {
            xs[i] = Bits::wrapping_mul_u32(xs[i], factor)
            recur(i + 1)
        }
    } else {
        let mid = n / 2
        Array::split_mut(mut xs, mid, \mut left, mut right -> {
            let _ = Parallel::join((
                \-> scale_seq(mut left, factor),
                \-> scale_seq(mut right, factor),
            ))
            ()
        })
    }
}

ref fn sum_seq(ref xs: []U32) -> int {
    let n = len(ref xs)
    loop 0..n as i, 0 as acc {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}

fn main() @io -> () {
    with Io::host()
    let Ok(mut buf) = Sys::Buffer::alloc<U32>(8, 0) else { return () }
    defer Sys::Buffer::free(buf)
    loop 0..8 as i {
        buf[i] = i + 1
        recur(i + 1)
    }
    scale_seq(mut buf, 2)
    let s1 = sum_seq(ref buf)
    -- Verify Python memoryview views are released on normal exit so resize succeeds without BufferError.
    let r1 = Sys::Buffer::resize(mut buf, 10, 5)
    let s2 = sum_seq(ref buf)

    -- Verify memoryview views are also released on unwind (panic recovery) so defer resize succeeds without BufferError!
    let rec = Panic::recover(\-> {
        let Ok(mut ubuf) = Sys::Buffer::alloc<U32>(4, 3) else {
            return 0
        }
        defer {
            let _ = Sys::Buffer::resize(mut ubuf, 6, 1)
            Sys::Buffer::free(ubuf)
        }
        Sys::Buffer::split_mut(mut ubuf, 2, \mut l, mut r -> {
            l[0] = 11
            r[0] = 22
            if r[0] == 22 {
                panic("boom")
            } else {
                0
            }
        })
    })
    let panicked = match rec {
        Err(_) -> true
        Ok(_) -> false
    }

    let Ok(mut pts) = Sys::Buffer::alloc<Point>(4, Point.{ x: 1, y: 2 }) else { return () }
    defer Sys::Buffer::free(pts)
    Sys::Buffer::split_mut(mut pts, 2, \mut l, mut r -> {
        l[0] = Point.{ x: 10, y: 20 }
        r[1] = Point.{ x: 30, y: 40 }
    })
    let p_sum = pts[0].x + pts[0].y + pts[1].x + pts[3].x + pts[3].y
    Io::println("{s1}:{r1}:{s2}:{panicked}:{p_sum}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "split_buf_py.ril")
        .unwrap_or_else(|diags| panic!("split_buf_py compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "72:true:82:true:101");
}

#[test]
fn py_e2e_conc_sim_host_race_scope_blocking_and_shared_cell() {
    let source = r#"
use std/task
use std/io
use std/net
use std/sync
use std/time

type State = .{ var count: int, var trace: []int }

fn log_ev(cell: Sync::SharedCell<State>, v: int) @Sync -> () {
    let _ = Sync::SharedCell::update(cell, \snap -> {
        let next = derive(snap, d) {
            d.count += 1
            Array::push(mut d.trace, v)
        }
        (next, ())
    })
}

fn main() @io -> () {
    -- 1. `SharedCell` RCU `derive` update + panic rollback.
    let cell = Sync::SharedCell::create(State.{ var count: 10, var trace: [] })
    let (rb_ok, c_val) = {
        with Sync::host()
        let _ = Sync::SharedCell::update(cell, \snap -> (derive(snap, d) { d.count += 5 }, ()))
        let rb = Panic::recover(\-> {
            Sync::SharedCell::update(cell, \snap -> {
                let _ = derive(snap, d) { d.count += 99 }
                if snap.count >= 0 { panic("py_rcu_abort") }
                (snap, 0)
            })
        })
        let rb_ok = match rb { Err(_) -> 1; Ok(_) -> 0 }
        (rb_ok, Sync::SharedCell::load(cell).count)
    }

    -- 2. Deterministic `Task::simulate` + `Net::simulate` + `Task::race` + `defer` LIFO unwind.
    let sim_res = Task::simulate(2026, 0, \-> {
        let log = Sync::SharedCell::create(State.{ var count: 0, var trace: [] })
        let cfg = Net::SimulationConfig::(.{ latency_ms: 500 })
        Net::simulate(cfg, \-> {
            let l = match Net::Tcp::listen(Net::SocketAddress::(.{ host: "127.0.0.1", port: 0 })) {
                Ok(x) -> x
                Err(e) -> panic(Net::message(e))
            }
            defer Net::Tcp::close_listener(l)
            let addr = match Net::Tcp::local_address(ref l) {
                Ok(a) -> a
                Err(e) -> panic(Net::message(e))
            }
            let w = Task::race(
                \-> {
                    defer log_ev(log, 1)
                    defer log_ev(log, 2)
                    match Net::Tcp::connect(addr) {
                        Ok(s) -> {
                            defer Net::Tcp::close_stream(s)
                            "ok"
                        }
                        Err(_) -> "err"
                    }
                },
                \-> {
                    Time::sleep_ms(100)
                    77
                },
            )
            let wv = match w { Task::Winner::Second(n) -> n; Task::Winner::First(_) -> 0 }
            let evs = Sync::SharedCell::load(log).trace
            let e0 = evs?[0] ?? 0
            let e1 = evs?[1] ?? 0
            let t = Time::now_ms()
            "{wv}:{t}:{e0},{e1}"
        })
    })

    -- 3. `Task::host` + `asyncio` `Task::scope`/`spawn`/`join`/`race` + `to_thread` `Task::blocking`.
    let host_res = Task::host(\-> {
        with Task::scope() as mut s
        let t1 = Task::spawn(mut s, \-> {
            Task::yield_now()
            Time::sleep_ms(5)
            20
        })
        let t2 = Task::spawn(mut s, \-> Task::blocking(\-> 22))
        let sum = Task::await(t1) + Task::await(t2)
        let rw = Task::race(
            \-> { Time::sleep_ms(200); "slow" },
            \-> { Time::sleep_ms(5); "fast" },
        )
        let r_s = match rw { Task::Winner::Second(x) -> x; Task::Winner::First(x) -> x }
        "{sum}:{r_s}"
    })

    -- 4. Multi-hop `Task::simulate` exact runnable accounting: sibling yields + nested joins must
    --    all finish at `now_ms == 0` BEFORE the 50ms timer wakes, deterministically across runs.
    let run_det = \-> Task::simulate(77, 0, \-> {
        let log = Sync::SharedCell::create(State.{ var count: 0, var trace: [] })
        with Task::scope() as mut s
        let sleeper = Task::spawn(mut s, \-> {
            Time::sleep_ms(50)
            log_ev(log, 999)
            Time::now_ms()
        })
        let worker = Task::spawn(mut s, \-> {
            {
                with Task::scope() as mut inner
                let c1 = Task::spawn(mut inner, \-> {
                    Task::yield_now()
                    Task::yield_now()
                    log_ev(log, Time::now_ms() + 1)
                })
                let c2 = Task::spawn(mut inner, \-> {
                    Task::yield_now()
                    log_ev(log, Time::now_ms() + 2)
                })
                Task::await(c1)
                Task::await(c2)
            }
            log_ev(log, Time::now_ms() + 3)
        })
        Task::await(worker)
        let wake_t = Task::await(sleeper)
        let tr = Sync::SharedCell::load(log).trace
        let last = tr?[len(tr) - 1] ?? 0
        "{wake_t}:{len(tr)}:{last}:{tr?[0] ?? 0}:{tr?[1] ?? 0}:{tr?[2] ?? 0}"
    })
    let d1 = run_det()
    let d2 = run_det()
    let det_eq = if d1 == d2 { 1 } else { 0 }

    with Io::host()
    Io::println("{c_val}:{rb_ok}|{sim_res}|{host_res}|{det_eq}:{d1}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "conc_py.ril")
        .unwrap_or_else(|diags| panic!("py conc compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert!(
        stdout
            .trim()
            .starts_with("15:1|77:100:2,1|42:fast|1:50:4:999:")
            && stdout.trim().ends_with(":3"),
        "unexpected py conc output: {}",
        stdout.trim()
    );
}

#[test]
fn py_runtime_tree_shaking_py_compile_matrix() {
    let dir = tempfile::tempdir().expect("tempdir");

    let mut cases: Vec<(&str, lang_mir::RuntimeFeatures)> = vec![
        ("CORE", lang_mir::RuntimeFeatures::CORE),
        ("ALL", lang_mir::RuntimeFeatures::ALL),
    ];
    for &(name, feat) in lang_mir::RuntimeFeatures::ALL_NAMED {
        cases.push((name, feat));
    }

    for (name, feat) in cases {
        let py = lang_cgen_py::slice_runtime(feat);
        let probe = format!(
            "{py}\n_probe_rt = _RilRuntime([], [])\nassert _probe_rt.fiber.unwind_state == _UNWIND_NONE\n"
        );
        let path = dir.path().join(format!("matrix_{name}.py"));
        std::fs::write(&path, &probe).expect("write matrix py");

        let compile = Command::new("python3")
            .args(["-m", "py_compile"])
            .arg(&path)
            .output()
            .expect("spawn python3 -m py_compile");
        assert!(
            compile.status.success(),
            "py_compile failed for feature={name}:\n{}",
            String::from_utf8_lossy(&compile.stderr)
        );

        let exec = Command::new("python3")
            .arg(&path)
            .output()
            .expect("spawn python3");
        assert!(
            exec.status.success(),
            "python3 runtime init failed for feature={name}:\n{}",
            String::from_utf8_lossy(&exec.stderr)
        );
    }

    // Also verify zero undefined globals (F821) across every feature slice when ruff is available.
    let venv_ruff = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("runtime/.venv/bin/ruff");
    let ruff_bin = if venv_ruff.exists() {
        Some(venv_ruff)
    } else if Command::new("ruff")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        Some(PathBuf::from("ruff"))
    } else {
        None
    };
    if let Some(ruff) = ruff_bin {
        let f821 = Command::new(ruff)
            .args(["check", "--no-cache", "--isolated", "--select", "F821"])
            .arg(dir.path())
            .output()
            .expect("spawn ruff F821 check");
        assert!(
            f821.status.success(),
            "undefined globals (F821) detected in sliced Python runtime matrix:\n{}{}",
            String::from_utf8_lossy(&f821.stdout),
            String::from_utf8_lossy(&f821.stderr)
        );
    }
}

#[test]
fn py_minimal_arithmetic_tree_shakes_runtime_and_drops_asyncio() {
    let source = r#"
fn add(a: int, b: int) -> int {
    a + b
}

fn main() -> () {
    let x = add(20, 22)
    let _ = x
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "min_arith.ril")
        .unwrap_or_else(|diags| panic!("py min_arith compile failed: {diags:#?}"));
    let full_len = lang_cgen_py::slice_runtime(lang_mir::RuntimeFeatures::ALL).len();
    let emitted_len = out.py.len();
    assert!(
        emitted_len * 100 < full_len * 35,
        "expected minimal arithmetic Python bundle ({emitted_len} bytes) to be <35% of full runtime ({full_len} bytes)"
    );
    for forbidden in [
        "import asyncio",
        "asyncio.run(",
        "import socket",
        "import subprocess",
        "import threading",
        "import importlib",
        "def _run_async(",
        "def _ffi_call(",
        "class _SimContext:",
        "sys_arena_new",
        "net_tcp_connect",
        "mutex_new",
    ] {
        assert!(
            !out.py.contains(forbidden),
            "minimal arithmetic Python output should not contain `{forbidden}`"
        );
    }
    assert!(
        out.py.contains("_run_sync(_rt, _fn_"),
        "expected synchronous `_run_sync` entrypoint for non-async executable"
    );
    let (code, _stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "min_arith.py failed:\n{stderr}");
}

#[test]
fn py_e2e_conc_channel_watch_race_any_timeout_signal_sim_and_nested_scope_cancel() {
    let source = r#"
use std/task
use std/io
use std/process
use std/sync
use std/time

type Log = .{ var trace: []int }

fn push_ev(cell: Sync::SharedCell<Log>, v: int) @Sync -> () {
    let _ = Sync::SharedCell::update(cell, \s -> (derive(s, d) { Array::push(mut d.trace, v) }, ()))
}

fn main() @io -> () {
    let res = Task::simulate(2026, 0, \-> {
        let Ok((tx, rx)) = Sync::Channel::create<int>(1) else { panic("oom") }
        defer Sync::Channel::close_receiver(rx)
        let chan_sum = {
            with Task::scope() as mut s
            let p = Task::spawn(mut s, \-> {
                match Sync::Channel::send(tx, 10) { Ok(()) -> (); Err(_) -> () }
                match Sync::Channel::send(tx, 25) { Ok(()) -> (); Err(_) -> () }
                Sync::Channel::close_sender(tx)
            })
            let a = match Sync::Channel::receive(ref rx) { Ok(v) -> v; Err(_) -> 0 }
            let b = match Sync::Channel::receive(ref rx) { Ok(v) -> v; Err(_) -> 0 }
            Task::await(p)
            a + b
        }

        let (wtx, wrx) = Task::Watch::create<int>(1)
        let (_, v0) = Task::Watch::latest(wrx)
        let watch_val = {
            with Task::scope() as mut s
            let obs = Task::spawn(mut s, \-> {
                match Task::Watch::changed_since(wrx, v0) {
                    Ok(v, _) -> v
                    Err(_) -> -1
                }
            })
            Time::sleep_ms(10)
            Task::Watch::send(wtx, 99)
            Task::Watch::close(wtx)
            Task::await(obs)
        }

        -- Nested `Task::scope` inside `Task::timeout`: exercises Python async unwind `_drain()`.
        let nlog = Sync::SharedCell::create(Log.{ var trace: [] })
        let nested_to = match Task::timeout(15, \-> {
            with Task::scope() as mut inner
            let child = Task::spawn(mut inner, \-> {
                defer push_ev(nlog, 88)
                Time::sleep_ms(200)
                1
            })
            Task::await(child)
        }) {
            Time::Timeout::TimedOut -> 1
            Time::Timeout::Completed(_) -> 0
        }
        let ntr = Sync::SharedCell::load(nlog).trace

        let tasks: []Task::TaskFn<int, @Time::Sleep> = [
            \-> { Time::sleep_ms(100); 100 },
            \-> { Time::sleep_ms(20); 7 },
            \-> { Time::sleep_ms(150); 300 },
        ]
        let (widx, wval) = Task::race_any(tasks)

        let sig_ok = Process::signal_simulate([(25, Process::SignalKind::Term)], \-> {
            match Task::timeout(100, \-> {
                Process::Signal::wait(Process::SignalKind::Term)
                1
            }) {
                Time::Timeout::Completed(x) -> x
                Time::Timeout::TimedOut -> 0
            }
        })

        "{chan_sum}|{watch_val}|{nested_to}:{ntr?[0] ?? 0}|{widx}:{wval}|{sig_ok}"
    })
    with Io::host()
    Io::println(res)
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "conc_b1_py.ril")
        .unwrap_or_else(|diags| panic!("py conc_b1 compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "35|99|1:88|1:7|1");
}

#[test]
fn py_e2e_fs_atomic_ota_unix_sockets_and_csprng() {
    let source = r#"
use std/task
use std/random
use std/fs
use std/io
use std/net
use std/path
use std/sys

fn main() @io -> () {
    let td = match Fs::TempDir::create("ril_py_b2_") {
        Ok(d) -> d
        Err(e) -> panic(Fs::message(e))
    }
    defer Fs::TempDir::cleanup(td)
    let root = Fs::TempDir::path(ref td)

    let fs_ok = {
        with Fs::host()
        let p1 = Path::join(root, "a.bin")
        let lnk = Path::join(root, "cur")
        match Fs::write_atomic(p1, bytes"PY_OTA") { Ok() -> (); Err(e) -> panic(Fs::message(e)) }
        match Fs::set_mode(p1, 0o755) { Ok() -> (); Err(e) -> panic(Fs::message(e)) }
        match Fs::symlink(p1, lnk) { Ok() -> (); Err(e) -> panic(Fs::message(e)) }
        let tgt = match Fs::read_link(lnk) { Ok(t) -> t; Err(e) -> panic(Fs::message(e)) }
        let data = match Fs::read_bytes(lnk) { Ok(d) -> d; Err(e) -> panic(Fs::message(e)) }
        if tgt == p1 && data == bytes"PY_OTA" { 1 } else { 0 }
    }

    let unix_msg = Task::host(\-> {
        with Net::host()
        let sp = Path::join(root, "py.sock")
        let ul = match Net::Unix::listen(sp) { Ok(l) -> l; Err(e) -> panic(Net::message(e)) }
        defer Net::Unix::close_listener(ul)
        with Task::scope() as mut s
        let cli = Task::spawn(mut s, \-> {
            let uc = match Net::Unix::connect(sp) { Ok(c) -> c; Err(e) -> panic(Net::message(e)) }
            defer Net::Unix::close_stream(uc)
            match Net::Unix::write(ref uc, bytes"py_unix") { Ok(_) -> (); Err(e) -> panic(Net::message(e)) }
        })
        let srv = match Net::Unix::accept(ref ul) { Ok(a) -> a; Err(e) -> panic(Net::message(e)) }
        defer Net::Unix::close_stream(srv)
        let got = match Net::Unix::read(ref srv, 16) { Ok(b) -> b; Err(e) -> panic(Net::message(e)) }
        Task::await(cli)
        String::decode_utf8(got) ?? ""
    })

    let mut rbuf: [16]U8 = [per 0..16 as _ -> 0]
    match Random::fill(mut rbuf) { Ok() -> (); Err(_) -> panic("random failed") }
    let seeded_ok = {
        with Random::seeded(42)
        let Ok(b1) = Random::next_bytes(8) else { panic("entropy failed") }
        len(b1) == 8
    }
    let host_ok = {
        with Random::host()
        let Ok(b2) = Random::next_bytes(12) else { panic("entropy failed") }
        len(b2) == 12
    }
    with Io::host()
    Io::println("{fs_ok}|{unix_msg}|{seeded_ok}|{host_ok}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "b2_py.ril")
        .unwrap_or_else(|diags| panic!("py b2 compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "1|py_unix|true|true");
}

#[test]
fn py_e2e_width_specialized_atomics() {
    let source = r#"
use std/io
use std/sync
use std/sys

let static_ticks = Sys::Atomic::static_cell<U32>(10)

fn main() @io -> () {
    with Io::host()
    with Sync::host()
    let _ = Sys::Atomic::fetch_add(ref static_ticks, 5)
    let st_res = Sys::Atomic::load(ref static_ticks)
    let u8_res = Sys::Atomic::scoped<U8>(254, \ref a -> {
        let _ = Sys::Atomic::fetch_add(ref a, 5)
        Sys::Atomic::load(ref a)
    })
    let u32_res = Sys::Atomic::scoped<U32>(0xFFFFFFFF, \ref a -> {
        let _ = Sys::Atomic::fetch_add(ref a, 3)
        Sys::Atomic::load(ref a)
    })
    let i32_res = Sys::Atomic::scoped<I32>(-10, \ref a -> {
        let _ = Sys::Atomic::fetch_sub(ref a, 5)
        match Sys::Atomic::compare_exchange(ref a, -15, -2) {
            Ok(_) -> Sys::Atomic::load(ref a)
            Err(_) -> 0
        }
    })
    let b_res = Sys::Atomic::scoped<bool>(false, \ref b -> {
        let _ = Sys::Atomic::swap(ref b, true)
        Sys::Atomic::load(ref b)
    })
    Io::println("{u8_res}|{u32_res}|{i32_res}|{b_res}|{st_res}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "b3_atomics.ril")
        .unwrap_or_else(|diags| panic!("py b3 atomics compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "3|2|-2|true|15");
}

#[test]
fn py_e2e_sys_buffer_zerocopy_memoryview_ffi() {
    let source = r#"
use std/ffi
use std/io
use std/random
use std/sys

type Vec2 = .{ x |> I32, y |> I32 }

ffi(py) AudioPy {
    mut fn scale_pcm(mut pcm: Sys::Buffer<f32>, factor: f64) @io -> bool
    ref fn inspect_frame(ref frame: Sys::Buffer<U8>) @io -> int
    mut fn throw_after_write(mut pcm: Sys::Buffer<f32>) @io -> !<(), Ffi::Error>
    fn check_released_aliases() @io -> bool
    mut fn touch_i64(mut xs: Sys::Buffer<I64>) @io -> bool
    ref fn touch_recs(ref recs: Sys::Buffer<Vec2>) @io -> bool
}

fn main() @io -> () {
    with Io::host()

    let mut pcm = match Sys::Buffer::alloc<f32>(4, 1.5) {
        Ok(b) -> b
        Err(_) -> panic("alloc pcm failed")
    }
    defer Sys::Buffer::free(pcm)
    if len(ref pcm) < 4 { panic("bad pcm len") }
    pcm[1] = 2.5
    let sync_ok = AudioPy::scale_pcm(mut pcm, 2.0)
    let threw_ok = match AudioPy::throw_after_write(mut pcm) {
        Err(_) -> true
        Ok() -> false
    }

    let mut frame = match Sys::Buffer::alloc<U8>(4, 10) {
        Ok(b) -> b
        Err(_) -> panic("alloc frame failed")
    }
    defer Sys::Buffer::free(frame)
    if len(ref frame) < 4 { panic("bad frame len") }
    frame[2] = 42
    let frame_sum = AudioPy::inspect_frame(ref frame)
    let frame_untouched = frame[0] == 10 && frame[2] == 42

    let mut frame2 = match Sys::Buffer::alloc<U8>(4, 0) {
        Ok(b) -> b
        Err(_) -> panic("alloc frame2 failed")
    }
    defer Sys::Buffer::free(frame2)
    let copied = Sys::Buffer::copy_from(mut frame2, 0, ref frame, 0, 4)
    let eq_ok = Sys::Buffer::equal(ref frame, ref frame2)
    let resized = Sys::Buffer::resize(mut frame2, 6, 77)
    let resize_ok = resized && len(ref frame2) == 6 && frame2[5] == 77
    let rand_ok = match Random::fill(mut frame2) {
        Ok() -> true
        Err(_) -> false
    }

    let mut i64s = match Sys::Buffer::alloc<I64>(2, -100) {
        Ok(b) -> b
        Err(_) -> panic("alloc i64s failed")
    }
    defer Sys::Buffer::free(i64s)
    if len(ref i64s) < 2 { panic("bad i64s len") }
    let i64_ok = AudioPy::touch_i64(mut i64s) && len(ref i64s) >= 2 && i64s[0] == -50 && i64s[1] == 9007199254740995

    let mut recs = match Sys::Buffer::alloc<Vec2>(2, Vec2.{ x: 3, y: 4 }) {
        Ok(b) -> b
        Err(_) -> panic("alloc recs failed")
    }
    defer Sys::Buffer::free(recs)
    if len(ref recs) < 2 { panic("bad recs len") }
    recs[1] = Vec2.{ x: 7, y: 8 }
    let rec_opaque_ok = AudioPy::touch_recs(ref recs) && recs[0].x == 3 && recs[1].y == 8

    let released_ok = AudioPy::check_released_aliases()
    if len(ref pcm) < 2 { panic("bad pcm len after") }
    let p0 = pcm[0]
    let p1 = pcm[1]
    Io::println("{sync_ok}|{threw_ok}|{p0}|{p1}|{frame_sum}|{frame_untouched}|{copied}|{eq_ok}|{resize_ok}|{rand_ok}|{i64_ok}|{rec_opaque_ok}|{released_ok}")
}
"#;
    let host_py = r#"
stashed_mut = None
stashed_ref = None
stashed_throw = None


def scale_pcm(pcm: memoryview, factor: float) -> bool:
    global stashed_mut
    if not isinstance(pcm, memoryview) or pcm.readonly or pcm.format != "f" or len(pcm) != 4:
        return False
    stashed_mut = pcm
    for i in range(len(pcm)):
        pcm[i] = pcm[i] * factor
    return True


def inspect_frame(frame: memoryview) -> int:
    global stashed_ref
    if not isinstance(frame, memoryview) or not frame.readonly or len(frame) != 4:
        return -1
    stashed_ref = frame
    # Writing to read-only memoryview MUST raise TypeError!
    try:
        frame[0] = 99
        return -2
    except TypeError:
        pass
    return int(frame[0] + frame[1] + frame[2] + frame[3])


def throw_after_write(pcm: memoryview) -> None:
    global stashed_throw
    stashed_throw = pcm
    pcm[0] = pcm[0] + 1.0
    pcm[1] = pcm[1] + 2.0
    raise RuntimeError("expected_host_error")


def check_released_aliases() -> bool:
    for mv in (stashed_mut, stashed_ref, stashed_throw):
        if mv is None:
            return False
        try:
            _ = mv[0]
            return False
        except ValueError:
            pass
    return True


def touch_i64(xs: memoryview) -> bool:
    if not isinstance(xs, memoryview) or xs.readonly or xs.itemsize != 8 or len(xs) != 2:
        return False
    xs[0] = xs[0] + 50
    xs[1] = 9007199254740995
    return True


def touch_recs(recs: object) -> bool:
    return not isinstance(recs, memoryview)
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "audio_buf.ril")
        .unwrap_or_else(|diags| panic!("py sys_buffer compile failed: {diags:#?}"));
    let contract = out
        .ffi_contracts
        .iter()
        .find(|(name, _)| name == "audio_buf.decl.pyi")
        .map(|(_, text)| text.as_str())
        .expect("expected audio_buf.decl.pyi");
    assert!(
        contract.contains("pcm: memoryview")
            && contract.contains("frame: memoryview")
            && contract.contains("xs: memoryview")
            && contract.contains("recs: object"),
        "unexpected audio_buf.decl.pyi:\n{contract}"
    );
    let (code, stdout, stderr) = run_py(&out.py, &[("audio_buf.ffi.py", host_py)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(
        stdout.trim(),
        "true|true|4.0|7.0|72|true|true|true|true|true|true|true|true"
    );

    // Also test inbound Python -> Ril exported library functions with zero-copy bytearray & array('f')!
    let lib_src = r#"
use std/sys

pub ref fn sum_u8(ref buf: Sys::Buffer<U8>) -> int {
    let n = len(ref buf)
    loop 0..n as i, 0 as acc {
        recur(i + 1, acc + buf[i])
    } else {
        acc
    }
}

pub mut fn double_f32(mut buf: Sys::Buffer<f32>) -> () {
    let n = len(ref buf)
    loop 0..n as i {
        buf[i] = buf[i] * 2.0
        recur(i + 1)
    } else {
        ()
    }
}
"#;
    let lib_out = compile_ril_to_py(lib_src, Unit::Lib, "dsp_lib.ril")
        .unwrap_or_else(|diags| panic!("py dsp_lib compile failed: {diags:#?}"));
    let pyi = lib_out.pyi.as_deref().expect("expected .pyi");
    assert!(
        pyi.contains("buf: memoryview"),
        "expected memoryview type in .pyi:\n{pyi}"
    );
    let runner_py = r#"
import array
import dsp_lib

raw_bytes = bytearray([1, 2, 3, 4])
s = dsp_lib.sum_u8(raw_bytes)
samples = array.array("f", [1.5, -2.0, 3.5])
dsp_lib.double_f32(samples)
print(f"{s}|{samples[0]:.1f}|{samples[1]:.1f}|{samples[2]:.1f}")
"#;
    let (lcode, lout, lerr) = run_py(runner_py, &[("dsp_lib.py", &lib_out.py)]);
    assert_eq!(lcode, 0, "stderr:\n{lerr}\nstdout:\n{lout}");
    assert_eq!(lout.trim(), "10|3.0|-4.0|7.0");
}

#[test]
fn py_e2e_foreign_use_inline_module_specifier() {
    let source = r#"
use std/io

ffi(py: "math") PyMath {
    fn isqrt(n |> Nat) @no(io) -> Nat
}

fn main() @io -> () {
    with Io::host()
    Io::println("{PyMath::isqrt(81)}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "py_math_spec.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "9");
}

#[test]
fn py_e2e_math_system_clock_env_sys_format_structured_errors_and_parity() {
    let source = r#"
use std/env
use std/fs
use std/io
use std/os
use std/path
use std/process
use std/number_text
use std/time

fn main() @io -> () {
    with Os::host()
    let m_ok = Math::log2(16.0) == 4.0 &&
        Math::log10(1000.0) == 3.0 &&
        Math::hypot(3.0, 4.0) == 5.0 &&
        Math::sinh(0.0) == 0.0 &&
        Math::cosh(0.0) == 1.0 &&
        Math::tanh(0.0) == 0.0 &&
        Math::fma(1.0e308, 2.0, -1.0e308) == 1.0e308 &&
        Float::abs(Math::asin(0.5) + Math::acos(0.5) - (Math::PI / 2.0)) < 1.0e-12 &&
        Float::abs(Math::atan(1.0) - (Math::PI / 4.0)) < 1.0e-12 &&
        Float::is_nan(Math::asin(2.0)) &&
        Float::is_nan(Math::log2(-1.0)) &&
        Float::is_nan(Math::log10(-1.0)) &&
        Math::fma<f32>(2.0, 3.0, 4.0) == 10.0

    -- Verify monotonic now_ms (bug #1 fix!) vs wall-clock unix_ms/unix_ns!
    let clk_ok = Time::now_ms() < 60000 &&
        Time::unix_ms() > 1700000000000 &&
        Time::unix_ns() > 1700000000000000000

    let mut mp: [str: int] = Map::with_capacity(8)
    mp["a"] = 1
    let mut st: Set<int> = Set::with_capacity(8)
    Set::insert(mut st, 2)
    let col_ok = mp?["a"] == Some(1) && in(2, ref st)

    let env_ok = len(Env::temp_dir()) > 0 && match Env::executable_path() {
        Ok(p) -> len(p) > 0
        Err(_) -> false
    }

    let mut buf: [32]U8 = [per 0..32 -> 0]
    let ns = match String::encode_utf8_into(mut buf, "hi") { Ok(n) -> n; Err(_) -> 0 }
    let nf = match NumberText::write_f64(mut buf, 3.14) { Ok(n) -> n; Err(_) -> 0 }
    let f32_v: f32 = 1.5
    let nf32 = match NumberText::write_f32(mut buf, f32_v) { Ok(n) -> n; Err(_) -> 0 }
    let fmt_ok = ns == 2 && nf == 4 && nf32 == 3

    -- Verify Python parity bug #3 fixes: Fs::read_dir (name, kind) and Fs::metadata (4-tuple) + Fs::Error::NotFound!
    let td = match Fs::TempDir::create("ril_py_c5_") {
        Ok(d) -> d
        Err(e) -> panic(Fs::message(e))
    }
    defer Fs::TempDir::cleanup(td)
    let root = Fs::TempDir::path(ref td)
    let fpath = Path::join(root, "hello.txt")
    match Fs::write_text(fpath, "world") {
        Ok() -> ()
        Err(e) -> panic(Fs::message(e))
    }
    let dir_ok = match Fs::read_dir(root) {
        Ok(entries) -> len(entries) == 1 && entries[0]._.name == "hello.txt" && entries[0]._.kind == Fs::FileKind::File
        Err(_) -> false
    }
    let meta_ok = match Fs::metadata(fpath) {
        Ok(m) -> m._.kind == Fs::FileKind::File && m._.size == 5 && m._.modified_ms > 1700000000000
        Err(_) -> false
    }
    let fs_err_ok = match Fs::read_bytes("/nonexistent_ril_py_path_987654321") {
        Err(Fs::Error::NotFound) -> true
        _ -> false
    }
    let proc_err_ok = match Process::run(Process::Command::(.{ program: "__nonexistent_ril_py_bin__" })) {
        Err(Process::Error::NotFound) -> true
        _ -> false
    }
    Io::println("{m_ok}|{clk_ok}|{col_ok}|{env_ok}|{fmt_ok}|{dir_ok}|{meta_ok}|{fs_err_ok}|{proc_err_ok}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "commit5_py.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(
        stdout.trim(),
        "true|true|true|true|true|true|true|true|true"
    );
}

#[test]
fn py_phase5_bytes_from_u8_slice_view_map_mut_and_channel_spread() {
    let source = r#"
use std/deque
use std/heap
use std/io
use std/sync
use std/sys

fn main() @io -> () {
    with Io::output_host()
    with Sync::host()
    let raw_arr: []U8 = [72, 105]
    let b1 = Bytes::from_u8_slice(raw_arr)
    let b2 = Bytes::from_u8_slice(b1)
    let Ok(mut sbuf) = Sys::Buffer::alloc<U8>(2, 65) else { panic("alloc") }
    defer Sys::Buffer::free(sbuf)
    sbuf[1] = 66
    let b3 = Bytes::from_u8_slice(ref sbuf)
    let bytes_ok = b1 == bytes"Hi" && b2 == bytes"Hi" && b3 == bytes"AB"

    let mut groups: [str: mut []int] = [:]
    let m0 = Map::modify(mut groups, "k", \mut xs -> Array::push(mut xs, 1))
    Map::upsert_mut(mut groups, "k", \-> [], \mut xs -> Array::push(mut xs, 7))
    let m1 = Map::modify(mut groups, "k", \mut xs -> Array::push(mut xs, 9))
    let map_ok = !m0 && m1 && groups?["k"] == Some([7, 9])

    let mut dq = Deque::from_array([1, 2])
    Deque::push_back(mut dq, 3)
    let mut hp = Heap::from_array([3, 1, 2])
    Heap::push(mut hp, 0)
    let col_ok = Deque::len(ref dq) == 3 && Heap::len(ref hp) == 4

    let chan_ok = match Sync::Channel::create<int>(1) {
        Ok(tx, rx) -> {
            Sync::Channel::close_sender(tx)
            let r_closed = match Sync::Channel::try_receive(ref rx) {
                Err(Sync::Channel::ReceiveError::Closed) -> true
                _ -> false
            }
            Sync::Channel::close_receiver(rx)
            r_closed
        }
        Err(_) -> false
    }
    Io::println("{bytes_ok}|{map_ok}|{col_ok}|{chan_ok}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "phase5_py.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "true|true|true|true");
}

#[test]
fn py_e2e_per_loop_leave_onward_lifo_defer_linear_and_ctl() {
    let source = r#"
use std/io

linear type nom Tok(int)
eff Step { fn bonus(x: int) @ctl -> int }

mut fn release(mut log: []int, t: Tok) -> () {
    let Tok::(v) = t
    Array::push(mut log, v)
}

fn build_range(n: Nat) -> new [n]int {
    let mut out: []int = []
    per 0..n as i
    where Len<out> == i {
        Array::push(mut out, i)
    }
    out
}

fn double_same_len(xs: []int) -> new []int |> SameLen<xs> {
    let mut out: []int = []
    per xs as x {
        Array::push(mut out, x * 2)
    }
    out
}

fn main() @io -> () {
    with Io::output_host()
    let seq = build_range(4)
    let doubled = double_same_len(seq)
    let proof_ok = seq[3] == 3 && doubled[3] == 6

    let mut log: []int = []
    with @ctl Step::bonus = \x, k -> Ctl::resume(k, x * 10)
    let fold_sum = per 1..=5 as i, 0 as acc {
        let t1 = Tok::(i * 10 + 1)
        defer release(mut log, t1)
        let t2 = Tok::(i * 10 + 2)
        defer release(mut log, t2)
        let add = Step::bonus(i)
        match {
            i == 2 -> onward acc + add
            i == 4 -> leave acc + add
            _ -> acc + add + 1
        }
    }

    let hit = per 0..5 as i {
        if i == 3 && in(i, 1..5) {
            leave i * 10
        }
    } else {
        -1
    }
    let miss = per 0..3 as i {
        if i == 9 {
            leave i
        }
    } else {
        -7
    }
    let dual = loop 0..5 as lo..hi, 0 as s {
        if lo == 2 {
            leave s + hi
        }
        recur(lo: lo + 1, s: s + lo)
    } else {
        -99
    }

    let lifo_ok = log == [12, 11, 22, 21, 32, 31, 42, 41]
    Io::println("{proof_ok}|{fold_sum}|{hit}|{miss}|{dual}|{lifo_ok}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "track_b_py.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "true|102|30|-7|6|true");
}

#[test]
fn py_e2e_short_record_f64_fields_not_bitcast() {
    let source = r#"
use std/io

type nom Route(.{
    path: str,
    weight: f64,
})

fn main() @io -> () {
    with Io::output_host()
    let r = Route::(.{ path: "/api", weight: 1.5 })
    let s = "{r._.path}:{r._.weight}"
    let eq = r == Route::(.{ path: "/api", weight: 1.5 })
    Io::println("{s}|{eq}")
}
"#;
    let out = compile_ril_to_py(source, Unit::Bin, "short_rec_f64_py.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_py(&out.py, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "/api:1.5|true");
}

#[test]
fn task_exports_await_the_scheduler_and_leave_synchronous_siblings_alone() {
    let source = r#"
use std/parallel
use std/task
use std/time

fn simulate() -> (int, int) {
    Task::simulate(7, 0, \-> {
        let (a, b) = Task::join((\-> { Time::sleep_ms(30); 9 }, \-> { Time::sleep_ms(10); 4 }))
        (a + b, Time::now_ms())
    })
}
pub fn run() -> (int, int) { simulate() }
pub fn ordinary() -> int {
    let parked = [simulate]
    let (a, b) = Parallel::join((\-> 1, \-> 2))
    len(parked) + a + b
}

fn delayed() -> int { simulate().0 }
fn ready() -> int { 19 }
fn repeat(f: fn() -> int, n: int) -> int {
    if n <= 0 { f() } else { f() + repeat(f, n - 1) }
}
fn choose(n: int) -> fn() -> int {
    match { n == 0 -> delayed; n < 0 -> ready; _ -> choose(n - 1) }
}
pub fn scheduled(n: int) -> int { repeat(delayed, n) }
pub fn immediate(n: int) -> int {
    let idle = [delayed]
    repeat(ready, n) + len(idle)
}
pub fn returned(n: int) -> int { choose(n)() }
pub fn parked() -> int {
    let idle = [delayed]
    let active = [ready]
    let pair = .{ idle: delayed, active: ready }
    len(idle) + active[0]() + pair.active()
}
"#;
    let out = compile_ril_to_py(source, Unit::Lib, "tasks.ril")
        .unwrap_or_else(|diags| panic!("task exports failed: {diags:#?}"));
    let pyi = out.pyi.expect("task exports need declarations");
    assert!(pyi.contains("async def run() -> tuple[int, int]:"), "{pyi}");
    assert!(pyi.contains("\ndef ordinary() -> int:"), "{pyi}");
    assert!(pyi.contains("async def scheduled(n: int) -> int:"), "{pyi}");
    assert!(pyi.contains("async def returned(n: int) -> int:"), "{pyi}");
    assert!(pyi.contains("\ndef immediate(n: int) -> int:"), "{pyi}");
    assert!(pyi.contains("\ndef parked() -> int:"), "{pyi}");
    let harness = r#"
import asyncio
import tasks
total, elapsed = asyncio.run(tasks.run())
print(tasks.ordinary(), total, elapsed)
print(asyncio.run(tasks.scheduled(1)), tasks.immediate(1), asyncio.run(tasks.returned(2)), tasks.parked())
"#;
    let (code, stdout, stderr) = run_py(harness, &[("tasks.py", &out.py)]);
    assert_eq!(code, 0, "{stderr}");
    assert_eq!(stdout.trim(), "4 13 30\n26 39 13 39");
}
