#![allow(clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::path::{Path, PathBuf};
use std::process::Command;

use lang_cgen_js::{JsEmitOptions, JsOutput, emit};
use lang_driver::{CompileOptions, Compiler};
use lang_session::{Unit, VirtualPackage};
use lang_source::diag::Code;
use lang_source::target::CompileTarget;

fn find_node() -> Option<(String, bool)> {
    if Command::new("node")
        .arg("-v")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return Some(("node".to_owned(), false));
    }
    let wsl_node = "/mnt/c/nvm4w/nodejs/node.exe";
    if Path::new(wsl_node).exists() {
        return Some((wsl_node.to_owned(), true));
    }
    None
}

fn to_node_path(path: &Path, use_wslpath: bool) -> String {
    if !use_wslpath {
        return path.to_string_lossy().into_owned();
    }
    let out = Command::new("wslpath")
        .arg("-w")
        .arg(path)
        .output()
        .expect("wslpath should run in WSL");
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn compile_ril_to_js(
    source: &str,
    target: CompileTarget,
    unit: Unit,
    file_name: &str,
) -> Result<JsOutput, Vec<lang_source::diag::Diagnostic>> {
    let mut pkg = VirtualPackage::new(unit);
    pkg.entry = PathBuf::from(file_name);
    pkg.insert(PathBuf::from(file_name), source.as_bytes().to_vec());
    pkg.target = target;
    let compiler = Compiler::new(CompileOptions::default());
    let (typed, _analysis) = compiler.analyze_cached(&pkg)?;
    let mir = match unit {
        Unit::Lib | Unit::Cdylib => {
            lang_mir::lower_library_with_options(&typed, lang_mir::LowerOptions::default())
                .map_err(|d| vec![d])?
        }
        Unit::Bin | Unit::Snippet => lang_mir::lower(&typed).map_err(|d| vec![d])?,
    };
    emit(
        &mir,
        &JsEmitOptions {
            emit_source_map: true,
            emit_dts: unit == Unit::Lib,
            inline_runtime: true,
            is_executable: unit == Unit::Bin,
            output_file_name: "out.mjs".to_owned(),
            ffi_module_base: None,
            test_batch: false,
        },
    )
    .map_err(|d| vec![d])
}

fn run_js_in_node(js: &str, extra_files: &[(&str, &str)]) -> (i32, String, String) {
    let Some((node_bin, use_wslpath)) = find_node() else {
        panic!("Node.js not found (checked `node` and `/mnt/c/nvm4w/nodejs/node.exe`)");
    };
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("out.mjs");
    std::fs::write(&main_path, js).expect("write out.mjs");
    for (name, content) in extra_files {
        std::fs::write(dir.path().join(name), content).expect("write extra file");
    }
    let arg_path = to_node_path(&main_path, use_wslpath);
    let output = Command::new(node_bin)
        .arg(arg_path)
        .output()
        .expect("spawn node");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn js_e2e_core_semantics_arithmetic_strings_maps_derive_and_ctl() {
    let src = r#"
use std/io
use std/platform

type Leaf = .{ var x: int }

eff Yield {
    fn yield_val(x: int) @ctl -> int
}

eff Log {
    fn emit(msg: str) -> ()
}

fn main() @io -> () {
    with Io::host()
    -- 1. Arbitrary-precision BigInt, Unicode scalars, Platform::TARGET
    let big = 1000000000000000000000000000000 + 42
    Io::println("big={big}")
    let emoji = "😀a"
    Io::println("len={len(emoji)}")
    let target = Platform::TARGET
    Io::println("target={target}")

    -- 2. Structural Map keys
    let mut m: [(int, int): str] = [:]
    m[(1, 2)] = "pair"
    let hit = m?[(1, 2)]
    match hit {
        Some(v) -> Io::println("map={v}")
        None -> Io::println("map=missing")
    }

    -- 3. Edge-independent CoW `derive` on diamond-shared object
    let shared_leaf = Leaf.{ var x: 10 }
    let root = .{ a: shared_leaf, b: shared_leaf }
    let updated = derive(root, d) {
        d.a.x = 99
    }
    Io::println("derive={root.a.x},{root.b.x},{updated.a.x},{updated.b.x}")

    -- 4. `defer` LIFO + `Panic::recover`
    let mut log: []str = []
    {
        defer Array::push(mut log, "first")
        defer Array::push(mut log, "second")
    }
    let rec_res = Panic::recover(\ -> {
        panic("boom")
    })
    let defers_str = String::join(ref log, ",")
    match rec_res {
        Err((report)) -> Io::println("recovered={Panic::message(report)} defers={defers_str}")
        Ok(_) -> Io::println("unexpected ok")
    }

    -- 5. Dynamic `fn` effect handler
    with Log::emit = \s -> Io::println("log:{s}")
    Log::emit("hello_eff")

    -- 6. One-shot `ctl` effect + `Ctl::unwind`
    var sum = 0
    let _ = {
        with @ctl Yield::yield_val = \v, k -> {
            sum = sum + v
            if v < 3 {
                Ctl::resume(k, v * 10)
            } else {
                Ctl::unwind(k)
                sum
            }
        }
        defer Array::push(mut log, "coro_cleanup")
        let a = Yield::yield_val(1)
        let b = Yield::yield_val(2)
        let _ = Yield::yield_val(3)
        a + b
    }
    let all_logs = String::join(ref log, ",")
    Io::println("ctl={sum} logs={all_logs}")

    -- 7. Native String/Bytes/Numeric/Array edge parity on JS target
    let s_idx = String::index_of("😀a😀b", "b") ?? -1
    let s_lidx = String::last_index_of("😀a😀b", "😀") ?? -1
    let s_trim = String::trim("\u{0085} ok \u{3000}")
    let s_bom = len(String::trim("\u{FEFF}a"))
    let s_rep = String::replace("😀a", "", "-")
    let s_low = String::to_ascii_lower("AbC-İ")
    let b_hex = Bytes::to_hex(Bytes::concat_all([bytes"H", bytes"i"]))
    let b_slice = String::decode_utf8(bytes"hello-ril"[6..9]) ?? ""
    let n_big = Int::parse("deadbeef", 16) ?? 0
    let n_bad = Int::parse("1_000") == None
    let mut fs: []f64 = [2.0, 0.0 / 0.0, -1.0]
    Array::sort(mut fs)
    let nan_last = fs[0] == -1.0 && fs[1] == 2.0 && !(fs[2] == fs[2])
    Io::println("native={s_idx},{s_lidx},{s_trim},{s_bom},{s_rep},{s_low},{b_hex},{b_slice},{n_big},{n_bad},{nan_last}")
}
"#;

    let out = compile_ril_to_js(src, CompileTarget::JsNode, Unit::Bin, "main.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    assert!(
        out.source_map
            .as_ref()
            .is_some_and(|m| m.contains("x_google_ignoreList"))
    );

    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "big=1000000000000000000000000000042",
            "len=2",
            "target=js/node",
            "map=pair",
            "derive=10,10,99,10",
            "recovered=boom defers=second,first",
            "log:hello_eff",
            "ctl=6 logs=second,first,coro_cleanup",
            "native=3,2,ok,2,-😀-a-,abc-İ,4869,ril,3735928559,true,true",
        ]
    );
}

#[test]
fn js_browser_target_gating_rejects_os_host_and_allows_memory_and_output_host() {
    let bad_fs = r#"
use std/fs
fn main() @io -> () {
    with Fs::host()
    let _ = Fs::read_text("a.txt")
}
"#;
    let err = compile_ril_to_js(bad_fs, CompileTarget::JsBrowser, Unit::Bin, "app.ril")
        .expect_err("Fs::host must fail E0911 on js/browser");
    assert!(
        err.iter().any(|d| d.code == Some(Code::E0911)),
        "expected E0911, got: {err:#?}"
    );

    let bad_fd = r#"
use std/fd as Descriptor
fn main() @io -> () {
    let _ = Result::to_option(Descriptor::write_stdout(bytes"hello"))
}
"#;
    let err = compile_ril_to_js(bad_fd, CompileTarget::JsBrowser, Unit::Bin, "app.ril")
        .expect_err("descriptor operations need a native host");
    assert!(
        err.iter()
            .any(|d| d.code == Some(Code::E0911) && d.message.contains("Descriptor::write_stdout")),
        "the diagnostic should use the public path at the call: {err:#?}"
    );

    let nested = r#"
use std/fd
use std/platform
meta[Platform::NATIVE_SYS]
fn output() @io -> () { invoke()
where
    fn invoke() @io -> () { write()
    where
        fn write() @io -> () { let _ = Result::to_option(Fd::write_stdout(bytes"hi")) }
    }
}
fn main() -> () { () }
"#;
    assert!(compile_ril_to_js(nested, CompileTarget::JsBrowser, Unit::Bin, "gate.ril").is_ok());
    let active = nested.replace(
        "Platform::NATIVE_SYS",
        "Platform::Targets::([\"js/browser\"])",
    );
    let err = compile_ril_to_js(&active, CompileTarget::JsBrowser, Unit::Bin, "gate.ril")
        .expect_err("active helpers still require the descriptor capability");
    assert!(err.iter().any(|d| d.code == Some(Code::E0911)));

    let bad_decl = r#"
ffi(js/node) NodeHost {
    fn host_only() @io -> ()
}
fn main() @io -> () {
    NodeHost::host_only()
}
"#;
    let err2 = compile_ril_to_js(bad_decl, CompileTarget::JsBrowser, Unit::Bin, "app.ril")
        .expect_err("decl js/node must fail E0911 on js/browser");
    assert!(
        err2.iter().any(|d| d.code == Some(Code::E0911)),
        "expected E0911, got: {err2:#?}"
    );

    let good_browser = r#"
use std/fs
use std/io
use std/time
use std/platform

fn main() @io -> () {
    with Io::output_host()
    with Time::monotonic_clock_host()
    with Fs::memory() as ref _mem
    let res = match Fs::write_text("hello.txt", "from_browser_mem") {
        Ok() -> Fs::read_text("hello.txt")
        Err(e) -> Err(e)
    }
    match res {
        Ok(s) -> Io::println("{Platform::TARGET}:{s}")
        Err(_) -> Io::println("err")
    }
}
"#;
    let ok_out = compile_ril_to_js(good_browser, CompileTarget::JsBrowser, Unit::Bin, "app.ril")
        .unwrap_or_else(|diags| panic!("browser safe code should compile: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&ok_out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}");
    assert_eq!(stdout.trim(), "js/browser:from_browser_mem");
}

#[test]
fn js_e2e_ffi_proxy_soundness_mut_rollback_shared_validation_callbacks_and_async() {
    let ril_src = r#"
use std/ffi
use std/io

type Config = .{ var score: int |> 0..=100, name: str }
type Counter = .{ var n: int }

ffi(js/node) Host {
    fn try_mutate_let(cfg: Config) @io -> bool
    ref fn escape_ref(ref cfg: Config) @io -> ()
    fn probe_escaped_ref() @io -> bool
    mut fn mut_ok(mut cfg: Config) @io -> ()
    mut fn mut_throw(mut cfg: Config) @io -> !<(), Ffi::Error>
    ^mut fn register_shared(^mut cfg: Config) @io -> ()
    fn write_shared(val: int) @io -> bool
    fn bad_return() @io -> !<int, Ffi::Error>
    fn escape_cb(cb: fn() &up -> ()) @io -> ()
    fn call_escaped_cb() @io -> bool
    fn async_add(a: int |> 0..=1000, b: int |> 0..=1000) @io @Ffi::Async -> int
}

fn main() @io @Ffi::Async -> () {
    with Io::host()
    -- 1. `let` frozen immutable argument rejects host mutation
    let c1 = Config.{ var score: 50, name: "ro" }
    let let_blocked = Host::try_mutate_let(c1)
    Io::println("let_blocked={let_blocked} score={c1.score}")

    -- 2. `ref` is revoked immediately when host call returns
    let mut c2 = Config.{ var score: 10, name: "ref" }
    Host::escape_ref(ref c2)
    let ref_revoked = Host::probe_escaped_ref()
    Io::println("ref_revoked={ref_revoked}")

    -- 3. `mut` applies live update on success AND rolls back atomically on host throw
    Host::mut_ok(mut c2)
    Io::println("mut_ok={c2.score}")
    let throw_res = Host::mut_throw(mut c2)
    match throw_res {
        Err(Ffi::Error::HostThrow(e)) -> Io::println("mut_rollback={c2.score} err={e.name}:{e.message}")
        _ -> Io::println("unexpected mut_throw")
    }

    -- 4. `^mut` persistent live validating proxy enforces 0..=100 across calls!
    let mut c3 = Config.{ var score: 20, name: "shared" }
    Host::register_shared(^mut c3)
    let ok_write = Host::write_shared(77)
    let bad_write = Host::write_shared(999)
    Io::println("shared_ok={ok_write} shared_bad_rejected={bad_write} score={c3.score}")

    -- 5. Return type mismatch caught as `Ffi::Error::TypeMismatch`
    match Host::bad_return() {
        Err(Ffi::Error::TypeMismatch(m)) -> Io::println("mismatch={m._.path}:{m._.expected}")
        _ -> Io::println("unexpected bad_return")
    }

    -- 6. Escaped call-scoped callback rejected after call returns
    let mut counter = Counter.{ var n: 0 }
    Host::escape_cb(\ -> { counter.n = counter.n + 1 })
    let cb_escaped_blocked = Host::call_escaped_cb()
    Io::println("cb_escaped={cb_escaped_blocked} counter={counter.n}")

    -- 7. `@Ffi::Async` Promise suspension + return validation
    let async_sum = Host::async_add(12, 30)
    Io::println("async={async_sum}")
}
"#;

    let host_ffi_js = r#"
let leakedRef = null;
let retainedShared = null;
let leakedCb = null;

export function try_mutate_let(cfg) {
  try {
    cfg.score = 99;
    return false;
  } catch (e) {
    return e instanceof TypeError;
  }
}

export function escape_ref(cfg) {
  leakedRef = cfg;
}

export function probe_escaped_ref() {
  try {
    void leakedRef.score;
    return false;
  } catch (e) {
    return e instanceof TypeError;
  }
}

export function mut_ok(cfg) {
  cfg.score = 42;
}

export function mut_throw(cfg) {
  cfg.score = 88;
  throw new RangeError("abort_after_write");
}

export function register_shared(cfg) {
  retainedShared = cfg;
}

export function write_shared(val) {
  try {
    retainedShared.score = Number(val);
    return true;
  } catch (e) {
    return false;
  }
}

export function bad_return() {
  return "not_an_int";
}

export function escape_cb(cb) {
  cb();
  leakedCb = cb;
}

export function call_escaped_cb() {
  try {
    leakedCb();
    return false;
  } catch (e) {
    return String(e.message).includes("escaped");
  }
}

export function run_cb_and_swallow(cb) {
  try {
    cb(1n);
  } catch (_ignored) {
    // Host tries to swallow Ril panic!
  }
}

export async function async_add(a, b) {
  await new Promise((r) => setTimeout(r, 5));
  return a + b;
}
"#;

    let out = compile_ril_to_js(ril_src, CompileTarget::JsNode, Unit::Bin, "ffi_test.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));

    // Also verify companion `*.decl.d.ts` was generated
    assert_eq!(out.ffi_contracts.len(), 1);
    let (contract_name, contract_ts) = &out.ffi_contracts[0];
    assert_eq!(contract_name, "ffi_test.decl.d.ts");
    assert!(
        contract_ts.contains("export interface HostContract {")
            && contract_ts.contains("async_add(a: number, b: number): Promise<bigint>;"),
        "contract_ts:\n{contract_ts}"
    );

    let (code, stdout, stderr) = run_js_in_node(&out.js, &[("ffi_test.ffi.js", host_ffi_js)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "let_blocked=true score=50",
            "ref_revoked=true",
            "mut_ok=42",
            "mut_rollback=42 err=RangeError:abort_after_write",
            "shared_ok=true shared_bad_rejected=false score=77",
            "mismatch=$:int",
            "cb_escaped=true counter=1",
            "async=42",
        ]
    );
}

#[test]
fn js_e2e_ffi_callback_pending_unwind_cannot_be_swallowed() {
    let ril_src = r#"
use std/io

ffi(js/node) Host {
    fn run_cb_and_swallow(cb: fn(int) -> int) @io -> ()
}

fn main() @io -> () {
    with Io::host()
    defer Io::println("defer_ran_on_pending_unwind")
    Host::run_cb_and_swallow(\x -> {
        if x > 0 { panic("cb_boom") }
        0
    })
    Io::println("SHOULD_NOT_REACH")
}
"#;
    let host_js = r#"
export function run_cb_and_swallow(cb) {
  try {
    cb(1n);
  } catch (_ignored) {
    // Host attempts to swallow Ril panic!
  }
}
"#;
    let out = compile_ril_to_js(ril_src, CompileTarget::JsNode, Unit::Bin, "swallow.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[("swallow.ffi.js", host_js)]);
    assert_eq!(
        code, 1,
        "expected exit code 1, stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert_eq!(stdout.trim(), "defer_ran_on_pending_unwind");
    assert!(stderr.contains("[RT_PANIC] cb_boom"), "stderr:\n{stderr}");
}

#[test]
fn js_e2e_library_exports_dts_and_inbound_boundary_guard() {
    let lib_src = r#"
pub fn add_bounded(a: int |> 0..=100, b: int |> 0..=100) -> int {
    a + b
}
"#;
    let out = compile_ril_to_js(lib_src, CompileTarget::JsNode, Unit::Lib, "math_lib.ril")
        .unwrap_or_else(|diags| panic!("lib compile failed: {diags:#?}"));
    let dts = out.dts.expect("library should emit .d.ts");
    assert!(
        dts.contains("export declare function add_bounded(a: number, b: number): bigint;"),
        "dts:\n{dts}"
    );

    let harness = r#"
import { add_bounded } from "./math_lib.mjs";
const ok = add_bounded(15, 27);
let blocked = false;
try {
  add_bounded(999, 1);
} catch (e) {
  blocked = e.name === "RilBoundaryError";
}
console.log(`ok=${ok} blocked=${blocked}`);
"#;
    let (code, stdout, stderr) = run_js_in_node(harness, &[("math_lib.mjs", &out.js)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "ok=42 blocked=true");
}

#[test]
fn multi_target_meta_if_prunes_inactive_decls_and_os_host_on_js_browser() {
    let source = r#"
use std/fs
use std/io
use std/platform

ffi(c) NativeMod {
    fn c_magic(x |> I32) @no(io) -> I32
}

ffi(js/browser) WebMod {
    fn web_magic(x |> I32) @io -> I32
    fn web_fallback() @io -> str
}

fn read_or_fallback() @io -> str {
    meta if Platform::HAS_OS_HOST {
        with Fs::host()
        match Fs::read_text("unused.txt") {
            Ok(s) -> s
            Err(_) -> "err"
        }
    } else {
        WebMod::web_fallback()
    }
}

fn compute(x |> I32) @io -> I32 {
    meta if Platform::IS_C_FAMILY {
        NativeMod::c_magic(x)
    } else {
        WebMod::web_magic(x)
    }
}

fn main() @io -> () {
    with Io::output_host()
    let v = compute(19)
    let msg = read_or_fallback()
    Io::println("{v}:{msg}:{Platform::IS_JS}:{Platform::HAS_ASYNC_HOST}")
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsBrowser, Unit::Bin, "shared.ril")
        .unwrap_or_else(|diags| panic!("multi-target js/browser compile failed: {diags:#?}"));
    // Only WebMod should appear in emitted contracts (NativeMod was pruned).
    assert_eq!(out.ffi_contracts.len(), 1);
    assert!(out.ffi_contracts[0].1.contains("WebModContract"));
    assert!(!out.ffi_contracts[0].1.contains("NativeMod"));
    assert!(!out.js.contains("c_magic"));

    let host_js = r#"
export function web_magic(x) {
  return x + 23;
}
export function web_fallback() {
  return "no_os_host";
}
"#;
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[("shared.ffi.js", host_js)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "42:no_os_host:true:true");
}

#[test]
fn js_large_integer_right_shift_preserves_significant_bits() {
    let source = r#"
use std/io

fn round_trip(value: int) -> int {
    let shifted = per 0..16, value as previous { macro(bits { int: {previous} shift_left 65536 }) }
    macro(bits { int: {shifted} shift_right 1048576 })
}

fn main() @io -> () {
    with Io::output_host()
    Io::println("{round_trip(2)}:{round_trip(-2)}")
}
"#;
    let output = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "large_shift.ril")
        .unwrap_or_else(|diagnostics| panic!("large shift compile failed: {diagnostics:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&output.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "2:-2");
}

#[test]
fn js_target_u64_i64_bitops_and_endian_parity() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "u64_js.ril")
        .unwrap_or_else(|diags| panic!("u64 js compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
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
fn js_target_f32_rounding_bitcast_and_math_parity() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "f32_js.ril")
        .unwrap_or_else(|diags| panic!("f32 js compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(
        stdout.trim(),
        format!("true:{}:{}", 4.5f32.to_bits(), 4.5f64.to_bits())
    );
}

#[test]
fn js_target_arena_fixed_oom_scoped_in_region_with_capacity_and_symbol_export() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "arena_js.ril")
        .unwrap_or_else(|diags| panic!("arena js compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "true:true");

    let lib_src = r#"
use std/ffi

meta[Ffi::Symbol::("jsCustomAdd")]
pub fn add_pair(a |> U32, b |> U32) -> int {
    a + b
}
"#;
    let lib_out = compile_ril_to_js(lib_src, CompileTarget::JsNode, Unit::Lib, "sym_js.ril")
        .unwrap_or_else(|diags| panic!("sym js lib compile failed: {diags:#?}"));
    let dts = lib_out.dts.expect("dts expected");
    assert!(
        dts.contains("export declare function jsCustomAdd("),
        "dts:\n{dts}"
    );
    let harness = r#"
import { jsCustomAdd } from "./sym_js.mjs";
console.log(String(jsCustomAdd(19, 23)));
"#;
    let (lcode, lout, lerr) = run_js_in_node(harness, &[("sym_js.mjs", &lib_out.js)]);
    assert_eq!(lcode, 0, "stderr:\n{lerr}\nstdout:\n{lout}");
    assert_eq!(lout.trim(), "42");
}

#[test]
fn js_target_par_join_split_mut_atomic_mutex_and_channel() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "par_js.ril")
        .unwrap_or_else(|diags| panic!("par js compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "42:7:22:1:88:99:1");
}

#[test]
fn js_e2e_seq_and_split_mut_on_sys_buffer() {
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
    let resized = Sys::Buffer::resize(mut buf, 10, 5)
    let s2 = sum_seq(ref buf)

    let Ok(mut pts) = Sys::Buffer::alloc<Point>(4, Point.{ x: 1, y: 2 }) else { return () }
    defer Sys::Buffer::free(pts)
    Sys::Buffer::split_mut(mut pts, 2, \mut l, mut r -> {
        l[0] = Point.{ x: 10, y: 20 }
        r[1] = Point.{ x: 30, y: 40 }
    })
    let p_sum = pts[0].x + pts[0].y + pts[1].x + pts[3].x + pts[3].y
    Io::println("{s1}:{resized}:{s2}:{p_sum}")
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "split_buf_js.ril")
        .unwrap_or_else(|diags| panic!("split_buf_js compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    // s1 = 2*(1..=8) = 72; s2 = 72 + 2*5 = 82; p_sum = 10 + 20 + 1 + 30 + 40 = 101
    assert_eq!(stdout.trim(), "72:true:82:101");
}

#[test]
fn js_e2e_std_net_sim_and_async_node_host_loopback() {
    let source = r#"
use std/io
use std/net
use std/time

fn main() @io -> () {
    let sim_out = {
        with Time::simulate(200)
        let cfg = Net::SimulationConfig::(.{ dns: ["node.local": ["10.0.0.9"]], latency_ms: 20 })
        Net::simulate(cfg, \ -> {
            let ips = match Net::resolve("node.local") {
                Ok(xs) -> xs
                Err(e) -> panic(Net::message(e))
            }
            let ip = if len(ips) == 1 { ips[0] } else { "bad" }
            let t = Time::now_ms()
            "{ip}:{t}"
        })
    }
    let timeout_out = {
        with Time::simulate(200)
        let cfg = Net::SimulationConfig::(.{ dns: ["node.local": ["10.0.0.9"]], latency_ms: 20 })
        let mut cleaned: []int = []
        let timed = Time::sleep_budget(10, \ -> {
            Net::simulate(cfg, \ -> {
                defer Array::push(mut cleaned, 1)
                match Net::resolve("node.local") {
                    Ok(_) -> ()
                    Err(_) -> ()
                }
                "no"
            })
        })
        match timed {
            Time::Timeout::TimedOut -> if len(ref cleaned) == 1 && Time::now_ms() == 210 { "to_ok" } else { "to_bad" }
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
        let _ = match Net::Tcp::write(ref client, String::encode_utf8("js_tcp")) {
            Ok(n) -> n
            Err(e) -> panic(Net::message(e))
        }
        let got = match Net::Tcp::read(ref server, 32) {
            Ok(b) -> b
            Err(e) -> panic(Net::message(e))
        }
        let tcp_s = String::decode_utf8(got) ?? "bad"

        let u1 = match Net::Udp::bind(Net::SocketAddress::(.{ host: "127.0.0.1", port: 0 })) {
            Ok(s) -> s
            Err(e) -> panic(Net::message(e))
        }
        defer Net::Udp::close_socket(u1)
        let u2 = match Net::Udp::bind(Net::SocketAddress::(.{ host: "127.0.0.1", port: 0 })) {
            Ok(s) -> s
            Err(e) -> panic(Net::message(e))
        }
        defer Net::Udp::close_socket(u2)
        let u2_addr = match Net::Udp::local_address(ref u2) {
            Ok(a) -> a
            Err(e) -> panic(Net::message(e))
        }
        let _ = match Net::Udp::send_to(ref u1, String::encode_utf8("js_udp"), u2_addr) {
            Ok(n) -> n
            Err(e) -> panic(Net::message(e))
        }
        let pkt = match Net::Udp::receive_from(ref u2, 64) {
            Ok(p) -> p
            Err(e) -> panic(Net::message(e))
        }
        let udp_s = String::decode_utf8(pkt._.data) ?? "bad"
        "{tcp_s}:{udp_s}"
    }

    with Time::host()
    with Io::host()
    Time::sleep_ms(5)
    Io::println("{sim_out}:{timeout_out}|{host_out}")
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "net_js.ril")
        .unwrap_or_else(|diags| panic!("js net compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "10.0.0.9:220:to_ok|js_tcp:js_udp");
}

#[test]
fn js_e2e_conc_sim_host_race_scope_and_shared_cell() {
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
                if snap.count >= 0 { panic("js_rcu_abort") }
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

    -- 3. `Task::host` + `Task::scope` + `spawn`/`join`/`race`/`blocking`.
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "conc_js.ril")
        .unwrap_or_else(|diags| panic!("js conc compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert!(
        stdout
            .trim()
            .starts_with("15:1|77:100:2,1|42:fast|1:50:4:999:")
            && stdout.trim().ends_with(":3"),
        "unexpected js conc output: {}",
        stdout.trim()
    );
}

#[test]
fn js_runtime_tree_shaking_node_check_matrix() {
    let Some((node_bin, use_wslpath)) = find_node() else {
        panic!("Node.js not found (checked `node` and `/mnt/c/nvm4w/nodejs/node.exe`)");
    };
    let dir = tempfile::tempdir().expect("tempdir");

    let mut cases: Vec<(&str, lang_mir::RuntimeFeatures)> = vec![
        ("CORE", lang_mir::RuntimeFeatures::CORE),
        ("ALL", lang_mir::RuntimeFeatures::ALL),
    ];
    for &(name, feat) in lang_mir::RuntimeFeatures::ALL_NAMED {
        cases.push((name, feat));
    }

    for target in [CompileTarget::JsNode, CompileTarget::JsBrowser] {
        let tname = if target == CompileTarget::JsBrowser {
            "browser"
        } else {
            "node"
        };
        for &(name, feat) in &cases {
            let js = lang_cgen_js::slice_inlined_runtime(target, feat);
            let probe = format!(
                "{js}\nconst $probeRt = createRuntime({{ tagNames: [], recordShapes: [], host: $createHost() }});\nif ($probeRt.tagNames.length !== 0) throw new Error('bad probe');\n"
            );
            let file_path = dir.path().join(format!("matrix_{tname}_{name}.mjs"));
            std::fs::write(&file_path, &probe).expect("write matrix js");
            let arg_path = to_node_path(&file_path, use_wslpath);
            let out = Command::new(&node_bin)
                .arg("--check")
                .arg(&arg_path)
                .output()
                .expect("spawn node --check");
            assert!(
                out.status.success(),
                "node --check failed for target={tname} feature={name}:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            // Also execute runtime initialization on Node target to catch any ReferenceError at load time.
            if target == CompileTarget::JsNode {
                let run = Command::new(&node_bin)
                    .arg(&arg_path)
                    .output()
                    .expect("spawn node");
                assert!(
                    run.status.success(),
                    "node runtime init failed for feature={name}:\n{}",
                    String::from_utf8_lossy(&run.stderr)
                );
            }
        }
    }
}

#[test]
fn js_minimal_arithmetic_tree_shakes_runtime() {
    let source = r#"
fn add(a: int, b: int) -> int {
    a + b
}

fn main() -> () {
    let x = add(20, 22)
    let _ = x
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "min_arith.ril")
        .unwrap_or_else(|diags| panic!("js min_arith compile failed: {diags:#?}"));
    let full_len =
        lang_cgen_js::slice_inlined_runtime(CompileTarget::JsNode, lang_mir::RuntimeFeatures::ALL)
            .len();
    let emitted_len = out.js.len();
    assert!(
        emitted_len * 100 < full_len * 40,
        "expected minimal arithmetic JS bundle ({emitted_len} bytes) to be <40% of full runtime ({full_len} bytes)"
    );
    for forbidden in [
        "import dgram from \"node:dgram\"",
        "import net from \"node:net\"",
        "import fs from \"node:fs\"",
        "import os from \"node:os\"",
        "import { spawnSync, spawn }",
        "installDevtoolsFormatter",
        "function $ffiCall",
        "concSimEnter(",
        "sysArenaNew(",
        "netTcpConnect(",
        "atomicInitStack(",
        "mutexNew(",
    ] {
        assert!(
            !out.js.contains(forbidden),
            "minimal arithmetic JS bundle should not contain `{forbidden}`"
        );
    }
    let (code, _stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "min_arith.mjs failed:\n{stderr}");
}

#[test]
fn js_e2e_conc_channel_watch_race_any_timeout_and_signal_sim() {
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

        let rlog = Sync::SharedCell::create(Log.{ var trace: [] })
        let tasks: []Task::TaskFn<int, @Time::Sleep @Sync> = [
            \-> { defer push_ev(rlog, 1); Time::sleep_ms(100); 100 },
            \-> { Time::sleep_ms(20); 7 },
            \-> { defer push_ev(rlog, 3); Time::sleep_ms(150); 300 },
        ]
        let (widx, wval) = Task::race_any(tasks)
        let rtr = Sync::SharedCell::load(rlog).trace

        let sig_ok = Process::signal_simulate([(25, Process::SignalKind::Term)], \-> {
            match Task::timeout(100, \-> {
                Process::Signal::wait(Process::SignalKind::Term)
                1
            }) {
                Time::Timeout::Completed(x) -> x
                Time::Timeout::TimedOut -> 0
            }
        })

        "{chan_sum}|{watch_val}|{widx}:{wval}:{rtr?[0] ?? 0},{rtr?[1] ?? 0}|{sig_ok}"
    })
    with Io::host()
    Io::println(res)
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "conc_b1.ril")
        .unwrap_or_else(|diags| panic!("js conc_b1 compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "35|99|1:7:3,1|1");
}

#[test]
fn js_e2e_fs_atomic_ota_unix_sockets_and_csprng() {
    let source = r#"
use std/task
use std/random
use std/fs
use std/io
use std/net
use std/path
use std/sys

fn main() @io -> () {
    let td = match Fs::TempDir::create("ril_js_b2_") {
        Ok(d) -> d
        Err(e) -> panic(Fs::message(e))
    }
    defer Fs::TempDir::cleanup(td)
    let root = Fs::TempDir::path(ref td)

    let mem_ok = {
        with Fs::memory() as ref _mem
        let check: fn() @Fs::FileSystem -> !<bool, Fs::Error> = \-> {
            ^Fs::write_atomic("/ota/v1", bytes"M1")
            ^Fs::symlink("/ota/v1", "/ota/cur")
            let t = ^Fs::read_link("/ota/cur")
            let b = ^Fs::read_bytes("/ota/cur")
            Ok(t == "/ota/v1" && b == bytes"M1")
        }
        match check() { Ok(true) -> 1; _ -> 0 }
    }

    let fs_ok = {
        with Fs::host()
        let p1 = Path::join(root, "a.bin")
        let lnk = Path::join(root, "cur")
        match Fs::write_atomic(p1, bytes"JS_OTA") { Ok() -> (); Err(e) -> panic(Fs::message(e)) }
        match Fs::set_mode(p1, 0o755) { Ok() -> (); Err(e) -> panic(Fs::message(e)) }
        match Fs::sync(p1) { Ok() -> (); Err(e) -> panic(Fs::message(e)) }
        let direct = match Fs::read_bytes(p1) { Ok(d) -> d; Err(e) -> panic(Fs::message(e)) }
        if direct != bytes"JS_OTA" {
            0
        } else {
            match Fs::symlink(p1, lnk) {
                Ok() -> {
                    let tgt = match Fs::read_link(lnk) { Ok(t) -> t; Err(e) -> panic(Fs::message(e)) }
                    let data = match Fs::read_bytes(lnk) { Ok(d) -> d; Err(e) -> panic(Fs::message(e)) }
                    if tgt == p1 && data == bytes"JS_OTA" { 1 } else { 0 }
                }
                Err(Fs::Error::PermissionDenied) -> 1
                Err(e) -> panic(Fs::message(e))
            }
        }
    }

    let unix_msg = Task::host(\-> {
        with Net::host()
        let sp = if String::contains(root, ":") {
            "\\\\.\\pipe\\ril_js_b2_unix_sock"
        } else {
            Path::join(root, "node.sock")
        }
        let ul = match Net::Unix::listen(sp) { Ok(l) -> l; Err(e) -> panic(Net::message(e)) }
        defer Net::Unix::close_listener(ul)
        with Task::scope() as mut s
        let cli = Task::spawn(mut s, \-> {
            let uc = match Net::Unix::connect(sp) { Ok(c) -> c; Err(e) -> panic(Net::message(e)) }
            defer Net::Unix::close_stream(uc)
            match Net::Unix::write(ref uc, bytes"hi_unix") { Ok(_) -> (); Err(e) -> panic(Net::message(e)) }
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
    Io::println("{mem_ok}|{fs_ok}|{unix_msg}|{seeded_ok}|{host_ok}")
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "b2_js.ril")
        .unwrap_or_else(|diags| panic!("js b2 compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "1|1|hi_unix|true|true");
}

#[test]
fn js_e2e_width_specialized_atomics() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "b3_atomics.ril")
        .unwrap_or_else(|diags| panic!("js b3 atomics compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "3|2|-2|true|15");
}

#[test]
fn js_e2e_sys_buffer_zerocopy_typedarray_ffi() {
    let source = r#"
use std/ffi
use std/io
use std/random
use std/sys

type Vec2 = .{ x |> I32, y |> I32 }

ffi(js) AudioJs {
    mut fn scale_pcm(mut pcm: Sys::Buffer<f32>, factor: f64) @io -> bool
    ref fn inspect_frame(ref frame: Sys::Buffer<U8>) @io -> int
    mut fn throw_after_write(mut pcm: Sys::Buffer<f32>) @io -> !<(), Ffi::Error>
    fn check_detached_aliases() @io -> bool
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
    let sync_ok = AudioJs::scale_pcm(mut pcm, 2.0)
    let threw_ok = match AudioJs::throw_after_write(mut pcm) {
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
    let frame_sum = AudioJs::inspect_frame(ref frame)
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
    let i64_ok = AudioJs::touch_i64(mut i64s) && len(ref i64s) >= 2 && i64s[0] == -50 && i64s[1] == 9007199254740995

    let mut recs = match Sys::Buffer::alloc<Vec2>(2, Vec2.{ x: 3, y: 4 }) {
        Ok(b) -> b
        Err(_) -> panic("alloc recs failed")
    }
    defer Sys::Buffer::free(recs)
    if len(ref recs) < 2 { panic("bad recs len") }
    recs[1] = Vec2.{ x: 7, y: 8 }
    let rec_opaque_ok = AudioJs::touch_recs(ref recs) && recs[0].x == 3 && recs[1].y == 8

    let detached_ok = AudioJs::check_detached_aliases()
    if len(ref pcm) < 2 { panic("bad pcm len after") }
    let p0 = pcm[0]
    let p1 = pcm[1]
    Io::println("{sync_ok}|{threw_ok}|{p0}|{p1}|{frame_sum}|{frame_untouched}|{copied}|{eq_ok}|{resize_ok}|{rand_ok}|{i64_ok}|{rec_opaque_ok}|{detached_ok}")
}
"#;
    let host_js = r#"
let stashedMut = null;
let stashedRef = null;
let stashedThrow = null;

export function scale_pcm(pcm, factor) {
    if (!(pcm instanceof Float32Array) || !ArrayBuffer.isView(pcm) || pcm.length !== 4) {
        return false;
    }
    stashedMut = pcm;
    for (let i = 0; i < pcm.length; i++) {
        pcm[i] = pcm[i] * factor;
    }
    return true;
}

export function inspect_frame(frame) {
    if (!(frame instanceof Uint8Array) || frame.length !== 4) return -1;
    stashedRef = frame;
    const sum = frame[0] + frame[1] + frame[2] + frame[3];
    // Mutating the ref snapshot must NOT affect Ril's buffer.
    frame[0] = 99;
    return sum;
}

export function throw_after_write(pcm) {
    stashedThrow = pcm;
    pcm[0] = pcm[0] + 1.0;
    pcm[1] = pcm[1] + 2.0;
    throw new Error("expected_host_error");
}

export function check_detached_aliases() {
    const mutDetached = stashedMut !== null && stashedMut.byteLength === 0;
    const refDetached = stashedRef !== null && stashedRef.byteLength === 0;
    const throwDetached = stashedThrow !== null && stashedThrow.byteLength === 0;
    return mutDetached && refDetached && throwDetached;
}

export function touch_i64(xs) {
    if (!(xs instanceof BigInt64Array) || xs.length !== 2) return false;
    xs[0] = xs[0] + 50n;
    xs[1] = 9007199254740995n;
    return true;
}

export function touch_recs(recs) {
    return recs !== null && typeof recs === "object" && recs.__rilOpaque === "Sys::Buffer";
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "audio_buf.ril")
        .unwrap_or_else(|diags| panic!("js sys_buffer compile failed: {diags:#?}"));
    // Verify generated TypeScript contract maps scalar buffers to exact TypedArrays and flat-record buffers to RilOpaque.
    let contract = out
        .ffi_contracts
        .iter()
        .find(|(name, _)| name == "audio_buf.decl.d.ts")
        .map(|(_, text)| text.as_str())
        .expect("expected audio_buf.decl.d.ts");
    assert!(
        contract.contains("pcm: /* mut */ Float32Array")
            && contract.contains("frame: /* ref */ Uint8Array")
            && contract.contains("xs: /* mut */ BigInt64Array")
            && contract.contains("recs: /* ref */ RilOpaque<\"Sys::Buffer\">"),
        "unexpected audio_buf.decl.d.ts:\n{contract}"
    );
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[("audio_buf.ffi.js", host_js)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(
        stdout.trim(),
        "true|true|4.0|7.0|72|true|true|true|true|true|true|true|true"
    );

    // Also test inbound JS -> Ril exported library functions with zero-copy TypedArray!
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
    let lib_out = compile_ril_to_js(lib_src, CompileTarget::JsNode, Unit::Lib, "dsp_lib.ril")
        .unwrap_or_else(|diags| panic!("js dsp_lib compile failed: {diags:#?}"));
    let dts = lib_out.dts.as_deref().expect("expected .d.ts");
    assert!(
        dts.contains("buf: Uint8Array") && dts.contains("buf: Float32Array"),
        "expected TypedArray types in .d.ts:\n{dts}"
    );
    let runner_js = r#"
import { sum_u8, double_f32 } from "./lib.mjs";
const bytes = new Uint8Array([1, 2, 3, 4]);
const sum = sum_u8(bytes);
const samples = new Float32Array([1.5, -2.0, 3.5]);
double_f32(samples);
console.log(`${sum}|${samples[0]}|${samples[1]}|${samples[2]}`);
"#;
    let (lcode, lout, lerr) = run_js_in_node(runner_js, &[("lib.mjs", &lib_out.js)]);
    assert_eq!(lcode, 0, "stderr:\n{lerr}\nstdout:\n{lout}");
    assert_eq!(lout.trim(), "10|3|-4|7");
}

#[test]
fn js_e2e_foreign_use_inline_module_specifier() {
    let source = r#"
use std/io

ffi(js: "./custom_host.mjs") CustomHost {
    fn triple(x |> I32) @no(io) -> I32
}

fn main() @io -> () {
    with Io::host()
    Io::println("{CustomHost::triple(14)}")
}
"#;
    let custom_host = "export function triple(x) { return x * 3; }\n";
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "mod_spec.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[("custom_host.mjs", custom_host)]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "42");
}

#[test]
fn js_e2e_math_system_clock_env_sys_format_and_structured_errors() {
    let source = r#"
use std/env
use std/fs
use std/io
use std/os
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
        Math::fma<f32>(2.0, 3.0, 4.0) == 10.0

    let clk_ok = Time::unix_ms() > 1700000000000 && Time::unix_ns() > 1700000000000000000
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

    let fs_err_ok = match Fs::read_bytes("/nonexistent_ril_js_path_987654321") {
        Err(Fs::Error::NotFound) -> true
        _ -> false
    }
    let proc_err_ok = match Process::run(Process::Command::(.{ program: "__nonexistent_ril_js_bin__" })) {
        Err(Process::Error::NotFound) -> true
        _ -> false
    }
    Io::println("{m_ok}|{clk_ok}|{col_ok}|{env_ok}|{fmt_ok}|{fs_err_ok}|{proc_err_ok}")
}
"#;
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "commit5_js.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "true|true|true|true|true|true|true");
}

#[test]
fn js_phase5_bytes_from_u8_slice_view_map_mut_and_channel_spread() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "phase5_js.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    assert_eq!(stdout.trim(), "true|true|true|true");
}

#[test]
fn js_e2e_per_loop_leave_onward_lifo_defer_linear_and_ctl() {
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
    let out = compile_ril_to_js(source, CompileTarget::JsNode, Unit::Bin, "track_b_js.ril")
        .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
    assert_eq!(code, 0, "stderr:\n{stderr}\nstdout:\n{stdout}");
    // fold_sum = (10+1) + 20 + (30+1) + 40 = 102
    assert_eq!(stdout.trim(), "true|102|30|-7|6|true");
}

#[test]
fn js_e2e_short_record_f64_fields_not_bitcast() {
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
    let out = compile_ril_to_js(
        source,
        CompileTarget::JsNode,
        Unit::Bin,
        "short_rec_f64.ril",
    )
    .unwrap_or_else(|diags| panic!("compile failed: {diags:#?}"));
    let (code, stdout, stderr) = run_js_in_node(&out.js, &[]);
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
    for target in [CompileTarget::JsNode, CompileTarget::JsBrowser] {
        let out = compile_ril_to_js(source, target, Unit::Lib, "tasks.ril")
            .unwrap_or_else(|diags| panic!("task exports failed: {diags:#?}"));
        let dts = out.dts.expect("task exports need declarations");
        assert!(
            dts.contains("function run(): Promise<readonly [bigint, bigint]>;"),
            "{dts}"
        );
        assert!(dts.contains("function ordinary(): bigint;"), "{dts}");
        assert!(
            dts.contains("function scheduled(n: bigint): Promise<bigint>;"),
            "{dts}"
        );
        assert!(
            dts.contains("function returned(n: bigint): Promise<bigint>;"),
            "{dts}"
        );
        assert!(
            dts.contains("function immediate(n: bigint): bigint;"),
            "{dts}"
        );
        assert!(dts.contains("function parked(): bigint;"), "{dts}");
        let harness = r#"
import { run, ordinary, scheduled, immediate, returned, parked } from "./tasks.mjs";
const [total, elapsed] = await run();
console.log(`${ordinary()} ${total} ${elapsed}`);
console.log(String(await scheduled(1n)), String(immediate(1n)), String(await returned(2n)), String(parked()));
"#;
        let (code, stdout, stderr) = run_js_in_node(harness, &[("tasks.mjs", &out.js)]);
        assert_eq!(code, 0, "{stderr}");
        assert_eq!(stdout.trim(), "4 13 30\n26 39 13 39");
    }
}
