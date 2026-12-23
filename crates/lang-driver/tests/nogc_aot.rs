#![forbid(unsafe_code)]

use std::process::Command;

use lang_driver::Driver;
use lang_source::diag::Code;
use lang_source::target::{CompileTarget, RuntimeProfile};
use lang_test::{Stage, Unit, VirtualPackage, run_worker};

#[test]
fn nogc_aot_binary_runs_and_strips_gc_runtime_symbols() -> Result<(), String> {
    let source = r#"
use std/sys

fn compute(a |> U32, b |> U32) @no(gc, panic, abort, diverge) -> int |> U32 {
    let sum = Sys::Bits::wrapping_add_u32(a, b)
    let mul = Sys::Bits::wrapping_mul_u32(sum, 7)
    Sys::Bits::rotl_u32(mul, 3)
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let mut buf = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(buf)

    let val = compute(10, 5)
    let n = Sys::Fmt::u32_into_buf(mut buf, val)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref buf, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.runtime = RuntimeProfile::NoGc;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("nogc_demo{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("nogc AOT compile failed: {diags:?}"))?;

    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "nogc binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    // (10 + 5) * 7 = 105; rotl_u32(105, 3) = 840
    assert_eq!(output.stdout, b"840\n");

    // Verify the linked executable contains ZERO GC/Immix/BigInt/corosensei symbols.
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            let clif = Driver.clif(&pkg).unwrap_or_default();
            for forbidden in [
                "lrt_create",
                "lrt_finish",
                "immix",
                "num_bigint",
                "corosensei",
            ] {
                assert!(
                    !syms.contains(forbidden),
                    "nogc binary must not link GC runtime symbol `{forbidden}`\nCLIF:\n{clif}"
                );
            }
            assert!(
                syms.contains("lrt_nogc_finish"),
                "nogc binary should link `liblrt_nogc.a` (`lrt_nogc_finish`)"
            );
        }
    }
    Ok(())
}

#[test]
fn nogc_package_rejects_gc_allocating_main_with_e0628() {
    let source = r#"
use std/io

fn main() @io -> () {
    with Io::with_host
    let xs = [1, 2, 3]
    Io::println("${len(xs)}")
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.runtime = RuntimeProfile::NoGc;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let checked = Driver.check(&pkg, Stage::Access);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0628)),
        "expected E0628 for GC-allocating main in nogc package, got: {:?}",
        checked.result.diagnostics
    );
}

#[test]
fn nogc_forbids_js_target() {
    let err = CompileTarget::JsNode
        .validate_runtime(RuntimeProfile::NoGc)
        .expect_err("js/node must reject runtime = nogc");
    assert!(err.contains("nogc"));
}

#[test]
fn zero_coloring_hof_and_effect_work_under_no_gc() -> Result<(), String> {
    let source = r#"
use std/sys
use std/testing::assert

eff Gain {
    fn scale(x |> U32) -> int |> U32
}

fn process_signal(x |> U32) @Gain @no(gc, panic, abort, diverge) -> int |> U32 {
    let y = Gain::scale(x)
    Sys::Bits::wrapping_add_u32(y, 1)
}

fn fold_small(n |> 0..=100) @no(gc, panic, abort, diverge) -> int |> 0..=10000 {
    recur 0..n as i, 0 as acc
    where
        0 <= acc && acc <= 10000
    {
        let next = acc + i
        if next <= 10000 {
            recur(i + 1, next)
        } else {
            acc
        }
    } else {
        acc
    }
}

fn check_flat_meta() @no(gc, panic, abort, diverge) -> bool {
    let ok_u32 = meta Meta::is_flat(<U32>)
    let ok_arr = meta Meta::is_flat(<[4]U8>)
    let not_str = meta !Meta::is_flat(<str>)
    let sz_u32 = meta Meta::size_of(<U32>)
    let al_u32 = meta Meta::align_of(<U32>)
    let sz_u8 = meta Meta::size_of(<U8>)
    let sz_arr = meta Meta::size_of(<[4]U8>)
    ok_u32 && ok_arr && not_str && sz_u32 == 4 && al_u32 == 4 && sz_u8 == 1 && sz_arr == 4
}

fn endian_roundtrip() @no(gc, panic, abort, diverge) -> int |> U32 {
    let mut buf: [4]U8 = [in(let _, 0..4) -> 0]
    Sys::Endian::write_u32_be(4, mut buf, 0, 0x12345678)
    Sys::Endian::read_u32_be(ref buf, 0)
}

fn main() -> () {
    with Gain::scale = \x -> Sys::Bits::wrapping_mul_u32(x, 3)
    assert(process_signal(10) == 31)
    assert(fold_small(10) == 45)
    assert(check_flat_meta())
    assert(endian_roundtrip() == 0x12345678)
    assert(Sys::Bits::clz_u32(1) == 31)
    assert(Sys::Bits::ctz_u32(8) == 3)
    assert(Sys::Bits::popcount_u32(0xF0F0) == 8)
    assert(Sys::Bits::bswap_u16(0x1234) == 0x3412)
    assert(Sys::Bits::bswap_u32(0x12345678) == 0x78563412)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("zero_coloring{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}

#[test]
fn no_gc_rejects_gc_handler_and_gc_callee_with_e0628() {
    let source = r#"
fn alloc_str(x: int) -> str { "${x}" }

fn bad_caller(x: int) @no(gc) -> str {
    alloc_str(x)
}

fn main() -> () {
    let _ = bad_caller(1)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let checked = Driver.check(&pkg, Stage::Access);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0628)),
        "expected E0628, got: {:?}",
        checked.result.diagnostics
    );
}

#[test]
fn packed_sys_buf_and_proved_ops_in_nogc_aot() -> Result<(), String> {
    let source = r#"
use std/sys

fn sum_proved(n |> 1..=16, ref xs: [n]U32) @no(Eff::Runtime) -> |> U32 {
    recur 0..n as i, 0 as acc
    where 0 <= acc && acc <= 16000 {
        let v = xs[i]
        if v <= 1000 {
            let next = acc + v
            if next <= 16000 {
                recur(i + 1, next)
            } else {
                acc
            }
        } else {
            acc
        }
    } else {
        acc
    }
}

fn main() @io @no(Eff::Runtime) -> () {
    let mut b_i8 = Sys::Buf::alloc_or_exit<I8>(4, -7)
    defer Sys::Buf::free(b_i8)
    let _ = Sys::Buf::set(mut b_i8, 1, 127)
    let _ = Sys::Buf::set(mut b_i8, 2, -128)
    let v_i8_0 = Sys::Buf::get_or(ref b_i8, 0, 0)
    let v_i8_1 = Sys::Buf::get_or(ref b_i8, 1, 0)
    let v_i8_2 = Sys::Buf::get_or(ref b_i8, 2, 0)

    let mut b_i32 = Sys::Buf::alloc_or_exit<I32>(2, -100000)
    defer Sys::Buf::free(b_i32)
    let _ = Sys::Buf::set(mut b_i32, 1, 500000)
    let v_i32_0 = Sys::Buf::get_or(ref b_i32, 0, 0)
    let v_i32_1 = Sys::Buf::get_or(ref b_i32, 1, 0)

    let mut b_u8 = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(b_u8)

    let arr: [3]U32 = [10, 20, 30]
    let arr_sum = sum_proved(3, ref arr)

    let total: int = arr_sum + (v_i8_1 + v_i8_2 - v_i8_0) + (v_i32_1 + v_i32_0)
    if total >= 0 && total <= 0xFFFFFFFF {
        let n = Sys::Fmt::u32_into_buf(mut b_u8, total)
        if n > 0 {
            let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref b_u8, 0, n)
            let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
        }
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.runtime = RuntimeProfile::NoGc;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("packed_buf_nogc{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    // 60 + (127 - 128 - (-7)) + (500000 - 100000) = 60 + 6 + 400000 = 400066
    assert_eq!(output.stdout, b"400066\n");
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            for forbidden in [
                "lrt_create",
                "lrt_finish",
                "immix",
                "num_bigint",
                "corosensei",
            ] {
                assert!(
                    !syms.contains(forbidden),
                    "packed_sys_buf nogc binary must not link `{forbidden}`"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn layer1_local_array_runs_in_nogc_aot_without_gc() -> Result<(), String> {
    let source = r#"
use std/sys

fn compute_local() @no(Eff::Runtime) -> |> U32 {
    let mut xs: []U32 = []
    Array::push(mut xs, 30)
    Array::push(mut xs, 10)
    Array::push(mut xs, 20)
    Array::sort(mut xs)
    Array::reverse(mut xs)
    let ys: []U32 = [1, 2, 3]
    let snap = ys
    if len(ref xs) == 3 && len(ref snap) == 3 {
        let a = xs[0]
        let b = xs[1]
        let c = xs[2]
        let s = snap[0]
        if a <= 100 && b <= 100 && c <= 100 && s <= 10 {
            a * 100 + b * 10 + c + s
        } else {
            0
        }
    } else {
        0
    }
}

fn main() @io @no(Eff::Runtime) -> () {
    let mut out = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(out)
    let res = compute_local()
    let n = Sys::Fmt::u32_into_buf(mut out, res)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref out, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.runtime = RuntimeProfile::NoGc;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("layer1_local_arr{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    // sorted & reversed: [30, 20, 10] -> 30*100 + 20*10 + 10 + snap[0](1) = 3211
    assert_eq!(output.stdout, b"3211\n");
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            for forbidden in [
                "lrt_create",
                "lrt_finish",
                "immix",
                "num_bigint",
                "corosensei",
            ] {
                assert!(
                    !syms.contains(forbidden),
                    "layer1 nogc binary must not link `{forbidden}`"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn layer2_arena_scope_runs_in_nogc_aot_with_nesting_and_overflow() -> Result<(), String> {
    let source = r#"
use std/sys

type Pt = .{ x |> U32, y |> U32 }

fn run_arena() @io @no(Eff::Runtime) -> |> U32 {
    -- Small initial capacity (128 bytes) forces overflow chunk allocation and cleanup on rewind.
    let mut outer = Sys::Arena::create_or_exit(128)
    defer Sys::Arena::free(outer)

    let total: int |> U32 = {
        with Sys::Arena::scope<U32>(mut outer)
        let mut xs: []U32 = []
        recur 0..80 as i {
            Array::push(mut xs, i)
            recur(i + 1)
        }
        -- Nested arena returning a flat composite evacuated into `outer` before `inner` rewinds.
        let mut inner = Sys::Arena::create_or_exit(128)
        defer Sys::Arena::free(inner)
        let pt: Pt = {
            with Sys::Arena::scope(mut inner)
            let mut pts: []Pt = []
            Array::push(mut pts, .{ x: 11, y: 22 })
            Array::push(mut pts, .{ x: 33, y: 44 })
            let out: Pt = if len(ref pts) == 2 {
                let p0 = pts[0]
                let p1 = pts[1]
                if p0.x <= 100 && p1.y <= 100 {
                    .{ x: p0.x + p1.y, y: 7 }
                } else {
                    .{ x: 0, y: 0 }
                }
            } else {
                .{ x: 0, y: 0 }
            }
            out
        }
        let inner_after = Sys::Arena::used(ref inner)
        let ans: int |> U32 = if len(ref xs) == 80 && inner_after == 0 {
            let last = xs[79]
            let s = last + pt.x + pt.y
            if s >= 0 && s <= 300 {
                s
            } else {
                0
            }
        } else {
            0
        }
        ans
    }
    let outer_after = Sys::Arena::used(ref outer)
    if outer_after == 0 { total } else { 0 }
}

fn main() @io @no(Eff::Runtime) -> () {
    let mut out = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(out)
    let res = run_arena()
    let n = Sys::Fmt::u32_into_buf(mut out, res)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref out, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.runtime = RuntimeProfile::NoGc;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp.path().join(format!(
        "layer2_arena_scope{}",
        std::env::consts::EXE_SUFFIX
    ));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    // xs[79] (79) + pt.x (11 + 44 = 55) + pt.y (7) = 141
    assert_eq!(output.stdout, b"141\n");
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            for forbidden in [
                "lrt_create",
                "lrt_finish",
                "immix",
                "num_bigint",
                "corosensei",
            ] {
                assert!(
                    !syms.contains(forbidden),
                    "layer2 arena nogc binary must not link `{forbidden}`"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn arena_scope_rejects_escape_e0607_and_ctl() {
    let escape_source = r#"
use std/sys

fn bad_escape() @io -> () {
    let mut arena = Sys::Arena::create_or_exit(1024)
    defer Sys::Arena::free(arena)
    var leaked: []U32 = []
    {
        with Sys::Arena::scope(mut arena)
        let tmp: []U32 = [42]
        leaked = tmp
    }
    let _ = len(ref leaked)
}

fn main() @io -> () { bad_escape() }
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), escape_source.as_bytes().to_vec());
    let checked = Driver.check(&pkg, Stage::Access);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0607)),
        "expected E0607 for arena escape, got: {:?}",
        checked.result.diagnostics
    );

    let ctl_source = r#"
use std/sys

eff Abort {
    ctl stop() -> never
}

fn bad_ctl() @io @Abort -> () {
    let mut arena = Sys::Arena::create_or_exit(1024)
    defer Sys::Arena::free(arena)
    with Sys::Arena::scope(mut arena)
    Abort::stop()
}

fn main() @io -> () {
    with ctl Abort::stop = \_ -> ()
    bad_ctl()
}
"#;
    let mut ctl_pkg = VirtualPackage::new(Unit::Bin);
    ctl_pkg.insert(ctl_pkg.entry.clone(), ctl_source.as_bytes().to_vec());
    let ctl_checked = Driver.check(&ctl_pkg, Stage::Access);
    assert!(
        !ctl_checked.result.diagnostics.is_empty(),
        "expected error rejecting ctl across Sys::Arena::scope"
    );
}

#[test]
fn mixed_gc_mode_arena_scope_evacuates_composite_return() -> Result<(), String> {
    let source = r#"
use std/sys
use std/testing::assert

type Pair = .{ a |> U32, b |> U32 }

fn make_pair() @io -> new Pair {
    let mut arena = Sys::Arena::create_or_exit(256)
    defer Sys::Arena::free(arena)
    with Sys::Arena::scope(mut arena)
    let mut scratch: []U32 = []
    Array::push(mut scratch, 19)
    Array::push(mut scratch, 23)
    if len(ref scratch) == 2 {
        let x = scratch[0]
        let y = scratch[1]
        .{ a: x, b: y }
    } else {
        .{ a: 0, b: 0 }
    }
}

fn main() @io -> () {
    let p = make_pair()
    assert(p.a == 19)
    assert(p.b == 23)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("mixed_arena_evac{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}
