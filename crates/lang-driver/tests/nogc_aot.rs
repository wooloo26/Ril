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
