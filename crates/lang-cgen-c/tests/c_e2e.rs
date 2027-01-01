#![forbid(unsafe_code)]

use std::{fs, path::Path, process::Command};

use lang_cgen_c::CEmitOptions;
use lang_driver::{Compiler, Driver, c::find_c_compiler};
use lang_session::{Stage, Unit, VirtualPackage};
use lang_source::{
    diag::Code,
    target::{CompileTarget, NoProfile},
};

fn strict_compile_and_run(
    work_dir: &Path,
    c_files: &[&Path],
    exe_name: &str,
) -> Result<std::process::Output, String> {
    let cc = find_c_compiler(None).ok_or("no C11 compiler found (cc/gcc/clang)")?;
    let exe = work_dir.join(format!("{exe_name}{}", std::env::consts::EXE_SUFFIX));
    let sanitize = !cfg!(target_os = "windows") && std::env::var_os("RIL_C_SANITIZE").is_some();
    let mut cmd = Command::new(&cc);
    cmd.arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wpedantic")
        .arg(if sanitize { "-O1" } else { "-O2" })
        .arg("-I")
        .arg(work_dir);
    if sanitize {
        cmd.arg("-g")
            .arg("-fno-omit-frame-pointer")
            .arg("-fsanitize=address,undefined")
            .arg("-fno-sanitize-recover=undefined");
    }
    for f in c_files {
        cmd.arg(f);
    }
    cmd.arg("-o").arg(&exe);
    if !cfg!(target_os = "windows") {
        cmd.arg("-lm").arg("-lpthread");
    }
    let build = cmd.output().map_err(|e| format!("spawn {cc}: {e}"))?;
    if !build.status.success() {
        return Err(format!(
            "strict C11 compile failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        ));
    }
    let mut run_cmd = Command::new(&exe);
    if sanitize {
        run_cmd
            .env(
                "ASAN_OPTIONS",
                "detect_leaks=1:detect_stack_use_after_return=0",
            )
            .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1");
    }
    run_cmd.output().map_err(|e| format!("run {exe:?}: {e}"))
}

#[test]
fn c_target_forbids_gc_runtime_and_gc_allocations() {
    let err = CompileTarget::C
        .validate_no(NoProfile::NONE)
        .expect_err("target = c must reject empty no without gc");
    assert!(err.contains("gc"));
    assert_eq!(CompileTarget::C.default_no(), NoProfile::NOGC);

    let source = r#"
fn main() -> () {
    let xs = [1, 2, 3]
    let _ = len(xs)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let checked = Driver.check(&pkg, Stage::Access);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0628)),
        "expected E0628 for GC allocation under target = c, got: {:?}",
        checked.result.diagnostics
    );
}

#[test]
fn c_target_strict_c11_exec_sys_buf_arena_stack_and_math() -> Result<(), String> {
    let source = r#"
use std/bits
use std/endian
use std/fd
use std/number_text
use std/sys

type Pt = .{ x |> U32, y |> U32 }

fn run_all() @io @no(gc, panic, abort, diverge) -> I32 {
    -- Stack fixed-size array
    let mut arr: [4]f64 = [1.0, 2.0, 3.0, 4.0]
    arr[0] = 1.0
    let s = Math::sqrt(arr[0] + arr[1] + arr[2] + arr[3] + 6.0)
    if s < 3.99 || s > 4.01 {
        return 1
    }

    -- Manual linear f64 buffer + direct indexing + resize
    let Ok(mut fbuf) = Sys::Buffer::alloc<f64>(3, 1.5) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(fbuf)
    fbuf[0] = 2.5
    if !Sys::Buffer::resize(mut fbuf, 5, 4.0) || len(ref fbuf) != 5 {
        return 2
    }
    let fsum = fbuf[0] + fbuf[4]
    if fsum < 6.49 || fsum > 6.51 {
        return 3
    }

    -- Bump arena with overflow chunks and nested evacuation
    let Ok(mut arena) = Sys::Arena::create(128) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    let arena_res: !<U32, Sys::AllocError> = Sys::Arena::frame(mut arena, \ref _ -> {
        let mut pts: []Pt = []
        per 0..32 as i {
            Array::push(mut pts, .{ x: i, y: i * 2 })
        }
        if len(ref pts) == 32 {
            let p = pts[31]
            if p.x <= 100 && p.y <= 100 { p.x + p.y } else { 0 }
        } else {
            0
        }
    })
    let arena_ans: int |> U32 = match arena_res {
        Ok(v) -> v
        Err(_) -> 0
    }
    if arena_ans != 93 || Sys::Arena::used(ref arena) != 0 {
        return 4
    }

    -- Bitops and endian buffer codec
    let Ok(mut raw) = Sys::Buffer::alloc<U8>(8, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(raw)
    Endian::write_u32_be(mut raw, 0, 0x12345678)
    if Endian::read_u32_be(ref raw, 0) != 0x12345678 {
        return 5
    }
    if Bits::count_ones_u32(0xF0F0) != 8 || Bits::leading_zeros_u32(1) != 31 {
        return 6
    }
    0
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let code = run_all()
    if code != 0 {
        Sys::exit_immediate(code)
    }
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, 42) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "demo".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:?}"))?;
    assert!(artifacts.runtime_header_path.is_some());

    let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "demo")?;
    if !out.status.success() {
        return Err(format!(
            "demo exited {:?}: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"42\n");
    Ok(())
}

#[test]
fn c_target_unit_lib_header_integrates_with_c_caller() -> Result<(), String> {
    let source = r#"
use std/bits
use std/sys

pub fn add_u32(a |> U32, b |> U32) @no(gc, panic, abort, diverge) -> U32 {
    Bits::wrapping_add_u32(a, b)
}

pub fn hypot_f64(a: f64, b: f64) @no(gc, panic, abort, diverge) -> f64 {
    Math::sqrt(a * a + b * b)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: false,
        module_stem: "mymath".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:?}"))?;
    let header_path = artifacts
        .header_path
        .as_ref()
        .ok_or("expected generated .h header for --unit lib")?;
    let header_text = fs::read_to_string(header_path).map_err(|e| e.to_string())?;
    assert!(header_text.contains("uint32_t mymath_add_u32(uint32_t p_a, uint32_t p_b);"));
    assert!(header_text.contains("double mymath_hypot_f64(double p_a, double p_b);"));

    let caller_c = dir.path().join("caller.c");
    fs::write(
        &caller_c,
        r#"
#include "mymath.h"
#include <math.h>
#include <stdio.h>

int main(void) {
    uint32_t s = mymath_add_u32(19u, 23u);
    double h = mymath_hypot_f64(3.0, 4.0);
    if (s != 42u || fabs(h - 5.0) > 1e-9) {
        return 1;
    }
    printf("OK %u %.1f\n", s, h);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;

    let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path, &caller_c], "lib_caller")?;
    if !out.status.success() {
        return Err(format!(
            "lib_caller exited {:?}: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"OK 42 5.0\n");
    Ok(())
}

#[test]
fn c_target_compiles_and_runs_all_nogc_benchmarks_strict_c11() -> Result<(), String> {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("cannot locate repo root")?;
    let nogc_dir = repo_root.join("benches/nogc");
    let mut files: Vec<_> = fs::read_dir(&nogc_dir)
        .map_err(|e| format!("read {}: {e}", nogc_dir.display()))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("ril"))
        .collect();
    files.sort();
    assert_eq!(files.len(), 6, "expected 6 nogc benchmarks");

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    for path in files {
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or("invalid bench filename")?;
        let src = fs::read(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.target = CompileTarget::C;
        pkg.no = NoProfile::NOGC;
        pkg.insert(pkg.entry.clone(), src);

        let opts = CEmitOptions {
            is_executable: true,
            emit_header: false,
            inline_runtime: false,
            freestanding: false,
            module_stem: stem.to_owned(),
        };
        let artifacts = Compiler::default()
            .build_c_to_dir(&pkg, dir.path(), None, &opts)
            .map_err(|diags| format!("C emit failed for {stem}: {diags:?}"))?;
        let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path], stem)?;
        if !out.status.success() {
            return Err(format!(
                "C benchmark `{stem}` failed with {:?}: {}",
                out.status.code(),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
    }
    Ok(())
}

#[test]
fn c_target_safe_decl_c_boundary_guards_rollback_and_handle_table() -> Result<(), String> {
    let ril_src = r#"
use std/ffi
use std/fd
use std/number_text
use std/sys

ffi(c) Host {
    ref fn sum_bytes(ref buf: Sys::Buffer<U8>) @no(all) -> U32
    fn checked_score(mode |> U32) @no(io, panic, abort, diverge) -> !<0..=100, Ffi::Fault>
    fn checked_float(bad: bool) @no(io, panic, abort, diverge) -> !<f64 |> Float::Finite, Ffi::Fault>
    mut fn mutate_buf(mut buf: Sys::Buffer<U8>, fail: bool) @no(io, panic, abort, diverge) -> !<(), Ffi::Fault>
    fn open_box(val |> I32) @io @no(panic, abort, diverge) -> new !<Ffi::Handle, Ffi::Fault>
    ref fn read_box(ref h: Ffi::Handle) @io @no(panic, abort, diverge) -> !<I32, Ffi::Fault>
    ref fn close_box(ref h: Ffi::Handle) @io @no(panic, abort, diverge) -> !<(), Ffi::Fault>
    fn forged_handle() @no(io, panic, abort, diverge) -> new !<Ffi::Handle, Ffi::Fault>
}

fn bit(ok: bool, v |> U16) @no(gc, panic, abort, diverge) -> U16 {
    if ok { v } else { 0 }
}

fn emit_u32(v |> U32) @io @no(gc, panic, abort, diverge) -> () {
    let Ok(mut b) = Sys::Buffer::alloc<U8>(32, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b)
    match NumberText::write_u32(mut b, v) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref b, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}

fn main() @io @no(gc) -> () {
    let Ok(mut arena) = Sys::Arena::create(4096) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)

    let res = Sys::Arena::frame(mut arena, \ref _ -> {
        let Ok(mut buf) = Sys::Buffer::alloc<U8>(4, 10) else { Sys::exit_immediate(12) }
        defer Sys::Buffer::free(buf)
        -- 1. Pure @no(all) C helper
        let b1 = bit(Host::sum_bytes(ref buf) == 40, 1)
        -- 2. Valid score, OutOfRange guard, HostError
        let b2 = bit(match Host::checked_score(0) {
            Ok(v) -> v == 42
            Err(_) -> false
        }, 2)
        let b4 = bit(match Host::checked_score(1) {
            Err(Ffi::Fault::OutOfRange) -> true
            _ -> false
        }, 4)
        let b8 = bit(match Host::checked_score(2) {
            Err(Ffi::Fault::HostError(c)) -> c == -7
            _ -> false
        }, 8)
        -- 3. NonFinite f64 boundary guard
        let b16 = bit(match Host::checked_float(true) {
            Err(Ffi::Fault::NonFinite) -> true
            _ -> false
        }, 16)
        let b32 = bit(match Host::checked_float(false) {
            Ok(x) -> x > 3.0 && x < 4.0
            Err(_) -> false
        }, 32)
        -- 4. Transactional mut Sys::Buffer rollback & commit
        let b64 = bit(match Host::mutate_buf(mut buf, true) {
            Err(Ffi::Fault::HostError(5)) ->
                len(ref buf) > 0 && buf[0] == 10
            _ -> false
        }, 64)
        let b128 = bit(match Host::mutate_buf(mut buf, false) {
            Ok(()) ->
                len(ref buf) > 0 && buf[0] == 99
            Err(_) -> false
        }, 128)
        -- 5. Generation-checked Ffi::Handle lifecycle & forged handle rejection
        let b_handle = match Host::open_box(123) {
            Ok(h) -> {
                let h1 = bit(Ffi::same_handle(h, h), 256)
                let h2 = bit(match Host::read_box(h) {
                    Ok(v) -> v == 123
                    Err(_) -> false
                }, 512)
                let h_close = bit(match Host::close_box(h) {
                    Ok(()) -> true
                    Err(_) -> false
                }, 0)
                let h3 = bit(match Host::read_box(h) {
                    Err(Ffi::Fault::InvalidHandle) -> true
                    _ -> false
                }, 1024)
                h1 + h2 + h3 + h_close
            }
            Err(_) -> 0
        }
        let b2048 = bit(match Host::forged_handle() {
            Err(Ffi::Fault::InvalidHandle) -> true
            _ -> false
        }, 2048)
        let bh_u16 = if b_handle >= 0 && b_handle <= 65535 { b_handle } else { 0 }
        let score_sum = b1 + b2 + b4 + b8 + b16 + b32 + b64 + b128 + bh_u16 + b2048
        emit_u32(score_sum)
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
}
"#;

    let ffi_c_src = r#"
#include "main.decl.h"
#include <math.h>
#include <stdlib.h>

#define BOX_TAG UINT32_C(0xCAFE)

uint32_t host_sum_bytes(RilSlice_u8 buf) {
    uint32_t acc = 0;
    for (size_t i = 0; i < buf.len; i++) {
        acc += buf.ptr[i];
    }
    return acc;
}

RilResult_i64 host_checked_score(uint32_t mode) {
    RilResult_i64 r;
    r.ok = true;
    r.value = 42;
    r.fault.tag = RIL_FAULT_OUT_OF_RANGE;
    r.fault.host_code = 0;
    if (mode == 1u) {
        /* Deliberately violate 0..=100 contract; Ril boundary guard must catch OutOfRange */
        r.value = 150;
    } else if (mode == 2u) {
        r.ok = false;
        r.fault.tag = RIL_FAULT_HOST_ERROR;
        r.fault.host_code = -7;
    }
    return r;
}

RilResult_f64 host_checked_float(bool bad) {
    RilResult_f64 r;
    r.ok = true;
    r.value = bad ? (double)NAN : 3.5;
    r.fault.tag = RIL_FAULT_NON_FINITE;
    r.fault.host_code = 0;
    return r;
}

RilResult_unit host_mutate_buf(RilMutSlice_u8 buf, bool fail) {
    RilResult_unit r;
    r.ok = !fail;
    r.value = 0;
    r.fault.tag = RIL_FAULT_HOST_ERROR;
    r.fault.host_code = 5;
    if (buf.len > 0u) {
        buf.ptr[0] = 99u;
    }
    return r;
}

RilResult_handle host_open_box(int32_t val) {
    RilResult_handle r;
    r.ok = false;
    r.value.slot = 0u;
    r.value.gen = 0u;
    r.fault.tag = RIL_FAULT_OUT_OF_MEMORY;
    r.fault.host_code = 0;
    int32_t *p = (int32_t *)malloc(sizeof(int32_t));
    if (p == NULL) {
        return r;
    }
    *p = val;
    RilFfiHandle h = ril_ffi_handle_alloc(p, BOX_TAG);
    if (h.gen == 0u) {
        free(p);
        return r;
    }
    r.ok = true;
    r.value = h;
    return r;
}

RilResult_i32 host_read_box(RilFfiHandle h) {
    RilResult_i32 r;
    int32_t *p = (int32_t *)ril_ffi_handle_get(h, BOX_TAG);
    if (p == NULL) {
        r.ok = false;
        r.value = 0;
        r.fault.tag = RIL_FAULT_INVALID_HANDLE;
        r.fault.host_code = 0;
        return r;
    }
    r.ok = true;
    r.value = *p;
    r.fault.tag = RIL_FAULT_OUT_OF_RANGE;
    r.fault.host_code = 0;
    return r;
}

RilResult_unit host_close_box(RilFfiHandle h) {
    RilResult_unit r;
    int32_t *p = (int32_t *)ril_ffi_handle_take(h, BOX_TAG);
    if (p == NULL) {
        r.ok = false;
        r.value = 0;
        r.fault.tag = RIL_FAULT_INVALID_HANDLE;
        r.fault.host_code = 0;
        return r;
    }
    free(p);
    r.ok = true;
    r.value = 0;
    r.fault.tag = RIL_FAULT_OUT_OF_RANGE;
    r.fault.host_code = 0;
    return r;
}

RilResult_handle host_forged_handle(void) {
    RilResult_handle r;
    r.ok = true;
    r.value.slot = 999u;
    r.value.gen = 1u;
    r.fault.tag = RIL_FAULT_INVALID_HANDLE;
    r.fault.host_code = 0;
    return r;
}
"#;

    let src_dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let out_dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(src_dir.path().join("main.ffi.c"), ffi_c_src).map_err(|e| e.to_string())?;

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.entry = src_dir.path().join("main.ril");
    pkg.insert(pkg.entry.clone(), ril_src.as_bytes().to_vec());

    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "decl_c_prog".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, out_dir.path(), Some(src_dir.path()), &opts)
        .map_err(|diags| format!("C decl_c emit failed: {diags:#?}"))?;

    assert_eq!(artifacts.decl_header_paths.len(), 1);
    assert_eq!(artifacts.ffi_c_paths.len(), 1);
    let mut c_files: Vec<&Path> = vec![&artifacts.c_path];
    for f in &artifacts.ffi_c_paths {
        c_files.push(f.as_path());
    }
    let out = strict_compile_and_run(out_dir.path(), &c_files, "decl_c_prog")?;
    if !out.status.success() {
        return Err(format!(
            "decl_c_prog exited {:?}\nstdout: {}\nstderr: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    // 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 + 256 + 512 + 1024 + 2048 = 4095
    assert_eq!(out.stdout, b"4095\n");
    Ok(())
}

#[test]
fn c_target_monomorphizes_nested_with_effects_and_std_time() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys
use std/time

eff MotorBus {
    fn stamp(cmd |> I32) -> U62
}

fn control_step(cmd |> I32) @MotorBus @no(gc, panic, abort, diverge) -> U62 {
    MotorBus::stamp(cmd)
}

fn hw_stamp(cmd |> I32) @Time::MonotonicClock @no(gc, panic, abort, diverge) -> U62 {
    let t0 = Time::now_ns()
    let dt = Time::elapsed_ns(t0)
    if cmd > 0 && dt <= 1000000000000 { dt + 42 } else { 0 }
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let res = {
        with Time::monotonic_clock_host()
        with MotorBus::stamp = \cmd -> hw_stamp(cmd)
        control_step(1)
    }
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    let clamped = if res >= 42 { 42 } else { 0 }
    match NumberText::write_u32(mut out, clamped) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "nested_eff_time".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("C nested eff + std/time emit failed: {diags:#?}"))?;

    let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "nested_eff_time")?;
    if !out.status.success() {
        return Err(format!(
            "nested_eff_time failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"42\n");
    Ok(())
}

#[test]
fn c_target_sys_buf_flat_record_ring_buffer() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

type nom ImuSample(.{ ax: f64, ay: f64, az: f64, ts |> U62 })

mut fn push_imu(
    mut ring: Sys::Buffer<ImuSample>,
    idx |> U62,
    ax: f64,
    ay: f64,
    az: f64,
    ts |> U62,
) @no(gc, panic, abort, diverge) -> ()
    where idx < Len<ring>
    -> Len<ring> == Len<Pre<ring>> {
    ring[idx] = ImuSample::(.{ ax: ax, ay: ay, az: az, ts: ts })
}

ref fn read_sum(ref ring: Sys::Buffer<ImuSample>) @no(gc, panic, abort, diverge) -> U32 {
    let n = len(ref ring)
    loop 0..n as i, 0 as total
    where in(total, 0..=1000000) {
        let ts = ring[i]._.ts
        let ax = ring[i]._.ax
        let ay = ring[i]._.ay
        let az = ring[i]._.az
        let next = if ax + ay + az > 5.0 && ts <= 1000 && total <= 100000 {
            total + ts
        } else {
            total
        }
        recur(i + 1, next)
    } else {
        total
    }
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let Ok(mut arena) = Sys::Arena::create(4096) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    let res = Sys::Arena::frame(mut arena, \ref _ -> {

        let Ok(mut ring) = Sys::Buffer::alloc<ImuSample>(4, ImuSample::(.{ ax: 0.0, ay: 0.0, az: 0.0, ts: 0 })) else { Sys::exit_immediate(12) }
        defer Sys::Buffer::free(ring)

        push_imu(mut ring, 0, 1.0, 2.0, 3.0, 100)
        push_imu(mut ring, 1, 0.5, 0.5, 0.5, 200)
        push_imu(mut ring, 2, 2.0, 2.0, 2.0, 300)

        -- Copy slot 0 into slot 3 via full-record arena read + write.
        let copy_ok = if len(ref ring) >= 4 {
            let s0 = ring[0]
            ring[3] = s0
            ring[3]._.ts == 100
        } else {
            false
        }

        let total = read_sum(ref ring)
        let ans = if copy_ok && total <= 10000 { total + 1 } else { 0 }

        let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
        defer Sys::Buffer::free(out)
        match NumberText::write_u32(mut out, ans) {
            Ok(n) -> {
                let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
                let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
            }
            Err(_) -> ()
        }
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "flat_record_buf".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("C flat record buf emit failed: {diags:#?}"))?;

    let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "flat_record_buf")?;
    if !out.status.success() {
        return Err(format!(
            "flat_record_buf failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    // slot 0 (100) + slot 2 (300) + slot 3 (100) = 500, + 1 = 501
    assert_eq!(out.stdout, b"501\n");
    Ok(())
}

#[test]
fn c_target_std_bits_endian_and_crc16_nogc() -> Result<(), String> {
    let source = r#"
use std/bits
use std/endian
use std/fd
use std/number_text
use std/sys

ref fn crc16_ccitt(ref data: []U8) @no(gc, panic, abort, diverge) -> U16 {
    let n = len(ref data)
    per 0..n as i, 0xFFFF as crc: U16 {
        let hi: U16 = macro(bits { integer shift_left (and {data[i]} 0xFF) 8 })
        let init: U16 = macro(bits { integer and (xor {crc} {hi}) 0xFFFF })
        per 0..8, init as x: U16 {
            let shifted: U16 = macro(bits { integer and (shift_left {x} 1) 0xFFFF })
            if macro(bits { integer and {x} 0x8000 }) != 0 {
                macro(bits { integer and (xor {shifted} 0x1021) 0xFFFF })
            } else {
                shifted
            }
        }
    }
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let check: [9]U8 = [49, 50, 51, 52, 53, 54, 55, 56, 57]
    let crc16_ok = crc16_ccitt(check) == 0x29B1
    let bits_ok = Bits::rotate_left_u32(0x12345678, 8) == 0x34567812 &&
        Bits::swap_bytes_u32(0x12345678) == 0x78563412 &&
        Bits::leading_zeros_u32(1) == 31 &&
        Bits::count_ones_u64(0xF0F0_0000_0000_000F) == 12
    let mut raw: [16]U8 = [per 0..16 -> 0]
    Endian::write_u32_be(mut raw, 0, 0x12345678)
    Endian::write_u64_le(mut raw, 4, 0x0102030405060708)
    let endian_ok = Endian::read_u32_be(ref raw, 0) == 0x12345678 &&
        Endian::read_u64_le(ref raw, 4) == 0x0102030405060708
    let wrap_ok = Bits::wrapping_add_u32(0xFFFFFFFF, 1) == 0 &&
        Bits::wrapping_sub_u64(0, 1) == 0xFFFFFFFFFFFFFFFF
    let rev_ok = Bits::rotate_right_u64(0x0000_0000_0000_0001, 4) == 0x1000_0000_0000_0000

    let s0 |> 0..=1 = if crc16_ok { 1 } else { 0 }
    let s1 |> 0..=2 = if bits_ok { 2 } else { 0 }
    let s2 |> 0..=4 = if endian_ok { 4 } else { 0 }
    let s3 |> 0..=8 = if wrap_ok { 8 } else { 0 }
    let s4 |> 0..=16 = if rev_ok { 16 } else { 0 }
    let score = s0 + s1 + s2 + s3 + s4

    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, score) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "std_bits_endian_nogc".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("C std/bits emit failed: {diags:#?}"))?;

    let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "std_bits_endian_nogc")?;
    if !out.status.success() {
        return Err(format!(
            "std_bits_endian_nogc failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"31\n");
    Ok(())
}

#[test]
fn c_target_freestanding_compiles_with_ffreestanding_and_rejects_os_host() -> Result<(), String> {
    let source = r#"
use std/math

ref fn crc16_ccitt(ref data: []U8) @no(gc, panic, abort, diverge) -> U16 {
    let n = len(ref data)
    per 0..n as i, 0xFFFF as crc: U16 {
        let hi: U16 = macro(bits { integer shift_left (and {data[i]} 0xFF) 8 })
        let init: U16 = macro(bits { integer and (xor {crc} {hi}) 0xFFFF })
        per 0..8, init as x: U16 {
            let shifted: U16 = macro(bits { integer and (shift_left {x} 1) 0xFFFF })
            if macro(bits { integer and {x} 0x8000 }) != 0 {
                macro(bits { integer and (xor {shifted} 0x1021) 0xFFFF })
            } else {
                shifted
            }
        }
    }
}

pub fn frame_crc16(b0 |> U8, b1 |> U8, b2 |> U8, b3 |> U8) @no(gc, panic, abort, diverge) -> U16 {
    let frame: [4]U8 = [b0, b1, b2, b3]
    crc16_ccitt(frame)
}

pub fn mcu_hypot(x: f64, y: f64) @no(gc, panic, abort, diverge) -> f64 {
    Float::floor(Math::sqrt(x * x + y * y) * 100.0)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "mcu_ctrl".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("freestanding C emit failed: {diags:#?}"))?;

    // Compile the generated C translation unit with `-ffreestanding` (zero OS headers, zero libc/libm).
    let cc = find_c_compiler(None).ok_or_else(|| "no C compiler found".to_owned())?;
    let obj_path = dir.path().join("mcu_ctrl.o");
    let cc_out = Command::new(&cc)
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wpedantic")
        .arg("-ffreestanding")
        .arg("-c")
        .arg(&artifacts.c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke {cc}: {e}"))?;
    if !cc_out.status.success() {
        return Err(format!(
            "freestanding compile failed:\n{}\n{}",
            String::from_utf8_lossy(&cc_out.stdout),
            String::from_utf8_lossy(&cc_out.stderr)
        ));
    }

    // Link object file against a hosted test harness (without `-lm`!) to verify runtime output.
    let caller_c = dir.path().join("caller.c");
    std::fs::write(
        &caller_c,
        r#"
#include <stdio.h>
#include "mcu_ctrl.h"
int main(void) {
    uint16_t crc = mcu_ctrl_frame_crc16(49, 50, 51, 52);
    double h = mcu_ctrl_mcu_hypot(3.0, 4.0);
    printf("%u %.0f\n", (unsigned)crc, h);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let bin_path = dir.path().join("mcu_test_bin");
    let link_out = Command::new(&cc)
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg(&caller_c)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to link: {e}"))?;
    if !link_out.status.success() {
        return Err(format!(
            "freestanding link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        ));
    }
    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run mcu_test_bin: {e}"))?;
    assert!(run_out.status.success());
    // CRC-16/CCITT-FALSE("1234") = 0x5349 = 21321, floor(sqrt(25)*100) = 500
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "21321 500\n");

    // Verify OS host ops are rejected when `freestanding: true`.
    let os_source = r#"
use std/time
pub fn bad_tick() @io @no(gc, panic, abort, diverge) -> U62 {
    with Time::monotonic_clock_host()
    Time::now_ns()
}
"#;
    let mut os_pkg = VirtualPackage::new(Unit::Lib);
    os_pkg.target = CompileTarget::C;
    os_pkg.no = NoProfile::NOGC;
    os_pkg.insert(os_pkg.entry.clone(), os_source.as_bytes().to_vec());
    let os_res = Compiler::default().build_c_to_dir(&os_pkg, dir.path(), None, &opts);
    assert!(
        os_res.is_err(),
        "freestanding C11 must reject OS Time::monotonic_clock_host"
    );
    Ok(())
}

#[test]
fn c_target_unit_lib_rich_exports_opaque_state_slices_option_and_result() -> Result<(), String> {
    let source = r#"
use std/ffi
use std/sys

ref fn crc16_ccitt(ref data: []U8) @no(gc, panic, abort, diverge) -> U16 {
    let n = len(ref data)
    per 0..n as i, 0xFFFF as crc: U16 {
        let hi: U16 = macro(bits { integer shift_left (and {data[i]} 0xFF) 8 })
        let init: U16 = macro(bits { integer and (xor {crc} {hi}) 0xFFFF })
        per 0..8, init as x: U16 {
            let shifted: U16 = macro(bits { integer and (shift_left {x} 1) 0xFFFF })
            if macro(bits { integer and {x} 0x8000 }) != 0 {
                macro(bits { integer and (xor {shifted} 0x1021) 0xFFFF })
            } else {
                shifted
            }
        }
    }
}

pub type nom Vec2(.{ x: f64, y: f64 })

pub type(sub) nom MotorCtrl(.{ var pos: f64, var ticks |> U32 })

pub fn motor_init(start_pos: f64) -> new MotorCtrl {
    let z |> U32 = 0
    MotorCtrl::(.{ var pos: start_pos, var ticks: z })
}

pub mut fn motor_step(mut ctrl: MotorCtrl, vel: f64, dt: f64) @no(gc, panic, abort, diverge) -> f64 {
    ctrl._.pos = ctrl._.pos + vel * dt
    let t = ctrl._.ticks
    if t >= 0 && t < 1000000 {
        ctrl._.ticks = t + 1
    }
    ctrl._.pos
}

pub ref fn motor_ticks(ref ctrl: MotorCtrl) @no(gc, panic, abort, diverge) -> U32 {
    let t = ctrl._.ticks
    if t >= 0 && t <= 4294967295 { t } else { 0 }
}

pub ref fn parse_crc_frame(ref buf: Sys::Buffer<U8>) -> !<Vec2, Ffi::Fault> {
    let n = len(ref buf)
    if n < 4 {
        return Err(Ffi::Fault::LengthMismatch)
    }
    let crc = crc16_ccitt(ref buf)
    Ok(Vec2::(.{ x: Int::to_float(crc), y: Int::to_float(n) }))
}

pub mut fn scale_inplace(mut samples: Sys::Buffer<f64>, gain: f64) @no(gc, panic, abort, diverge) -> () {
    let n = len(ref samples)
    per 0..n as i {
        samples[i] = samples[i] * gain
    }
}

pub fn maybe_positive(x |> I32) -> ?I32 {
    if x > 0 { Some(x) } else { None }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "robot_fw".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("rich C lib emit failed: {diags:#?}"))?;

    let hdr_path = artifacts
        .header_path
        .as_ref()
        .ok_or_else(|| "missing generated robot_fw.h".to_owned())?;
    let hdr_text = std::fs::read_to_string(hdr_path).map_err(|e| e.to_string())?;
    assert!(
        hdr_text.contains("typedef struct RilOpaque_MotorCtrl"),
        "expected sub-sealed opaque state typedef, got:\n{hdr_text}"
    );
    assert!(
        !hdr_text.contains("ticks;"),
        "sub-sealed MotorCtrl must not leak private fields in header:\n{hdr_text}"
    );
    assert!(hdr_text.contains("RilSlice_u8"));
    assert!(hdr_text.contains("RilMutSlice_f64"));
    assert!(hdr_text.contains("RilResult_rec_Vec2"));
    assert!(hdr_text.contains("RilOpt_i32"));

    // Compile the generated library with `-ffreestanding -std=c11 -Wall -Wextra -Werror -Wpedantic`!
    let cc = find_c_compiler(None).ok_or_else(|| "no C compiler found".to_owned())?;
    let obj_path = dir.path().join("robot_fw.o");
    let cc_out = Command::new(&cc)
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wpedantic")
        .arg("-ffreestanding")
        .arg("-c")
        .arg(&artifacts.c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke {cc}: {e}"))?;
    if !cc_out.status.success() {
        return Err(format!(
            "freestanding rich lib compile failed:\n{}\n{}",
            String::from_utf8_lossy(&cc_out.stdout),
            String::from_utf8_lossy(&cc_out.stderr)
        ));
    }

    // Link with a C caller exercising persistent opaque state, zero-copy slices, Result, Option.
    let caller_c = dir.path().join("fw_caller.c");
    std::fs::write(
        &caller_c,
        r#"
#include <stdio.h>
#include "robot_fw.h"

int main(void) {
    RilOpaque_MotorCtrl ctrl = robot_fw_motor_init(10.0);
    double p1 = robot_fw_motor_step(&ctrl, 2.5, 2.0);
    double p2 = robot_fw_motor_step(&ctrl, 1.0, 3.0);
    uint32_t ticks = robot_fw_motor_ticks(&ctrl);

    uint8_t short_buf[2] = {1, 2};
    RilSlice_u8 short_s = { short_buf, 2 };
    RilResult_rec_Vec2 r_err = robot_fw_parse_crc_frame(short_s);

    uint8_t ok_buf[4] = {49, 50, 51, 52};
    RilSlice_u8 ok_s = { ok_buf, 4 };
    RilResult_rec_Vec2 r_ok = robot_fw_parse_crc_frame(ok_s);

    double samples[3] = {1.0, 2.0, 3.0};
    RilMutSlice_f64 ms = { samples, 3 };
    robot_fw_scale_inplace(ms, 4.0);

    RilOpt_i32 o1 = robot_fw_maybe_positive(7);
    RilOpt_i32 o0 = robot_fw_maybe_positive(-3);

    printf("%.0f %.0f %u %d %d %d %.0f %.0f %.0f %d %d %d\n",
        p1, p2, (unsigned)ticks,
        (int)r_err.ok, (int)r_err.fault.tag,
        (int)r_ok.ok, r_ok.value.x, r_ok.value.y,
        samples[0] + samples[1] + samples[2],
        (int)o1.has_value, (int)o1.value, (int)o0.has_value);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let bin_path = dir.path().join("fw_caller_bin");
    let link_out = Command::new(&cc)
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg(&caller_c)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to link: {e}"))?;
    if !link_out.status.success() {
        return Err(format!(
            "rich lib link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        ));
    }
    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run fw_caller_bin: {e}"))?;
    assert!(run_out.status.success());
    // p1=15, p2=18, ticks=2, r_err.ok=0, fault=LengthMismatch(4), r_ok.ok=1, crc=21321, n=4, samples sum=24, o1=(1,7), o0=0
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout),
        "15 18 2 0 4 1 21321 4 24 1 7 0\n"
    );
    Ok(())
}

#[test]
fn multi_target_meta_if_prunes_inactive_decls_on_c_target() -> Result<(), String> {
    let source = r#"
use std/platform
use std/fd

ffi(c) NativeLed {
    fn c_led_value(v |> I32) @no(io) -> I32
}

ffi(js/browser) WebLed {
    fn js_led_value(v |> I32) @io -> I32
}

fn led_step(v |> I32) @no(gc) -> I32 {
    meta if Platform::IS_C_FAMILY {
        NativeLed::c_led_value(v)
    } else {
        WebLed::js_led_value(v)
    }
}

fn main() @io -> () {
    let out = led_step(21)
    let digit = out % 10
    if digit >= 0 && digit <= 9 {
        let one: [1]U8 = [48 + digit]
        let _ = Result::to_option(Fd::write_stdout(one, 0, 1))
    }
}
"#;
    let ffi_c = r#"
#include "main.decl.h"

int32_t native_led_c_led_value(int32_t v) {
    return v * 2;
}
"#;
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let src_dir = dir.path().join("src");
    std::fs::create_dir_all(&src_dir).map_err(|e| e.to_string())?;
    let entry_path = src_dir.join("main.ril");
    std::fs::write(&entry_path, source).map_err(|e| e.to_string())?;
    std::fs::write(src_dir.join("main.ffi.c"), ffi_c).map_err(|e| e.to_string())?;
    // Also place an unrelated dead `*.ffi.c` that would fail compilation if mistakenly picked up!
    std::fs::write(
        src_dir.join("unused_web.ffi.c"),
        "#error dead ffi.c must not be compiled\n",
    )
    .map_err(|e| e.to_string())?;

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let bin_path = dir.path().join("multi_c_bin");
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "main".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(
            &pkg,
            &bin_path,
            Some(&src_dir),
            &opts,
            None,
            &[],
            &[],
            false,
        )
        .map_err(|diags| format!("multi-target C build failed: {diags:#?}"))?;

    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run multi_c_bin: {e}"))?;
    assert!(run_out.status.success());
    // 21 * 2 = 42 -> 48 + 2 = '2'
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "2");
    Ok(())
}

#[test]
fn native_decl_c_gc_types_payload_sum_callbacks_and_zerocopy_views() -> Result<(), String> {
    // 1. Verify omitting `@no(panic)` on a `decl c` callback is rejected with E0912.
    let bad_cb_src = r#"
ffi(c) BadCb {
    fn invoke(cb: fn(int) -> int) @io -> int
}
fn main() @io -> () {
    let _ = BadCb::invoke(\x -> x + 1)
}
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Bin);
    bad_pkg.insert(bad_pkg.entry.clone(), bad_cb_src.as_bytes().to_vec());
    let checked = Compiler::default().check(&bad_pkg, lang_session::Stage::Type);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0912)),
        "decl c callback without @no(panic) must fail E0912, got: {:#?}",
        checked.result.diagnostics
    );

    // 2. Full end-to-end native GC `decl c` test with str, bytes, []I32, payload Sum,
    //    and C callbacks receiving zero-copy external `ref`/`mut Sys::Buffer<U8>`.
    let source = r#"
use std/ffi
use std/io
use std/sys

ref fn crc16_ccitt(ref data: []U8) @no(gc, panic, abort, diverge) -> U16 {
    let n = len(ref data)
    per 0..n as i, 0xFFFF as crc: U16 {
        let hi: U16 = macro(bits { integer shift_left (and {data[i]} 0xFF) 8 })
        let init: U16 = macro(bits { integer and (xor {crc} {hi}) 0xFFFF })
        per 0..8, init as x: U16 {
            let shifted: U16 = macro(bits { integer and (shift_left {x} 1) 0xFFFF })
            if macro(bits { integer and {x} 0x8000 }) != 0 {
                macro(bits { integer and (xor {shifted} 0x1021) 0xFFFF })
            } else {
                shifted
            }
        }
    }
}

type sum SensorEvent {
    Idle
    Reading(I32, f64)
}

ffi(c) NativeBridge {
    fn greet(name: str) @io -> !<str, Ffi::Fault>
    fn bad_utf8() @io -> !<str, Ffi::Fault>
    fn xor_bytes(data: bytes) @io -> bytes
    mut fn bump_slice(mut xs: []I32, delta |> I32) @io -> ()
    fn transform_event(ev: SensorEvent) @io -> SensorEvent
    fn feed_frame(
        cb: fn(ref Sys::Buffer<U8>) @no(panic) -> U32,
        mut_cb: fn(mut Sys::Buffer<U8>) @no(panic) -> (),
    ) @io -> U32
}

fn main() @io -> () {
    with Io::host()
    let g = match NativeBridge::greet("wei") {
        Ok(s) -> s
        Err(_) -> "ERR"
    }
    let bad = match NativeBridge::bad_utf8() {
        Ok(_) -> "unexpected_ok"
        Err(Ffi::Fault::InvalidTag) -> "bad_utf8_caught"
        Err(_) -> "other_fault"
    }
    let xb = NativeBridge::xor_bytes(String::encode_utf8("AB"))
    let mut arr: []I32 = [10, 20, 30]
    NativeBridge::bump_slice(mut arr, 5)
    let ev2 = NativeBridge::transform_event(SensorEvent::Reading(7, 2.5))
    let ev_str = match ev2 {
        SensorEvent::Idle -> "idle"
        SensorEvent::Reading(k, v) -> "{k}:{v}"
    }
    let frame_crc = NativeBridge::feed_frame(
        \ref buf -> crc16_ccitt(ref buf),
        \mut buf -> {
            let n = len(ref buf)
            per 0..n as i {
                let b = buf[i]
                if b < 255 {
                    buf[i] = b + 1
                }
            }
        },
    )
    if len(xb) == 2 && len(ref arr) == 3 {
        Io::println("{g}|{bad}|{xb[0]},{xb[1]}|{arr[0]},{arr[1]},{arr[2]}|{ev_str}|{frame_crc}")
    }
}
"#;

    let ffi_c = r#"
#include "main.decl.h"
#include <string.h>

static char g_greet_buf[64];
static uint8_t g_xor_buf[64];

RilResult_str native_bridge_greet(RilStrView name) {
    const char *prefix = "hi_";
    size_t plen = 3;
    size_t n = name.len < 50 ? name.len : 50;
    memcpy(g_greet_buf, prefix, plen);
    if (n > 0) memcpy(g_greet_buf + plen, name.ptr, n);
    RilResult_str r;
    r.ok = true;
    r.value.ptr = g_greet_buf;
    r.value.len = plen + n;
    r.fault.tag = RIL_FAULT_OUT_OF_RANGE;
    r.fault.host_code = 0;
    return r;
}

RilResult_str native_bridge_bad_utf8(void) {
    static const uint8_t invalid[2] = { 0xFFu, 0xFEu };
    RilResult_str r;
    r.ok = true;
    r.value.ptr = (const char *)invalid;
    r.value.len = 2;
    r.fault.tag = RIL_FAULT_OUT_OF_RANGE;
    r.fault.host_code = 0;
    return r;
}

RilSlice_u8 native_bridge_xor_bytes(RilSlice_u8 data) {
    size_t n = data.len < 64 ? data.len : 64;
    for (size_t i = 0; i < n; i++) {
        g_xor_buf[i] = (uint8_t)(data.ptr[i] ^ 0x20u);
    }
    RilSlice_u8 out = { g_xor_buf, n };
    return out;
}

void native_bridge_bump_slice(RilMutSlice_i32 xs, int32_t delta) {
    for (size_t i = 0; i < xs.len; i++) {
        xs.ptr[i] += delta;
    }
}

RilSum_SensorEvent native_bridge_transform_event(RilSum_SensorEvent ev) {
    RilSum_SensorEvent out;
    memset(&out, 0, sizeof(out));
    if (ev.tag == RIL_SensorEvent_Reading) {
        out.tag = RIL_SensorEvent_Reading;
        out.data.Reading._0 = ev.data.Reading._0 * 3;
        out.data.Reading._1 = ev.data.Reading._1 + 1.5;
    } else {
        out.tag = RIL_SensorEvent_Idle;
    }
    return out;
}

uint32_t native_bridge_feed_frame(
    RilCb_u32_ref_slice_u8 cb,
    RilCb_unit_mut_slice_u8 mut_cb
) {
    uint8_t frame[4] = { 48, 49, 50, 51 }; /* "0123" */
    RilMutSlice_u8 ms = { frame, 4 };
    /* Zero-copy in-place mutation of C stack buffer via Ril callback -> "1234" */
    mut_cb.fn(mut_cb.ctx, ms);
    /* Zero-copy read of mutated C stack buffer via Ril callback -> CRC16("1234") = 21321 */
    RilSlice_u8 rs = { frame, 4 };
    return cb.fn(cb.ctx, rs);
}
"#;

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let entry_path = dir.path().join("main.ril");
    std::fs::write(&entry_path, source).map_err(|e| e.to_string())?;
    std::fs::write(dir.path().join("main.ffi.c"), ffi_c).map_err(|e| e.to_string())?;

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.entry = entry_path.clone();
    pkg.insert(entry_path, source.as_bytes().to_vec());

    let bin_path = dir.path().join("native_gc_decl_bin");
    Compiler::default()
        .compile_aot(&pkg, &bin_path)
        .map_err(|diags| format!("native GC decl c compile_aot failed: {diags:#?}"))?;

    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run native_gc_decl_bin: {e}"))?;
    if !run_out.status.success() {
        return Err(format!(
            "native_gc_decl_bin exited with {:?}:\nstdout: {}\nstderr: {}",
            run_out.status,
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        ));
    }
    // greet("wei")="hi_wei", bad_utf8="bad_utf8_caught", xor_bytes(b"AB")=[97,98] ('a','b'),
    // bump_slice([10,20,30], 5)=[15,25,35], transform_event(7, 2.5)=21:4, CRC16("1234")=21321
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "hi_wei|bad_utf8_caught|97,98|15,25,35|21:4.0|21321"
    );
    Ok(())
}

#[test]
fn sys_io_linear_fd_open_write_poll_read_defer_close_and_freestanding_guard() -> Result<(), String>
{
    // 1. Forgetting to consume linear `Fd` must be rejected with E0625.
    let leak_src = r#"
use std/fd
use std/sys

fn leak_fd() @io -> () {
    let Ok(mut path) = Sys::Buffer::alloc<U8>(2, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(path)
    path[0] = 47
    path[1] = 0
    match Fd::open(ref path, Fd::O_RDONLY, 0) {
        Ok(fd) -> {
            let _ = Fd::raw(ref fd)
        }
        Err(_) -> ()
    }
}

fn main() @io -> () {
    leak_fd()
}
"#;
    let mut leak_pkg = VirtualPackage::new(Unit::Bin);
    leak_pkg.target = CompileTarget::C;
    leak_pkg.no = NoProfile::NOGC;
    leak_pkg.insert(leak_pkg.entry.clone(), leak_src.as_bytes().to_vec());
    let leak_res = Compiler::default().check(&leak_pkg, lang_session::Stage::Access);
    assert!(
        leak_res
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0625)),
        "expected E0625 for unconsumed Fd, got: {:#?}",
        leak_res.result.diagnostics
    );

    // 2. Round-trip open/write_fd/poll_fd/close -> open/read_fd/defer close on both `--target c` and native `--runtime nogc`.
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let test_file = dir.path().join("fd_rt.bin");
    let path_bytes = test_file.to_string_lossy().as_bytes().to_vec();
    let mut fill_path = String::new();
    for (i, &b) in path_bytes.iter().enumerate() {
        fill_path.push_str(&format!("    path[{i}] = {b}\n"));
    }
    let path_len = path_bytes.len();
    let source = format!(
        r#"
use std/fd
use std/sys

fn write_and_read() @io -> I32 {{
    let Ok(mut arena) = Sys::Arena::create(4096) else {{ Sys::exit_immediate(12) }}
    defer Sys::Arena::free(arena)
    let res: !<I32, Sys::AllocError> = Sys::Arena::frame(mut arena, \ref _ -> {{
        let Ok(mut path) = Sys::Buffer::alloc<U8>({path_len}, 0) else {{ Sys::exit_immediate(12) }}
        defer Sys::Buffer::free(path)
{fill_path}
        let flags = meta (Fd::O_RDWR + Fd::O_CREAT + Fd::O_TRUNC)
        let ok_w = match Fd::open(ref path, flags, 420) {{
            Ok(fd) -> {{
                defer Fd::close(fd)
                let Ok(mut payload) = Sys::Buffer::alloc<U8>(4, 0) else {{ Sys::exit_immediate(12) }}
                defer Sys::Buffer::free(payload)
                payload[0] = 87
                payload[1] = 69
                payload[2] = 73
                payload[3] = 33
                let rev_ok = match Fd::poll(ref fd, Fd::POLLOUT, 0) {{
                    Ok(_) -> true
                    Err(_) -> false
                }}
                let nw_ok = match Fd::write(ref fd, ref payload, 0, 4) {{
                    Ok(nw) -> nw == 4
                    Err(_) -> false
                }}
                if rev_ok && nw_ok {{ 1 }} else {{ 0 }}
            }}
            Err(_) -> 0
        }}
        if ok_w != 1 {{
            1
        }} else {{
            match Fd::open(ref path, Fd::O_RDONLY, 0) {{
                Ok(fd) -> {{
                    defer Fd::close(fd)
                    let Ok(mut dst) = Sys::Buffer::alloc<U8>(4, 0) else {{ Sys::exit_immediate(12) }}
                    defer Sys::Buffer::free(dst)
                    let rev_ok = match Fd::poll(ref fd, Fd::POLLIN, 0) {{
                        Ok(_) -> true
                        Err(_) -> false
                    }}
                    let nr_ok = match Fd::read(ref fd, mut dst, 0, 4) {{
                        Ok(nr) -> nr == 4
                        Err(_) -> false
                    }}
                    if rev_ok && nr_ok {{
                        let _ = Result::to_option(Fd::write_stdout(ref dst, 0, 4))
                        0
                    }} else {{
                        2
                    }}
                }}
                Err(_) -> 3
            }}
        }}
    }})
    match res {{
        Ok(v) -> v
        Err(_) -> 4
    }}
}}

fn main() @io -> () {{
    let rc = write_and_read()
    if rc != 0 {{
        let _ = Result::to_option(Fd::write_stdout(bytes"E", 0, 1))
    }}
}}
"#
    );

    // 2a. Verify `--target c --freestanding` rejects `Fd::open`.
    let mut fs_pkg = VirtualPackage::new(Unit::Bin);
    fs_pkg.target = CompileTarget::C;
    fs_pkg.no = NoProfile::NOGC;
    fs_pkg.insert(fs_pkg.entry.clone(), source.as_bytes().to_vec());
    let fs_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: true,
        module_stem: "fd_fs".to_owned(),
    };
    let fs_res = Compiler::default().compile_c(&fs_pkg, &fs_opts);
    assert!(
        fs_res.is_err(),
        "expected freestanding C build to reject Fd::open"
    );

    // 2b. Verify `--target c` hosted executable round-trip.
    let c_bin = dir.path().join("fd_c_bin");
    let c_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "fd_c".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(&fs_pkg, &c_bin, None, &c_opts, None, &[], &[], false)
        .map_err(|diags| format!("C fd build failed: {diags:#?}"))?;
    let c_out = Command::new(&c_bin)
        .output()
        .map_err(|e| format!("failed to run fd_c_bin: {e}"))?;
    assert!(c_out.status.success());
    assert_eq!(String::from_utf8_lossy(&c_out.stdout), "WEI!");

    // 2c. Verify native `--runtime nogc` round-trip.
    let mut native_pkg = VirtualPackage::new(Unit::Bin);
    native_pkg.target = CompileTarget::Native;
    native_pkg.no = NoProfile::NOGC;
    native_pkg.insert(native_pkg.entry.clone(), source.as_bytes().to_vec());
    let nat_bin = dir.path().join("fd_native_nogc_bin");
    Compiler::default()
        .compile_aot(&native_pkg, &nat_bin)
        .map_err(|diags| format!("native nogc fd build failed: {diags:#?}"))?;
    let nat_out = Command::new(&nat_bin)
        .output()
        .map_err(|e| format!("failed to run fd_native_nogc_bin: {e}"))?;
    assert!(
        nat_out.status.success(),
        "nat status={:?} stdout={:?} stderr={:?}",
        nat_out.status,
        String::from_utf8_lossy(&nat_out.stdout),
        String::from_utf8_lossy(&nat_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&nat_out.stdout),
        "WEI!",
        "stderr={:?}",
        String::from_utf8_lossy(&nat_out.stderr)
    );
    Ok(())
}

#[test]
fn cdylib_hot_reload_and_rili_compat_verification() -> Result<(), String> {
    let Some(cc) = lang_driver::c::find_c_compiler(None) else {
        return Ok(());
    };

    // 1. Verify `--unit cdylib` rejects `^mut` shared-mutable parameters across the C ABI boundary.
    let bad_plugin = r#"
pub type Cell = .{ var v |> I32 }
pub ^mut fn bad_export(^mut c: Cell) -> () {
    c.v = 1
}
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Cdylib);
    bad_pkg.target = CompileTarget::C;
    bad_pkg.no = NoProfile::NOGC;
    bad_pkg.insert(bad_pkg.entry.clone(), bad_plugin.as_bytes().to_vec());
    let bad_dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let bad_opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: false,
        module_stem: "bad_plug".to_owned(),
    };
    let bad_res = Compiler::default().compile_c_cdylib(
        &bad_pkg,
        bad_dir.path(),
        None,
        None,
        &bad_opts,
        Some(&cc),
        &[],
        &[],
        false,
    );
    assert!(
        bad_res.is_err(),
        "expected cdylib to reject ^mut export parameter"
    );

    // 2. Build v1 plugin (`--unit cdylib`): emits libpolicy.so + policy.h + policy.rili
    let v1_src = r#"
pub type(sub) nom PolicyState(.{ var step_count |> U32, var bias |> I32 })

pub fn init_state(bias |> I32) -> new PolicyState {
    PolicyState::(.{ var step_count: 0, var bias })
}

pub mut fn eval_policy(mut st: PolicyState, sensor |> 0..=100) @no(gc, panic, abort, diverge) -> I32 {
    let sc = st._.step_count
    if sc >= 0 && sc < 4294967295 {
        st._.step_count = sc + 1
    }
    let out = sensor + st._.bias
    if out >= -2147483648 && out <= 2147483647 { out } else { 0 }
}

pub ref fn steps_taken(ref st: PolicyState) @no(gc, panic, abort, diverge) -> U32 {
    let sc = st._.step_count
    if sc >= 0 && sc <= 4294967295 { sc } else { 0 }
}
"#;

    // 3. Compatible v2 plugin: keeps all v1 exports with compatible proofs (even widens input `0..=200`),
    //    changes implementation (`sensor * 2 + bias`), and adds a new export.
    let v2_src = r#"
pub type(sub) nom PolicyState(.{ var step_count |> U32, var bias |> I32 })

pub fn init_state(bias |> I32) -> new PolicyState {
    PolicyState::(.{ var step_count: 0, var bias })
}

pub mut fn eval_policy(mut st: PolicyState, sensor |> 0..=200) @no(gc, panic, abort, diverge) -> I32 {
    let sc = st._.step_count
    if sc >= 0 && sc < 4294967295 {
        st._.step_count = sc + 1
    }
    let out = sensor * 2 + st._.bias
    if out >= -2147483648 && out <= 2147483647 { out } else { 0 }
}

pub ref fn steps_taken(ref st: PolicyState) @no(gc, panic, abort, diverge) -> U32 {
    let sc = st._.step_count
    if sc >= 0 && sc <= 4294967295 { sc } else { 0 }
}

pub fn v2_marker() @no(gc, panic, abort, diverge) -> I32 {
    2
}
"#;

    // 4. Breaking v3 plugin: narrows `sensor` precondition `0..=100` -> `10..=100` (must fail E0552!).
    let v3_breaking_src = r#"
pub type(sub) nom PolicyState(.{ var step_count |> U32, var bias |> I32 })

pub fn init_state(bias |> I32) -> new PolicyState {
    PolicyState::(.{ var step_count: 0, var bias })
}

pub mut fn eval_policy(mut st: PolicyState, sensor |> 10..=100) @no(gc, panic, abort, diverge) -> I32 {
    st._.step_count = 0
    sensor
}

pub ref fn steps_taken(ref st: PolicyState) @no(gc, panic, abort, diverge) -> U32 {
    let sc = st._.step_count
    if sc >= 0 && sc <= 4294967295 { sc } else { 0 }
}
"#;

    let build_plugin = |src: &str, out_dir: &std::path::Path, stem: &str| {
        let mut pkg = VirtualPackage::new(Unit::Cdylib);
        pkg.target = CompileTarget::C;
        pkg.no = NoProfile::NOGC;
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let opts = CEmitOptions {
            is_executable: false,
            emit_header: true,
            inline_runtime: false,
            freestanding: false,
            module_stem: stem.to_owned(),
        };
        Compiler::default().compile_c_cdylib(
            &pkg,
            out_dir,
            None,
            None,
            &opts,
            Some(&cc),
            &[],
            &[],
            false,
        )
    };

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let v1_dir = dir.path().join("v1");
    let v2_dir = dir.path().join("v2");
    let v3_dir = dir.path().join("v3");

    let art_v1 = build_plugin(v1_src, &v1_dir, "policy")
        .map_err(|d| format!("v1 cdylib build failed: {d:#?}"))?;
    let art_v2 = build_plugin(v2_src, &v2_dir, "policy")
        .map_err(|d| format!("v2 cdylib build failed: {d:#?}"))?;
    let art_v3 = build_plugin(v3_breaking_src, &v3_dir, "policy")
        .map_err(|d| format!("v3 cdylib build failed: {d:#?}"))?;

    let v1_rili = std::fs::read(&art_v1.rili_path).map_err(|e| e.to_string())?;
    let v2_rili = std::fs::read(&art_v2.rili_path).map_err(|e| e.to_string())?;
    let v3_rili = std::fs::read(&art_v3.rili_path).map_err(|e| e.to_string())?;

    // Verify compatible upgrade v1 -> v2 passes!
    lang_driver::verify_rili_compat(&v1_rili, &v2_rili)
        .map_err(|d| format!("expected v1->v2 compat to pass, got: {d:#?}"))?;

    // Verify breaking v1 -> v3 fails with E0552!
    let v3_err = lang_driver::verify_rili_compat(&v1_rili, &v3_rili)
        .expect_err("expected v1->v3 narrowed param proof to fail compat check");
    assert!(
        v3_err
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 on breaking .rili upgrade, got: {v3_err:#?}"
    );

    // 5. Real C11 host harness performing `dlopen` v1 -> call -> `dlclose` -> `dlopen` v2 -> call on same state!
    #[cfg(unix)]
    {
        let host_c = dir.path().join("hot_reload_host.c");
        std::fs::write(
            &host_c,
            r#"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include "policy.h"

typedef RilOpaque_PolicyState (*init_fn)(int32_t);
typedef int32_t (*eval_fn)(RilOpaque_PolicyState *, int64_t);
typedef uint32_t (*steps_fn)(const RilOpaque_PolicyState *);
typedef int32_t (*marker_fn)(void);

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    void *h1 = dlopen(argv[1], RTLD_NOW);
    if (!h1) { fprintf(stderr, "dlopen v1: %s\n", dlerror()); return 3; }
    init_fn init1 = (init_fn)dlsym(h1, "policy_init_state");
    eval_fn eval1 = (eval_fn)dlsym(h1, "policy_eval_policy");
    steps_fn steps1 = (steps_fn)dlsym(h1, "policy_steps_taken");
    if (!init1 || !eval1 || !steps1) return 4;

    RilOpaque_PolicyState st = init1(5);
    int32_t r1 = eval1(&st, 10); /* v1: 10 + 5 = 15, steps = 1 */
    uint32_t s1 = steps1(&st);
    dlclose(h1);

    /* Hot-swap to verified compatible v2 plugin while preserving `st`! */
    void *h2 = dlopen(argv[2], RTLD_NOW);
    if (!h2) { fprintf(stderr, "dlopen v2: %s\n", dlerror()); return 5; }
    eval_fn eval2 = (eval_fn)dlsym(h2, "policy_eval_policy");
    steps_fn steps2 = (steps_fn)dlsym(h2, "policy_steps_taken");
    marker_fn marker2 = (marker_fn)dlsym(h2, "policy_v2_marker");
    if (!eval2 || !steps2 || !marker2) return 6;

    int32_t r2 = eval2(&st, 10); /* v2: 10 * 2 + 5 = 25, steps = 2 */
    uint32_t s2 = steps2(&st);
    int32_t m2 = marker2();
    dlclose(h2);

    printf("%d %u %d %u %d\n", r1, (unsigned)s1, r2, (unsigned)s2, m2);
    return 0;
}
"#,
        )
        .map_err(|e| e.to_string())?;
        let host_bin = dir.path().join("hot_reload_host");
        let build_host = Command::new(&cc)
            .arg("-std=c11")
            .arg("-I")
            .arg(&v1_dir)
            .arg(&host_c)
            .arg("-o")
            .arg(&host_bin)
            .arg("-ldl")
            .output()
            .map_err(|e| format!("failed to build host harness: {e}"))?;
        if !build_host.status.success() {
            return Err(format!(
                "host harness build failed:\n{}",
                String::from_utf8_lossy(&build_host.stderr)
            ));
        }
        let run_host = Command::new(&host_bin)
            .arg(&art_v1.dylib_path)
            .arg(&art_v2.dylib_path)
            .output()
            .map_err(|e| format!("failed to run hot_reload_host: {e}"))?;
        if !run_host.status.success() {
            return Err(format!(
                "hot_reload_host failed: status={:?} stderr={}",
                run_host.status,
                String::from_utf8_lossy(&run_host.stderr)
            ));
        }
        assert_eq!(String::from_utf8_lossy(&run_host.stdout), "15 1 25 2 2\n");
    }
    Ok(())
}

#[test]
fn c_target_flat_sret_escaping_closures_and_eff_fn() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/number_text
use std/sys

type Point = .{ x: int |> U32, y: int |> U32, w: f64 }

eff Lookup {
    fn find(k |> U32) -> ?Point
}

fn make_adder(base |> U32) -> fn(int |> U32) @no(gc) -> U32 {
    \x -> if x <= 100000 && base <= 100000 { base + x } else { 0 }
}

fn pick(flag: bool, a |> U32, b |> U32) -> fn(int |> U32) @no(gc) -> U32 {
    if flag {
        \x -> if x <= 10000 && a <= 10000 { x + a } else { 0 }
    } else {
        \x -> if x <= 1000 && a <= 1000 && b <= 1000 { x * a + b } else { 0 }
    }
}

fn move_pt(p: Point, dx |> U32) -> Point {
    derive p {
        p.x = if p.x <= 10000 && dx <= 10000 { p.x + dx } else { p.x }
    }
}

fn swap_pt(p1: Point, p2: Point, steps |> U8) -> Point {
    loop p1 as a, p2 as b, steps as n {
        if n == 0 {
            a
        } else {
            recur(b, a, n - 1)
        }
    }
}

fn query(k |> U32) @Lookup -> U32 {
    match Lookup::find(k) {
        Some(p) -> {
            let s = p.x + p.y + (if p.w == 2.5 { 1 } else { 0 })
            if in(s, 0..=4294967295) { s } else { 0 }
        }
        None -> 0
    }
}

fn emit_u32(v |> U32) @io -> () {
    let Ok(mut b) = Sys::Buffer::alloc<U8>(32, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b)
    match NumberText::write_u32(mut b, v) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref b, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}

fn main() @io -> () {
    let f = make_adder(10)
    let g = pick(true, 4, 9)
    let h = pick(false, 4, 9)
    let base = .{ x: 2, y: 3, w: 2.5 }
    let moved = move_pt(base, 5)
    let sw = swap_pt(base, moved, 1)
    let q = {
        with Lookup::find = \k -> if k < 50 { Some(.{ x: k, y: 1, w: 2.5 }) } else { None }
        let q1 = query(10)
        let q2 = query(99)
        q1 + q2
    }
    -- Expected: f(3)=13, g(2)=6, h(2)=17, base.x=2, moved.x=7, sw.x=7, q=12 -> 64
    let r1 = f(3)
    let r2 = g(2)
    let r3 = h(2)
    let s1 = r1 + r2 + r3
    let s2 = base.x + moved.x + sw.x
    let total = if in(s1, 0..=100000) && in(s2, 0..=100000) && in(q, 0..=100000) {
        s1 + s2 + q
    } else {
        0
    }
    if in(total, 0..=4294967295) {
        emit_u32(total)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let exe_path = dir
        .path()
        .join(format!("c_flat_closures{}", std::env::consts::EXE_SUFFIX));
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "c_flat_closures".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(&pkg, &exe_path, None, &opts, None, &[], &[], false)
        .map_err(|diags| format!("compile_c_binary failed: {diags:#?}"))?;
    let out = Command::new(&exe_path)
        .output()
        .map_err(|e| format!("failed to run c_flat_closures: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "c_flat_closures failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"64\n");
    Ok(())
}

#[test]
fn c_target_abort_only_ctl_lowers_to_jump_and_lifo_defer() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/number_text
use std/sys

eff Bail {
    fn fail(code |> U8) @ctl -> never
}

fn guard_val(v |> U8) @Bail -> () {
    if v >= 50 {
        Bail::fail(v)
    }
}

mut fn run_case(v |> U8, mut trace: Sys::Buffer<U8>) -> U8 {
    with @ctl Bail::fail = \code -> code
    defer {
        if len(ref trace) >= 1 {
            trace[0] = 33
        }
    }
    guard_val(v)
    v
}

fn emit_u32(v |> U32) @io -> () {
    let Ok(mut b) = Sys::Buffer::alloc<U8>(32, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b)
    match NumberText::write_u32(mut b, v) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref b, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}

fn main() @io -> () {
    let Ok(mut tr) = Sys::Buffer::alloc<U8>(1, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(tr)
    let r = run_case(66, mut tr)
    let t = if len(ref tr) >= 1 { tr[0] } else { 0 }
    -- Expected: 66 + 33 = 99
    let total = r + t
    if in(total, 0..=4294967295) {
        emit_u32(total)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let exe_path = dir
        .path()
        .join(format!("c_abort_ctl{}", std::env::consts::EXE_SUFFIX));
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "c_abort_ctl".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(&pkg, &exe_path, None, &opts, None, &[], &[], false)
        .map_err(|diags| format!("compile_c_binary failed: {diags:#?}"))?;
    let out = Command::new(&exe_path)
        .output()
        .map_err(|e| format!("failed to run c_abort_ctl: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "c_abort_ctl failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"99\n");
    Ok(())
}

#[test]
fn c_target_unboxed_u64_i64_and_bitops_freestanding() -> Result<(), String> {
    let source = r#"
@no(gc, panic, abort, diverge)
use std/bits
use std/endian
use std/sys

pub fn mix64(a |> U64, b |> U64) -> U64 {
    let mut buf: [4]U64 = [0, b, Bits::swap_bytes_u64(a), Bits::rotate_right_u64(b, 13)]
    buf[0] = a
    let s0 = Bits::wrapping_add_u64(buf[0], buf[1])
    let s1 = Bits::wrapping_mul_u64(s0, 0x9E3779B97F4A7C15)
    let c = Bits::count_ones_u64(s1) + Bits::leading_zeros_u64(buf[2]) + Bits::trailing_zeros_u64(buf[3])
    let x = Bits::wrapping_add_u64(macro(bits { integer xor {s1} {buf[2]} }), c)
    let mut raw: [8]U8 = [per 0..8 as _ -> 0]
    Endian::write_u64_be(mut raw, 0, x)
    Endian::read_u64_be(ref raw, 0)
}

pub fn signed64_shift(x |> I64) -> I64 {
    macro(bits { integer shift_right {x} 3 })
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "u64_mod".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("u64_mod C emit failed: {diags:#?}"))?;

    let hdr_path = artifacts
        .header_path
        .as_ref()
        .ok_or_else(|| "missing u64_mod.h".to_owned())?;
    let hdr = std::fs::read_to_string(hdr_path).map_err(|e| e.to_string())?;
    assert!(
        hdr.contains("uint64_t u64_mod_mix64(uint64_t p_a, uint64_t p_b);"),
        "expected unboxed uint64_t prototype in header:\n{hdr}"
    );
    assert!(
        hdr.contains("int64_t u64_mod_signed64_shift(int64_t p_x);"),
        "expected unboxed int64_t prototype in header:\n{hdr}"
    );

    let cc = find_c_compiler(None).ok_or_else(|| "no C compiler found".to_owned())?;
    let obj_path = dir.path().join("u64_mod.o");
    let cc_out = Command::new(&cc)
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-ffreestanding",
            "-c",
        ])
        .arg(&artifacts.c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke {cc}: {e}"))?;
    if !cc_out.status.success() {
        return Err(format!(
            "u64_mod freestanding compile failed:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        ));
    }

    let caller_c = dir.path().join("caller.c");
    std::fs::write(
        &caller_c,
        r#"
#include <inttypes.h>
#include <stdio.h>
#include "u64_mod.h"
int main(void) {
    uint64_t a = UINT64_C(0x8000000076543211);
    uint64_t b = UINT64_C(0x0123456789ABCDEF);
    uint64_t m = u64_mod_mix64(a, b);
    int64_t s = u64_mod_signed64_shift((-INT64_C(9223372036854775807) - 1));
    printf("%" PRIx64 " %" PRId64 "\n", m, s);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let bin_path = dir.path().join("u64_test_bin");
    let link_out = Command::new(&cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(&caller_c)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to link: {e}"))?;
    if !link_out.status.success() {
        return Err(format!(
            "u64 link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        ));
    }
    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run u64_test_bin: {e}"))?;
    assert!(run_out.status.success());

    let a: u64 = 0x8000_0000_7654_3211;
    let b: u64 = 0x0123_4567_89AB_CDEF;
    let s0 = a.wrapping_add(b);
    let s1 = s0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let c = u64::from(s1.count_ones())
        + u64::from(a.swap_bytes().leading_zeros())
        + u64::from(b.rotate_right(13).trailing_zeros());
    let expected_m = (s1 ^ a.swap_bytes()).wrapping_add(c);
    let expected_s = i64::MIN >> 3;
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout),
        format!("{expected_m:x} {expected_s}\n")
    );
    Ok(())
}

#[test]
fn c_target_layout_attrs_offset_of_write_bytes_u64_slices_and_c11_abi_parity() -> Result<(), String>
{
    // 1. Non-power-of-two `Sys::Layout::(.{ align: 3 })` must be rejected by `Pow2Align` with E0323.
    let bad_align_src = r#"
use std/sys

meta[Sys::Layout::(.{ align: 3 })]
pub type nom BadAlign(.{ x |> U32 })

pub fn ok(v: BadAlign) -> U32 { v._.x }
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Lib);
    bad_pkg.target = CompileTarget::C;
    bad_pkg.no = NoProfile::NOGC;
    bad_pkg.insert(bad_pkg.entry.clone(), bad_align_src.as_bytes().to_vec());
    let bad_res = Compiler::default().check(&bad_pkg, lang_session::Stage::Type);
    assert!(
        bad_res
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0364)),
        "expected E0364 for non-power-of-two Layout::(.{{ align: 3 }}), got: {:#?}",
        bad_res.result.diagnostics
    );

    // 2. Full C11 ABI parity for Sys::Layout (c, align: 64, packed),
    //    Meta::offset_of/size_of/align_of, Sys::write_flat zero-padding,
    //    and Sys::Buffer<U64>/Sys::Buffer<I64> zero-copy C slices.
    let source = r#"
@no(gc, panic)
use std/meta
use std/bits
use std/sys

meta[Sys::Layout::(.{ c: true })]
pub type nom CPacket(.{ z_tag |> U8, a_val |> U32, m_crc |> U16 })

meta[Sys::Layout::(.{ c: true, align: 64 })]
pub type nom CacheLine(.{ tag |> U32, count |> U32 })

meta[Sys::Layout::(.{ c: true, packed: true })]
pub type nom WireHdr(.{ magic |> U8, length |> U32, crc |> U16 })

pub fn layout_metrics() -> U32 {
    let s1 = meta(Meta::size_of(<CPacket>))
    let a1 = meta(Meta::align_of(<CPacket>))
    let o1_z = meta(Meta::offset_of(<CPacket>, "z_tag"))
    let o1_a = meta(Meta::offset_of(<CPacket>, "a_val"))
    let o1_m = meta(Meta::offset_of(<CPacket>, "m_crc"))

    let s2 = meta(Meta::size_of(<CacheLine>))
    let a2 = meta(Meta::align_of(<CacheLine>))

    let s3 = meta(Meta::size_of(<WireHdr>))
    let a3 = meta(Meta::align_of(<WireHdr>))
    let o3_m = meta(Meta::offset_of(<WireHdr>, "magic"))
    let o3_l = meta(Meta::offset_of(<WireHdr>, "length"))
    let o3_c = meta(Meta::offset_of(<WireHdr>, "crc"))

    let ok1 = s1 == 12 && a1 == 4 && o1_z == 0 && o1_a == 4 && o1_m == 8
    let ok2 = s2 == 64 && a2 == 64
    let ok3 = s3 == 7 && a3 == 1 && o3_m == 0 && o3_l == 1 && o3_c == 5
    if ok1 && ok2 && ok3 { 1 } else { 0 }
}

pub fn echo_cpacket(p: CPacket) -> CPacket {
    p
}

pub fn echo_cacheline(c: CacheLine) -> CacheLine {
    c
}

pub fn echo_wirehdr(w: WireHdr) -> WireHdr {
    w
}

pub fn verify_write_bytes_zero_padding() -> U32 {
    let mut dst: [16]U8 = [per 0..16 as _ -> 0xAA]
    let pkt = CPacket::(.{ z_tag: 0x5A, a_val: 0x11223344, m_crc: 0xBEEF })
    match Sys::write_flat(pkt, mut dst, 0) {
        Ok(n) -> {
            let hdr_ok = n == 12 && dst[0] == 0x5A
            let pad_ok = dst[1] == 0 && dst[2] == 0 && dst[3] == 0 && dst[10] == 0 && dst[11] == 0
            let val_ok = dst[4] == 0x44 && dst[5] == 0x33 && dst[6] == 0x22 && dst[7] == 0x11
            let crc_ok = dst[8] == 0xEF && dst[9] == 0xBE
            let untouched_ok = dst[12] == 0xAA
            if hdr_ok && pad_ok && val_ok && crc_ok && untouched_ok { 1 } else { 0 }
        }
        Err(_) -> 0
    }
}

pub ref fn sum_u64_slice(ref xs: Sys::Buffer<U64>) -> U64 {
    let n = len(ref xs)
    loop 0..n as i, 0 as acc |> U64 {
        recur(i + 1, Bits::wrapping_add_u64(acc, xs[i]))
    } else {
        acc
    }
}

pub ref fn first_i64_or_zero(ref xs: Sys::Buffer<I64>) -> I64 {
    if len(ref xs) > 0 { xs[0] } else { 0 }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "lay_mod".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("layout C build failed: {diags:#?}"))?;

    let cc = find_c_compiler(None).ok_or_else(|| "no C compiler found".to_owned())?;
    let obj_path = dir.path().join("lay_mod.o");
    let cc_out = Command::new(&cc)
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-ffreestanding",
            "-c",
        ])
        .arg(&artifacts.c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke {cc}: {e}"))?;
    if !cc_out.status.success() {
        return Err(format!(
            "freestanding layout compile failed:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        ));
    }

    let caller_c = dir.path().join("lay_caller.c");
    std::fs::write(
        &caller_c,
        r#"
#include <inttypes.h>
#include <stdalign.h>
#include <stddef.h>
#include <stdio.h>
#include "lay_mod.h"

_Static_assert(sizeof(RilRec_CPacket) == 12, "CPacket size");
_Static_assert(alignof(RilRec_CPacket) == 4, "CPacket align");
_Static_assert(offsetof(RilRec_CPacket, z_tag) == 0, "CPacket.z_tag");
_Static_assert(offsetof(RilRec_CPacket, a_val) == 4, "CPacket.a_val");
_Static_assert(offsetof(RilRec_CPacket, m_crc) == 8, "CPacket.m_crc");

_Static_assert(sizeof(RilRec_CacheLine) == 64, "CacheLine size");
_Static_assert(alignof(RilRec_CacheLine) == 64, "CacheLine align");

_Static_assert(sizeof(RilRec_WireHdr) == 7, "WireHdr size");
_Static_assert(alignof(RilRec_WireHdr) == 1, "WireHdr align");
_Static_assert(offsetof(RilRec_WireHdr, magic) == 0, "WireHdr.magic");
_Static_assert(offsetof(RilRec_WireHdr, length) == 1, "WireHdr.length");
_Static_assert(offsetof(RilRec_WireHdr, crc) == 5, "WireHdr.crc");

int main(void) {
    uint32_t lm = lay_mod_layout_metrics();
    uint32_t wb = lay_mod_verify_write_bytes_zero_padding();
    RilRec_CPacket pkt = { 0x5Au, 0x11223344u, 0xBEEFu };
    RilRec_CPacket pkt2 = lay_mod_echo_cpacket(pkt);
    RilRec_WireHdr hdr = { 0xABu, 0x12345678u, 0xCAFEu };
    RilRec_WireHdr hdr2 = lay_mod_echo_wirehdr(hdr);
    uint64_t u64s[2] = { UINT64_C(0x8000000000000001), UINT64_C(0x0000000000000009) };
    RilSlice_u64 su64 = { u64s, 2 };
    uint64_t sum64 = lay_mod_sum_u64_slice(su64);
    int64_t i64s[1] = { (-INT64_C(9223372036854775807) - 1) };
    RilSlice_i64 si64 = { i64s, 1 };
    int64_t first64 = lay_mod_first_i64_or_zero(si64);
    printf("%u %u %x %x %x %x %x %" PRIx64 " %" PRId64 "\n",
        lm, wb,
        (unsigned)pkt2.z_tag, (unsigned)pkt2.a_val, (unsigned)pkt2.m_crc,
        (unsigned)hdr2.length, (unsigned)hdr2.crc,
        sum64, first64);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let bin_path = dir.path().join("lay_test_bin");
    let link_out = Command::new(&cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(&caller_c)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to link: {e}"))?;
    if !link_out.status.success() {
        return Err(format!(
            "layout link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        ));
    }
    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run lay_test_bin: {e}"))?;
    assert!(
        run_out.status.success(),
        "lay_test_bin exited {:?}: stdout={:?} stderr={:?}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr),
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout),
        "1 1 5a 11223344 beef 12345678 cafe 800000000000000a -9223372036854775808\n"
    );
    Ok(())
}

#[test]
fn c_target_f32_vertex_layout_buffer_math_and_c11_abi_parity() -> Result<(), String> {
    let source = r#"
use std/endian
use std/sys

meta[Sys::Layout::(.{ c: true, align: 16 })]
pub type nom Vertex(.{ pos: [3]f32, pad: f32, uv: [2]f32 })

meta let VERTEX_SIZE: int = Meta::size_of(<Vertex>)
meta let VERTEX_ALIGN: int = Meta::align_of(<Vertex>)
meta let OFF_POS: int = Meta::offset_of(<Vertex>, "pos")
meta let OFF_PAD: int = Meta::offset_of(<Vertex>, "pad")
meta let OFF_UV: int = Meta::offset_of(<Vertex>, "uv")

pub fn verify_vertex_layout() @no(gc, panic, abort, diverge) -> int |> U32 {
    if VERTEX_SIZE == 32 && VERTEX_ALIGN == 16 && OFF_POS == 0 && OFF_PAD == 12 && OFF_UV == 16 {
        1
    } else {
        0
    }
}

pub ref fn sum_f32_slice(ref xs: Sys::Buffer<f32>) @no(gc, panic, abort, diverge) -> f32 {
    let n = len(ref xs)
    let zero: f32 = 0.0
    loop 0..n as i, zero as acc: f32 {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}

pub fn f32_math_and_bits(x: f32) @no(gc, panic, abort, diverge) -> int |> U32 {
    let r = Math::sqrt(x)
    let fl = Float::floor(r + 0.75)
    let bits = Float::to_bits_u32(fl)
    let back = Float::from_bits_u32(bits)
    let mut raw: [4]U8 = [per 0..4 as _ -> 0]
    Endian::write_f32_le(mut raw, 0, back)
    let rt = Endian::read_f32_le(ref raw, 0)
    Float::to_bits_u32(rt)
}

pub fn vertex_bytes_check(v: Vertex) @no(gc, panic) -> int |> U32 {
    let mut dst: [32]U8 = [per 0..32 as _ -> 0xFF]
    match Sys::write_flat(v, mut dst, 0) {
        Ok(n) -> {
            let x0 = Endian::read_f32_le(ref dst, 0)
            let u0 = Endian::read_f32_le(ref dst, 16)
            -- Trailing padding bytes [24..32] must be deterministically zeroed
            if n == 32 && x0 == 1.5 && u0 == 0.25 && dst[24] == 0 && dst[31] == 0 {
                1
            } else {
                0
            }
        }
        Err(_) -> 0
    }
}
"#;

    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "vtx_mod".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("c_target_f32 compile failed: {diags:#?}"))?;

    let obj_path = dir.path().join("vtx_mod.o");
    let cc = find_c_compiler(None).ok_or_else(|| "no C11 compiler found".to_string())?;
    let cc_out = Command::new(&cc)
        .args([
            "-std=c11",
            "-ffreestanding",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-c",
        ])
        .arg(&artifacts.c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke {cc}: {e}"))?;
    if !cc_out.status.success() {
        return Err(format!(
            "freestanding f32 compile failed:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        ));
    }

    let caller_c = dir.path().join("vtx_caller.c");
    std::fs::write(
        &caller_c,
        r#"
#include <stdalign.h>
#include <stddef.h>
#include <stdio.h>
#include "vtx_mod.h"

_Static_assert(sizeof(RilRec_Vertex) == 32, "Vertex size");
_Static_assert(alignof(RilRec_Vertex) == 16, "Vertex align");
_Static_assert(offsetof(RilRec_Vertex, pos) == 0, "Vertex.pos");
_Static_assert(offsetof(RilRec_Vertex, pad) == 12, "Vertex.pad");
_Static_assert(offsetof(RilRec_Vertex, uv) == 16, "Vertex.uv");

int main(void) {
    uint32_t lm = vtx_mod_verify_vertex_layout();
    float arr[3] = { 1.5f, 2.25f, -0.75f };
    RilSlice_f32 sl = { arr, 3 };
    float s = vtx_mod_sum_f32_slice(sl);
    uint32_t bits = vtx_mod_f32_math_and_bits(9.0f);
    RilRec_Vertex v = { { 1.5f, 2.0f, 3.0f }, 0.0f, { 0.25f, 0.75f } };
    uint32_t vb = vtx_mod_vertex_bytes_check(v);
    printf("%u %.2f %08x %u\n", lm, (double)s, bits, vb);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let bin_path = dir.path().join("vtx_test_bin");
    let link_out = Command::new(&cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(&caller_c)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to link: {e}"))?;
    if !link_out.status.success() {
        return Err(format!(
            "f32 link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        ));
    }
    let run_out = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run vtx_test_bin: {e}"))?;
    assert!(
        run_out.status.success(),
        "vtx_test_bin exited {:?}: stdout={:?} stderr={:?}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr),
    );
    // sqrt(9.0) = 3.0, floor(3.75) = 3.0 -> 0x40400000
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout),
        "1 3.00 40400000 1\n"
    );
    Ok(())
}

#[test]
fn c_target_single_linear_defer_auto_disarm_and_no_alloc_lattice() -> Result<(), String> {
    // 1. Verify NoProfile `alloc` implies `gc` and `is_nogc()`.
    let no_alloc = NoProfile::parse_csv("alloc").map_err(|e| e.to_string())?;
    assert!(no_alloc.alloc && no_alloc.gc && no_alloc.is_nogc());

    // 2. Verify `@no(gc)` compiles and runs pure-static single-linear `defer` auto-disarm on C11.
    let source = r#"
@no(gc)
use std/fd
use std/number_text
use std/sys

fn maybe_init(fail: bool) -> !<(), U8> {
    if fail { Err(1) } else { Ok() }
}

fn open_buf(fill |> U8, fail: bool) @io -> !<Sys::Buffer<U8>, U8> {
    let Ok(mut b) = Sys::Buffer::alloc<U8>(4, fill) else { Sys::exit_immediate(12) }
    defer? Sys::Buffer::free(b)
    ^maybe_init(fail)
    b[0] = fill
    Ok(b)
}

fn emit_u32(v |> U32) @io -> () {
    let Ok(mut b) = Sys::Buffer::alloc<U8>(32, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b)
    match NumberText::write_u32(mut b, v) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref b, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}

fn main() @io -> () {
    let a = match open_buf(5, true) {
        Ok(b) -> { Sys::Buffer::free(b); 255 }
        Err(e) -> e
    }
    let c = match open_buf(41, false) {
        Ok(b) -> {
            defer Sys::Buffer::free(b)
            if len(ref b) >= 1 { b[0] } else { 0 }
        }
        Err(_) -> 255
    }
    emit_u32(a + c)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let exe_path = dir
        .path()
        .join(format!("c_linear_disarm{}", std::env::consts::EXE_SUFFIX));
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "c_linear_disarm".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(&pkg, &exe_path, None, &opts, None, &[], &[], false)
        .map_err(|diags| format!("compile_c_binary failed: {diags:#?}"))?;
    let out = Command::new(&exe_path)
        .output()
        .map_err(|e| format!("failed to run c_linear_disarm: {e}"))?;
    assert!(
        out.status.success(),
        "c_linear_disarm failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"42\n");
    Ok(())
}

#[test]
fn c_target_arena_fixed_freestanding_oom_lifo_defer_and_dual_arena() -> Result<(), String> {
    // 1. `--target c --freestanding` compiles `@no(Unbounded)` `Arena::fixed` + `Array::with_capacity`
    //    + cross-frame OOM unwind + LIFO `defer` with `-ffreestanding -nostdlib`.
    let fs_source = r#"
use std/sys

type Log = .{ var a |> U8, var b |> U8, var c |> U8 }

mut fn inner_alloc(n |> U32, mut log: Log) @no(panic, abort, diverge) -> U32 {
    defer { log.b = 2 }
    let mut xs: []U32 = Array::with_capacity(n)
    per 0..n as i {
        Array::push(mut xs, i)
    }
    if len(ref xs) == n && n > 0 { xs[n - 1] } else { 0 }
}

pub fn probe_fixed(n |> U32) @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    let mut backing: [64]U8 = [per 0..64 as _ -> 0]
    let mut log: Log = Log.{ var a: 0, var b: 0, var c: 0 }
    let res: !<U32, Sys::AllocError> = Sys::Arena::fixed(mut backing, \ref _ -> {
        defer { log.c = 3 }
        log.a = 1
        inner_alloc(n, mut log)
    })
    match res {
        Ok(v) -> v
        Err(Sys::AllocError::OutOfMemory) ->
            if log.a == 1 && log.b == 2 && log.c == 3 { 777 } else { 999 }
        Err(_) -> 888
    }
}
"#;
    let mut fs_pkg = VirtualPackage::new(Unit::Lib);
    fs_pkg.target = CompileTarget::C;
    fs_pkg.no = NoProfile::parse_csv("alloc").map_err(|e| e.to_string())?;
    fs_pkg.insert(fs_pkg.entry.clone(), fs_source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let fs_dir = dir.path().join("fs_fixed");
    let fs_opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "fs_fixed".to_owned(),
    };
    let fs_out = Compiler::default()
        .build_c_to_dir(&fs_pkg, &fs_dir, None, &fs_opts)
        .map_err(|diags| format!("freestanding Arena::fixed emit failed: {diags:#?}"))?;
    let fs_obj = fs_dir.join("fs_fixed.o");
    let cc_fs = Command::new("cc")
        .args([
            "-std=c11",
            "-ffreestanding",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-c",
            fs_out.c_path.to_str().unwrap(),
            "-o",
            fs_obj.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("cc freestanding failed: {e}"))?;
    assert!(
        cc_fs.status.success(),
        "freestanding Arena::fixed compile failed:\n{}",
        String::from_utf8_lossy(&cc_fs.stderr)
    );

    // 2. Hosted C11 execution of `Arena::fixed` OOM + LIFO `defer`, `Arena::scoped`, `as ref outer`,
    //    `Arena::in_region`, and `Array::with_capacity`.
    let hosted_source = r#"
@no(panic, abort, diverge)
use std/fd
use std/number_text
use std/sys

type Log = .{ var a |> U8, var b |> U8, var c |> U8 }

mut fn inner_alloc(n |> U32, mut log: Log) -> U32 {
    defer { log.b = 2 }
    let mut xs: []U32 = Array::with_capacity(n)
    per 0..n as i {
        Array::push(mut xs, i)
    }
    if len(ref xs) == n && n > 0 { xs[n - 1] } else { 0 }
}

fn probe_oom() @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    let mut backing: [64]U8 = [per 0..64 as _ -> 0]
    let mut log: Log = Log.{ var a: 0, var b: 0, var c: 0 }
    let res: !<U32, Sys::AllocError> = Sys::Arena::fixed(mut backing, \ref _ -> {
        defer { log.c = 3 }
        log.a = 1
        inner_alloc(64, mut log)
    })
    match res {
        Err(Sys::AllocError::OutOfMemory) ->
            if log.a == 1 && log.b == 2 && log.c == 3 { 100 } else { 1 }
        _ -> 2
    }
}

fn probe_dual() @no(gc) -> !<U32, Sys::AllocError> {
    Sys::Arena::scoped(2048, \ref _ -> {
        let mut keep: []U32 = Array::with_capacity(4)
        let inner_res = Sys::Arena::scoped(512, \ref outer -> {
            let tmp: []U32 = [10, 20, 30]
            per tmp as v {
                Sys::Arena::in_region(ref outer, \-> {
                    let w |> U32 = if v < 1000 { v + 5 } else { 0 }
                    Array::push(mut keep, w)
                })
            }
        })
        let inner_ok = match inner_res {
            Ok(()) -> true
            Err(_) -> false
        }
        if inner_ok && len(ref keep) == 3 {
            let s = keep[0] + keep[1] + keep[2]
            if s <= 1000 { s } else { 0 }
        } else {
            0
        }
    })
}

fn main() @io @no(gc) -> () {
    let a = probe_oom()
    let b = match probe_dual() {
        Ok(v) -> v
        Err(_) -> 0
    }
    -- a=100, b=15+25+35=75 -> 175
    let total = if a <= 500 && b <= 500 { a + b } else { 0 }
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, total) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut hosted_pkg = VirtualPackage::new(Unit::Bin);
    hosted_pkg.target = CompileTarget::C;
    hosted_pkg.no = NoProfile::NOGC;
    hosted_pkg.insert(hosted_pkg.entry.clone(), hosted_source.as_bytes().to_vec());

    let exe_path = dir
        .path()
        .join(format!("c_arena_2b{}", std::env::consts::EXE_SUFFIX));
    let hosted_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "c_arena_2b".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(
            &hosted_pkg,
            &exe_path,
            None,
            &hosted_opts,
            None,
            &[],
            &[],
            false,
        )
        .map_err(|diags| format!("compile_c_binary c_arena_2b failed: {diags:#?}"))?;
    let out = Command::new(&exe_path)
        .output()
        .map_err(|e| format!("run c_arena_2b failed: {e}"))?;
    assert!(
        out.status.success(),
        "c_arena_2b failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"175\n");
    Ok(())
}

#[test]
fn c_target_safe_ffi_owned_handle_cfn_symbol_and_slice_alignment_guard() -> Result<(), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;

    // 1. `use c` using `linear Ffi::OwnedHandle<Tag>` + zero-capture `&no(up)`.
    let ril_src = r#"
@no(gc)
use std/ffi
use std/bits
use std/fd
use std/number_text
use std/sys

type nom CounterTag

ffi(c) Host {
    fn open_counter(init |> U32) @io @no(panic, abort, diverge) -> !<Ffi::OwnedHandle<CounterTag>, Ffi::Fault>
    ref fn read_counter(ref h: Ffi::OwnedHandle<CounterTag>) @io @no(panic, abort, diverge) -> U32
    fn close_counter(h: Ffi::OwnedHandle<CounterTag>) @io @no(panic, abort, diverge) -> ()
    fn apply_pair(a |> U32, b |> U32, f: fn(U32, U32) @no(gc, ctl, panic) &no(up) -> U32) @no(io, gc, ctl, panic) -> U32
}

fn main() @io -> () {
    let total_res: !<U32, Sys::AllocError> = Sys::Arena::scoped(1024, \ref _ -> {
        let cb: fn(U32, U32) @no(gc, ctl, panic) &no(up) -> U32 =
            \a, b -> Bits::wrapping_add_u32(a, b)
        let cfn_val = Host::apply_pair(17, 25, cb)
        let h_val = match Host::open_counter(50) {
            Ok(h) -> {
                defer Host::close_counter(h)
                Host::read_counter(ref h)
            }
            Err(_) -> 0
        }
        let null_err = match Host::open_counter(0) {
            Err(Ffi::Fault::InvalidHandle) -> 8
            Ok(h) -> { Host::close_counter(h); 0 }
            Err(_) -> 0
        }
        -- 42 + 50 + 8 = 100
        Bits::wrapping_add_u32(Bits::wrapping_add_u32(cfn_val, h_val), null_err)
    })
    let total = match total_res {
        Ok(v) -> v
        Err(_) -> 0
    }
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, total) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let ffi_c = r#"
#include "main.decl.h"
#include <stdlib.h>

typedef struct { uint32_t value; } CounterBox;

RilResult_owned_handle host_open_counter(uint32_t init) {
    RilResult_owned_handle r;
    if (init == 0) {
        r.ok = true;
        r.value.raw = (uintptr_t)0;
        r.fault.tag = RIL_FAULT_INVALID_HANDLE;
        r.fault.host_code = 0;
        return r;
    }
    CounterBox *box = (CounterBox *)malloc(sizeof(CounterBox));
    if (!box) {
        r.ok = false;
        r.value.raw = 0;
        r.fault.tag = RIL_FAULT_OUT_OF_MEMORY;
        r.fault.host_code = 0;
        return r;
    }
    box->value = init;
    r.ok = true;
    r.value.raw = (uintptr_t)box;
    r.fault.tag = RIL_FAULT_OUT_OF_RANGE;
    r.fault.host_code = 0;
    return r;
}

uint32_t host_read_counter(RilOwnedHandle h) {
    CounterBox *box = (CounterBox *)h.raw;
    return box ? box->value : 0;
}

void host_close_counter(RilOwnedHandle h) {
    free((void *)h.raw);
}

uint32_t host_apply_pair(uint32_t a, uint32_t b, RilCFn_u32_u32_u32 f) {
    return f(a, b);
}
"#;
    let src_dir = dir.path().join("owned_cfn_src");
    let out_dir = dir.path().join("owned_cfn_out");
    std::fs::create_dir_all(&src_dir).map_err(|e| e.to_string())?;
    let entry_path = src_dir.join("main.ril");
    std::fs::write(&entry_path, ril_src).map_err(|e| e.to_string())?;
    std::fs::write(src_dir.join("main.ffi.c"), ffi_c).map_err(|e| e.to_string())?;

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.entry = entry_path.clone();
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(entry_path, ril_src.as_bytes().to_vec());

    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "c_owned_cfn".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, &out_dir, Some(&src_dir), &opts)
        .map_err(|diags| format!("build_c_to_dir c_owned_cfn failed: {diags:#?}"))?;
    let mut c_files: Vec<&Path> = vec![&artifacts.c_path];
    for f in &artifacts.ffi_c_paths {
        c_files.push(f.as_path());
    }
    let out = strict_compile_and_run(&out_dir, &c_files, "c_owned_cfn")?;
    assert!(
        out.status.success(),
        "c_owned_cfn failed status={:?} stdout={:?} stderr={:?}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"100\n");

    // 2. `--target c --unit lib` with `meta(Ffi::Symbol::("custom_c_sum"))` and misaligned slice guard.
    let lib_src = r#"
@no(gc)
use std/ffi
use std/bits
use std/sys

meta[Ffi::Symbol::("custom_c_sum")]
pub ref fn sum_words(ref xs: []U32) @no(io, panic, abort, diverge) -> !<U32, Ffi::Fault> {
    let n = len(ref xs)
    let s = loop 0..n as i, 0 as acc
    where 0 <= acc && acc <= 0xFFFFFFFF {
        recur(i + 1, Bits::wrapping_add_u32(acc, xs[i]))
    } else {
        acc
    }
    Ok(s)
}
"#;
    let lib_dir = dir.path().join("c_sym_lib");
    let mut lib_pkg = VirtualPackage::new(Unit::Lib);
    lib_pkg.target = CompileTarget::C;
    lib_pkg.no = NoProfile::NOGC;
    lib_pkg.insert(lib_pkg.entry.clone(), lib_src.as_bytes().to_vec());
    let lib_opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: false,
        module_stem: "sym_lib".to_owned(),
    };
    let emitted = Compiler::default()
        .build_c_to_dir(&lib_pkg, &lib_dir, None, &lib_opts)
        .map_err(|diags| format!("sym_lib emit failed: {diags:#?}"))?;
    let hdr = std::fs::read_to_string(emitted.header_path.as_ref().unwrap())
        .map_err(|e| e.to_string())?;
    assert!(hdr.contains("custom_c_sum"), "header:\n{hdr}");

    let driver_c = lib_dir.join("check_align.c");
    std::fs::write(
        &driver_c,
        r#"
#include "sym_lib.h"
#include <stdint.h>
#include <stdio.h>

int main(void) {
    uint32_t aligned[3] = { 10, 20, 30 };
    RilSlice_u32 ok_s = { .ptr = aligned, .len = 3 };
    RilResult_u32 r1 = custom_c_sum(ok_s);

    uint8_t raw[16] = {0};
    RilSlice_u32 mis_s = { .ptr = (const uint32_t*)(raw + 1), .len = 2 };
    RilResult_u32 r2 = custom_c_sum(mis_s);

    RilSlice_u32 null_s = { .ptr = NULL, .len = 1 };
    RilResult_u32 r3 = custom_c_sum(null_s);

    printf("%d:%u:%d:%d\n", r1.ok ? 1 : 0, r1.value, r2.ok ? 1 : 0, r3.ok ? 1 : 0);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let check_bin = lib_dir.join("check_align");
    let cc_out = Command::new("cc")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            lib_dir.to_str().unwrap(),
            emitted.c_path.to_str().unwrap(),
            driver_c.to_str().unwrap(),
            "-lm",
            "-o",
            check_bin.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("cc align test failed: {e}"))?;
    assert!(
        cc_out.status.success(),
        "cc align test failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_out = Command::new(&check_bin)
        .output()
        .map_err(|e| format!("run check_align failed: {e}"))?;
    assert!(run_out.status.success());
    assert_eq!(run_out.stdout, b"1:60:0:0\n");
    Ok(())
}

#[test]
fn c_target_hosted_par_join_split_mut_atomic_mutex_channel_and_freestanding_rules()
-> Result<(), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;

    // 1. Hosted C11 (-std=c11 -Wall -Wextra -Werror -Wpedantic -O2 -lm -lpthread):
    //    real pthread multi-core Parallel::join + Array::split_mut + Atomic + Mutex + Channel.
    let hosted_src = r#"
@no(gc)
use std/parallel
use std/sync
use std/bits
use std/fd
use std/number_text
use std/sys

type Counter = .{ var total |> U32, var hits |> U32 }
type Packet = .{ a |> U32, b |> U32 }

mut fn par_scale(mut xs: [n]U32, factor |> U32) @no(alloc, ctl, block, panic) -> () {
    let m = len(ref xs)
    if m <= 32 {
        loop 0..m as i {
            xs[i] = Bits::wrapping_mul_u32(xs[i], factor)
            recur(i + 1)
        }
    } else {
        let mid = m / 2
        Array::split_mut(mut xs, mid, \mut left, mut right -> {
            let _ = Parallel::join((
                \-> par_scale(mut left, factor),
                \-> par_scale(mut right, factor),
            ))
            ()
        })
    }
}

mut fn par_scale_seq(mut xs: [n]U32, factor |> U32) @no(alloc, ctl, block, panic) -> () {
    let m = len(ref xs)
    if m <= 32 {
        loop 0..m as i {
            xs[i] = Bits::wrapping_mul_u32(xs[i], factor)
            recur(i + 1)
        }
    } else {
        let mid = m / 2
        Array::split_mut(mut xs, mid, \mut left, mut right -> {
            let _ = Parallel::join((
                \-> par_scale_seq(mut left, factor),
                \-> par_scale_seq(mut right, factor),
            ))
            ()
        })
    }
}

ref fn sum_seq(ref xs: [n]U32) @no(alloc, panic, abort, diverge) -> U32 {
    let m = len(ref xs)
    loop 0..m as i, 0 as acc
    where 0 <= acc && acc <= 0xFFFFFFFF {
        recur(i + 1, Bits::wrapping_add_u32(acc, xs[i]))
    } else {
        acc
    }
}

ref fn bump_atomic(ref a: Sys::Atomic<U64>, n |> U32) @Sync @no(alloc, ctl, block, panic, abort, diverge) -> () {
    loop 0..n as i {
        let _ = Sys::Atomic::fetch_add(ref a, 1)
        recur(i + 1)
    }
}

ref fn bump_mutex(ref m: Sync::Mutex<Counter>, n |> U32) @Sync @no(alloc, ctl, block, panic, abort, diverge) -> () {
    loop 0..n as i {
        Sync::Mutex::lock(ref m, \mut c -> {
            c.total = Bits::wrapping_add_u32(c.total, 2)
            c.hits = Bits::wrapping_add_u32(c.hits, 1)
            ()
        })
        recur(i + 1)
    }
}

fn write_u64_line(v |> U64) @io @no(alloc, panic, abort, diverge) -> () {
    let mut line: [32]U8 = [per 0..32 as _ -> 0]
    match NumberText::write_u64(mut line, v) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref line, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}

fn main() @io @no(gc) -> () {
    let mut arr: [128]U32 = [per 0..128 as i -> i + 1]
    par_scale(mut arr, 3)
    let arr_sum = loop 0..128 as i, 0 as acc
    where 0 <= acc && acc <= 0xFFFFFFFF {
        recur(i + 1, Bits::wrapping_add_u32(acc, arr[i]))
    } else {
        acc
    }

    with Sync::host()

    let atomic_total = Sys::Atomic::scoped<U64, U64>(0, \ref a -> {
        let _ = Parallel::join((
            \-> Parallel::join((\-> bump_atomic(ref a, 4000), \-> bump_atomic(ref a, 4000))),
            \-> Parallel::join((\-> bump_atomic(ref a, 4000), \-> bump_atomic(ref a, 4000))),
        ))
        match Sys::Atomic::compare_exchange(ref a, 16000, 16007) {
            Ok(_) -> Sys::Atomic::load(ref a)
            Err(_) -> 0
        }
    })

    let mutex_total = match Sync::Mutex::scoped<Counter, U32>(Counter.{ var total: 0, var hits: 0 }, \ref m -> {
        let _ = Parallel::join((
            \-> bump_mutex(ref m, 2000),
            \-> bump_mutex(ref m, 2000),
        ))
        let snap = Sync::Mutex::get(ref m)
        if snap.hits == 4000 { snap.total } else { 0 }
    }) {
        Ok(v) -> v
        Err(_) -> 0
    }

    let chan_total = match Sync::Channel::create<Packet>(4) {
        Ok((tx, rx)) -> {
            defer Sync::Channel::close_receiver(rx)
            match Sync::Channel::try_send(tx, Packet.{ a: 11, b: 22 }) { Ok(()) -> (); Err(_) -> () }
            match Sync::Channel::try_send(tx, Packet.{ a: 33, b: 44 }) { Ok(()) -> (); Err(_) -> () }
            Sync::Channel::close_sender(tx)
            let s1 = match Sync::Channel::receive(ref rx) {
                Ok(p) -> Bits::wrapping_add_u32(p.a, p.b)
                Err(_) -> 0
            }
            let s2 = match Sync::Channel::receive(ref rx) {
                Ok(p) -> Bits::wrapping_add_u32(p.a, p.b)
                Err(_) -> 0
            }
            Bits::wrapping_add_u32(s1, s2)
        }
        Err(_) -> 0
    }

    let Ok(mut sbuf) = Sys::Buffer::alloc<U32>(128, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(sbuf)
    loop 0..128 as i {
        sbuf[i] = i + 1
        recur(i + 1)
    }
    par_scale_seq(mut sbuf, 3)
    let sbuf_sum = sum_seq(ref sbuf)

    let five = Sys::Atomic::scoped<U64, U64>(0, \ref a -> {
        let _ = Parallel::join((
            \-> bump_atomic(ref a, 1),
            \-> bump_atomic(ref a, 2),
            \-> bump_atomic(ref a, 4),
            \-> bump_atomic(ref a, 8),
            \-> bump_atomic(ref a, 16),
        ))
        Sys::Atomic::load(ref a)
    })
    write_u64_line(five)
    write_u64_line(arr_sum)
    write_u64_line(atomic_total)
    write_u64_line(mutex_total)
    write_u64_line(chan_total)
    write_u64_line(sbuf_sum)
}
"#;
    let out_dir = dir.path().join("hosted_par");
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), hosted_src.as_bytes().to_vec());
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "hosted_par".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, &out_dir, None, &opts)
        .map_err(|diags| format!("hosted_par emit failed: {diags:#?}"))?;
    let out = strict_compile_and_run(&out_dir, &[artifacts.c_path.as_path()], "hosted_par")?;
    assert!(
        out.status.success(),
        "hosted_par failed status={:?} stdout={:?} stderr={:?}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    // sum(3*(1..=128)) = 3 * 128 * 129 / 2 = 24768
    assert_eq!(out.stdout, b"31\n24768\n16007\n8000\n110\n24768\n");

    // 2. Freestanding C11 (-ffreestanding -DRIL_FREESTANDING):
    //    `Atomic::scoped`, `Array::split_mut`, and sequential `Parallel::join` MUST compile cleanly!
    let fs_ok_src = r#"
@no(alloc)
use std/bits
use std/core::Sync
use std/parallel
use std/sys

pub fn slots(seed: U32) @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    let parts: [3]U32 = [\-> seed, \-> 3, \-> 5] |> Parallel::join
    let pair: .{ z: U32, a: U32 } = .{ z: \-> 7, a: \-> seed } |> Parallel::join
    let x = Bits::wrapping_sub_u32(parts[0], parts[1])
    let y = Bits::wrapping_sub_u32(pair.a, pair.z)
    Bits::wrapping_add_u32(Bits::wrapping_add_u32(x, y), parts[2])
}

pub fn freestanding_par_atomic(seed |> U64) @Sync @no(alloc, ctl, block, panic, abort, diverge) -> U64 {
    let mut arr: [16]U32 = [per 0..16 as i -> i]
    Array::split_mut(mut arr, 8, \mut left, mut right -> {
        let _ = Parallel::join((
            \-> { if len(ref left) > 0 { left[0] = 10 }; () },
            \-> { if len(ref right) > 0 { right[0] = 20 }; () },
        ))
        ()
    })
    Sys::Atomic::scoped<U64, U64>(seed, \ref a -> {
        let slots: [3]U64 = Parallel::join([\-> 1, \-> 2, \-> 5])
        let _ = Sys::Atomic::fetch_add(ref a, slots[2])
        Sys::Atomic::fence(order: Sys::Atomic::Order::SeqCst)
        Sys::Atomic::load(ref a)
    })
}
"#;
    let fs_dir = dir.path().join("fs_par");
    let mut fs_pkg = VirtualPackage::new(Unit::Lib);
    fs_pkg.target = CompileTarget::C;
    fs_pkg.no = NoProfile::NOALLOC;
    fs_pkg.insert(fs_pkg.entry.clone(), fs_ok_src.as_bytes().to_vec());
    let fs_opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "fs_par".to_owned(),
    };
    let fs_artifacts = Compiler::default()
        .build_c_to_dir(&fs_pkg, &fs_dir, None, &fs_opts)
        .map_err(|diags| format!("freestanding par/atomic emit failed: {diags:#?}"))?;
    let cc = find_c_compiler(None).ok_or("no C11 compiler found")?;
    let fs_obj = fs_dir.join("fs_par.o");
    let cc_out = Command::new(&cc)
        .args([
            "-std=c11",
            "-ffreestanding",
            "-DRIL_FREESTANDING",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-O2",
            "-c",
            "-I",
            fs_dir.to_str().unwrap(),
            fs_artifacts.c_path.to_str().unwrap(),
            "-o",
            fs_obj.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("spawn {cc}: {e}"))?;
    assert!(
        cc_out.status.success(),
        "freestanding par/atomic compile failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    // Link the freestanding object to a host harness. The generated
    // library still uses the serial fork and no hosted runtime services.
    let harness = fs_dir.join("probe.c");
    fs::write(
        &harness,
        r#"#include "fs_par.h"
int main(void) {
    const uint32_t inputs[] = {0u, 3u, 42u, UINT32_MAX / 2u, UINT32_MAX};
    for (size_t i = 0; i < sizeof(inputs) / sizeof(inputs[0]); ++i) {
        uint32_t seed = inputs[i];
        if (fs_par_slots(seed) != (uint32_t)(2u * seed - 5u)) return 1;
    }
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let out = strict_compile_and_run(&fs_dir, &[&harness, &fs_obj], "freestanding_slots")?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let dynamic = r#"
@no(gc)
use std/parallel
pub fn run(jobs: []fn() @no(ctl, block) &detach -> int) -> new []int {
    Parallel::join(jobs)
}
"#;
    let mut dynamic_pkg = VirtualPackage::new(Unit::Lib);
    dynamic_pkg.target = CompileTarget::C;
    dynamic_pkg.no = NoProfile::NOGC;
    dynamic_pkg.insert(dynamic_pkg.entry.clone(), dynamic.as_bytes().to_vec());
    let Err(diags) = Compiler::default().compile_c(&dynamic_pkg, &fs_opts) else {
        return Err("dynamic joins need managed storage".into());
    };
    assert!(
        diags.iter().any(|d| d.code == Some(Code::E0628)),
        "{diags:#?}"
    );

    // 3. Freestanding C11 MUST statically reject `Mutex` and `Channel`.
    for bad_src in [
        r#"
@no(gc)
use std/sync
pub fn bad_mutex() @Sync @no(gc) -> int {
    match Sync::Mutex::create(1) {
        Ok(m) -> {
            defer Sync::Mutex::free(m)
            1
        }
        Err(_) -> 0
    }
}
"#,
        r#"
@no(gc)
use std/sync
pub fn bad_chan() @no(gc) -> int {
    match Sync::Channel::create<int>(2) {
        Ok((_tx, rx)) -> {
            defer Sync::Channel::close_receiver(rx)
            1
        }
        Err(_) -> 0
    }
}
"#,
    ] {
        let mut bad_pkg = VirtualPackage::new(Unit::Lib);
        bad_pkg.target = CompileTarget::C;
        bad_pkg.no = NoProfile::NOGC;
        bad_pkg.insert(bad_pkg.entry.clone(), bad_src.as_bytes().to_vec());
        let res = Compiler::default().compile_c(&bad_pkg, &fs_opts);
        assert!(
            res.is_err(),
            "freestanding C11 must statically reject OS-dependent Mutex/Channel:\n{bad_src}"
        );
    }
    Ok(())
}

#[test]
fn c_target_ring_host_zero_copy_file_io_and_no_gc_rejects_conc_and_shared_cell()
-> Result<(), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let test_file = dir.path().join("ring_c.bin");
    let path_bytes = test_file.to_string_lossy().as_bytes().to_vec();
    let mut fill_path = String::new();
    for (i, &b) in path_bytes.iter().enumerate() {
        fill_path.push_str(&format!("    path[{i}] = {b}\n"));
    }
    let path_len = path_bytes.len();
    let source = format!(
        r#"
@no(gc)

use std/async_io
use std/async_io::(Host, Ring)
use std/fd
use std/sys

fn make_path() @io -> Sys::Buffer<U8> {{
    let Ok(mut path) = Sys::Buffer::alloc<U8>({path_len}, 0) else {{ Sys::exit_immediate(12) }}
{fill_path}
    path
}}

fn run_ring() @io -> I32 {{
    let flags = meta (Fd::O_RDWR + Fd::O_CREAT + Fd::O_TRUNC)
    let w_ok = {{
        with AsyncIo::host()
        let path = make_path()
        defer Sys::Buffer::free(path)
        match Fd::open(ref path, flags, 420) {{
            Ok(fd) -> {{
                defer Fd::close(fd)
                let Ok(mut wbuf) = Sys::Buffer::alloc<U8>(5, 0) else {{ Sys::exit_immediate(12) }}
                wbuf[0] = 82
                wbuf[1] = 73
                wbuf[2] = 78
                wbuf[3] = 71
                wbuf[4] = 33
                let op = match Ring<Host>::submit_write(ref fd, wbuf) {{
                    Ok(pending) -> pending
                    Err(.{{ buffer, .. }}) -> {{
                        Sys::Buffer::free(buffer)
                        return 4
                    }}
                }}
                defer? Ring<Host>::cancel(op)
                Ring<Host>::wait(ref op)
                match Ring<Host>::finish(op) {{
                    Ok(.{{ count: n, buffer: buf }}) -> {{
                        defer Sys::Buffer::free(buf)
                        if n == 5 {{ 1 }} else {{ 0 }}
                    }}
                    Err(.{{ buffer: buf, .. }}) -> {{
                        Sys::Buffer::free(buf)
                        0
                    }}
                }}
            }}
            Err(_) -> 0
        }}
    }}
    if w_ok != 1 {{
        return 1
    }}
    with AsyncIo::host()
    let path = make_path()
    defer Sys::Buffer::free(path)
    match Fd::open(ref path, Fd::O_RDONLY, 0) {{
        Ok(fd) -> {{
            defer Fd::close(fd)
            let Ok(rbuf) = Sys::Buffer::alloc<U8>(5, 0) else {{ Sys::exit_immediate(12) }}
            let op = match Ring<Host>::submit_read(ref fd, rbuf) {{
                Ok(pending) -> pending
                Err(.{{ buffer, .. }}) -> {{
                    Sys::Buffer::free(buffer)
                    return 4
                }}
            }}
            defer? Ring<Host>::cancel(op)
            Ring<Host>::wait(ref op)
            match Ring<Host>::finish(op) {{
                Ok(.{{ count: n, buffer: buf }}) -> {{
                    defer Sys::Buffer::free(buf)
                    if n == 5 {{
                        let _ = Result::to_option(Fd::write_stdout(ref buf, 0, 5))
                        0
                    }} else {{
                        2
                    }}
                }}
                Err(.{{ buffer: buf, .. }}) -> {{
                    Sys::Buffer::free(buf)
                    3
                }}
            }}
        }}
        Err(_) -> 4
    }}
}}

fn main() @io -> () {{
    let rc = run_ring()
    if rc != 0 {{
        let _ = Result::to_option(Fd::write_stdout(bytes"E", 0, 1))
    }}
}}
"#
    );

    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let c_bin = dir.path().join("ring_c_bin");
    let c_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "ring_c".to_owned(),
    };
    Compiler::default()
        .compile_c_binary(&pkg, &c_bin, None, &c_opts, None, &[], &[], false)
        .map_err(|diags| format!("C Aio build failed: {diags:#?}"))?;
    let c_out = Command::new(&c_bin)
        .output()
        .map_err(|e| format!("failed to run ring_c_bin: {e}"))?;
    assert!(
        c_out.status.success(),
        "ring_c_bin failed: stderr={}",
        String::from_utf8_lossy(&c_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&c_out.stdout), "RING!");

    // The C11 backend excludes managed cells and task scheduling (E0628).
    for bad_src in [
        r#"
@no(gc)
use std/sync
fn main() -> () {
    let _ = Sync::SharedCell::create(1)
}
"#,
        r#"
@no(gc)
use std/task
fn main() -> () {
    Task::simulate(1, 0, \-> { let _ = Task::join((\-> 1, \-> 2, \-> 3)) })
}
"#,
        r#"
@no(gc)
use std/task
fn main() @io -> () {
    Task::host(\-> {
        with Task::scope() as mut s
        let t = Task::spawn(mut s, \-> 1)
        let _ = Task::await(t)
    })
}
"#,
    ] {
        let mut bad_pkg = VirtualPackage::new(Unit::Bin);
        bad_pkg.target = CompileTarget::C;
        bad_pkg.no = NoProfile::NOGC;
        bad_pkg.insert(bad_pkg.entry.clone(), bad_src.as_bytes().to_vec());
        let res = Compiler::default().check(&bad_pkg, lang_session::Stage::Access);
        assert!(
            res.result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
            "expected E0628 on --target c for:\n{bad_src}\ngot: {:#?}",
            res.result.diagnostics
        );
    }
    Ok(())
}

#[test]
fn c_runtime_header_tree_shaking_compile_matrix() -> Result<(), String> {
    let cc = find_c_compiler(None).ok_or("no C11 compiler found (cc/gcc/clang)")?;
    let work_dir =
        std::env::temp_dir().join(format!("ril_c_tree_shake_matrix_{}", std::process::id()));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).map_err(|e| format!("mkdir: {e}"))?;

    let mut cases: Vec<(&str, lang_mir::RuntimeFeatures)> = vec![
        ("CORE", lang_mir::RuntimeFeatures::CORE),
        (
            "ARENA_AND_COLLECTIONS",
            lang_mir::RuntimeFeatures::ARENA | lang_mir::RuntimeFeatures::COLLECTIONS,
        ),
        ("ALL", lang_mir::RuntimeFeatures::ALL),
    ];
    for &(name, feat) in lang_mir::RuntimeFeatures::ALL_NAMED {
        cases.push((name, feat));
    }

    for (name, feat) in cases {
        let header = lang_cgen_c::slice_runtime_header(feat);
        let c_file = work_dir.join(format!("matrix_{name}.c"));
        let src = format!(
            "{header}\nint ril_matrix_probe_{name}(void) {{ RilCoreRuntime rt; ril_core_rt_init(&rt); ril_core_rt_destroy(&rt); return 0; }}\n"
        );
        fs::write(&c_file, &src).map_err(|e| format!("write {name}: {e}"))?;

        for freestanding in [false, true] {
            let mut cmd = Command::new(&cc);
            cmd.arg("-std=c11")
                .arg("-Wall")
                .arg("-Wextra")
                .arg("-Werror")
                .arg("-Wpedantic")
                .arg("-fsyntax-only");
            if freestanding {
                cmd.arg("-DRIL_FREESTANDING=1");
            }
            cmd.arg(&c_file);
            let out = cmd.output().map_err(|e| format!("spawn {cc}: {e}"))?;
            assert!(
                out.status.success(),
                "C11 syntax check failed for feature `{name}` (freestanding={freestanding}):\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    // Also verify full assembled header remains valid C11 (used by native export shims).
    let raw_file = work_dir.join("matrix_RAW.c");
    let raw_src = format!(
        "{}\nint ril_matrix_probe_raw(void) {{ return 0; }}\n",
        lang_cgen_c::full_runtime_header()
    );
    fs::write(&raw_file, &raw_src).map_err(|e| format!("write RAW: {e}"))?;
    let out = Command::new(&cc)
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-fsyntax-only",
        ])
        .arg(&raw_file)
        .output()
        .map_err(|e| format!("spawn {cc}: {e}"))?;
    assert!(
        out.status.success(),
        "full runtime header failed strict C11 check:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let _ = fs::remove_dir_all(&work_dir);
    Ok(())
}

#[test]
fn c_minimal_arithmetic_tree_shakes_runtime_header() -> Result<(), String> {
    let source = r#"
fn add(a |> U16, b |> U16) -> I32 {
    a + b
}

fn main() -> () {
    let x = add(20, 22)
    let _ = x
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let c_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "min_arith".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &c_opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:#?}"))?;
    let rt_path = artifacts
        .runtime_header_path
        .as_ref()
        .ok_or("missing standalone runtime header")?;
    let rt_h = fs::read_to_string(rt_path).map_err(|e| format!("read header: {e}"))?;
    let full_len = lang_cgen_c::full_runtime_header().len();
    let sliced_len = rt_h.len();
    assert!(
        sliced_len * 100 < full_len * 30,
        "expected sliced C11 runtime header ({sliced_len} bytes) to be <30% of full ({full_len} bytes)"
    );
    for forbidden in [
        "ril_sys_buf_alloc",
        "ril_arena_scope_enter",
        "ril_aio_submit_read",
        "ril_par_join",
        "ril_array_sort",
        "#include <pthread.h>",
        "#include <math.h>",
        "#include <stdatomic.h>",
    ] {
        assert!(
            !rt_h.contains(forbidden),
            "minimal arithmetic C11 header should not contain `{forbidden}`"
        );
    }

    let run = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "min_arith")?;
    assert!(run.status.success(), "min_arith exited non-zero");
    Ok(())
}

#[test]
fn c_target_sys_io_set_nonblocking_and_poll_fds() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/sys

fn main() @io -> () {
    let fd = match Fd::open(bytes"/dev/null", Fd::O_RDWR, 0) {
        Ok(f) -> f
        Err(_) -> {
            Sys::exit_immediate(2)
        }
    }
    defer Fd::close(fd)
    match Fd::set_nonblocking(ref fd, true) {
        Ok(()) -> ()
        Err(_) -> {
            Sys::exit_immediate(3)
        }
    }
    let Ok(mut arena) = Sys::Arena::create(4096) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    let ok = match Sys::Arena::frame(mut arena, \ref _ -> {
        let mut fds: []Fd::PollFd = [
            Fd::PollFd.{
                fd: Fd::raw(ref fd),
                events: macro(bits { integer or {Fd::POLLIN} {Fd::POLLOUT} }),
                var revents: 0,
            },
        ]
        let ready = match Fd::poll_many(mut fds, 100) {
            Ok(n) -> n
            Err(_) -> -1
        }
        let revents: int |> I32 = if len(ref fds) > 0 {
            fds[0].revents
        } else {
            0
        }
        ready == 1 && revents >= 0 && macro(bits { integer and {revents} {Fd::POLLOUT} }) != 0
    }) {
        Ok(b) -> b
        Err(_) -> false
    }
    if !ok {
        Sys::exit_immediate(5)
    }
    let _ = Result::to_option(Fd::write_stdout(bytes"POLL_MANY_OK\n", 0, 13))
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let c_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "poll_many_c".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &c_opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:#?}"))?;
    let run = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "poll_many_c")?;
    assert!(
        run.status.success(),
        "poll_many_c failed: status={:?} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(run.stdout, b"POLL_MANY_OK\n");
    Ok(())
}

#[test]
fn c_target_sys_io_sync_mmap_ioctl_bytes_and_random_fill() -> Result<(), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let backing_path = dir.path().join("mmap_c.bin");
    std::fs::write(&backing_path, b"ABCDEFGH12345678").map_err(|e| e.to_string())?;
    let path_str = backing_path.to_string_lossy().replace('\\', "/");

    let source = format!(
        r#"
@no(gc)

use std/endian
use std/random
use std/fd
use std/sys

fn main() @io -> () {{
    let fd = match Fd::open(bytes"{path_str}", Fd::O_RDWR, 0) {{
        Ok(f) -> f
        Err(_) -> Sys::exit_immediate(2)
    }}
    defer Fd::close(fd)
    match Fd::sync_all(ref fd) {{
        Ok() -> ()
        Err(_) -> Sys::exit_immediate(3)
    }}
    match Fd::sync_data(ref fd) {{
        Ok() -> ()
        Err(_) -> Sys::exit_immediate(4)
    }}
    -- Structured-buffer `ioctl_bytes` (`FIONREAD = 0x541B` on 16-byte regular file).
    let mut fionread_buf: [4]U8 = [0, 0, 0, 0]
    match Fd::ioctl_bytes(ref fd, 0x541B, mut fionread_buf) {{
        Ok(_) -> {{
            if len(ref fionread_buf) != 4 || Endian::read_u32_le(ref fionread_buf, 0) != 16 {{
                Sys::exit_immediate(16)
            }}
        }}
        Err(_) -> Sys::exit_immediate(17)
    }}
    -- Read-only mapping must reject `mmap_write_from` with PermissionDenied.
    {{
        let Ok(mut ro) = Sys::Mmap::map(ref fd, 0, 16, writable: false) else {{
            Sys::exit_immediate(5)
        }}
        defer Sys::Mmap::unmap(ro)
        if Sys::Mmap::len(ref ro) != 16 {{
            Sys::exit_immediate(6)
        }}
        match Sys::Mmap::write_from(mut ro, 0, bytes"ZZ", 2) {{
            Err(Fd::Error::PermissionDenied) -> ()
            _ -> Sys::exit_immediate(7)
        }}
    }}
    -- Writable mapping updates file in place.
    {{
        let Ok(mut rw) = Sys::Mmap::map(ref fd, 0, 16, writable: true) else {{
            Sys::exit_immediate(8)
        }}
        defer Sys::Mmap::unmap(rw)
        match Sys::Mmap::write_from(mut rw, 0, bytes"WXYZ", 4) {{
            Ok(n) -> if n != 4 {{ Sys::exit_immediate(9) }}
            Err(_) -> Sys::exit_immediate(10)
        }}
        let Ok(mut dst) = Sys::Buffer::alloc<U8>(8, 0) else {{ Sys::exit_immediate(12) }}
        defer Sys::Buffer::free(dst)
        match Sys::Mmap::read_into(ref rw, 0, mut dst, 8) {{
            Ok(n) -> if n != 8 {{ Sys::exit_immediate(11) }}
            Err(_) -> Sys::exit_immediate(12)
        }}
        if len(ref dst) != 8 || dst[0] != 87 || dst[3] != 90 || dst[4] != 69 {{
            Sys::exit_immediate(13)
        }}
    }}
    -- Host CSPRNG fill under `@no(gc)` (zero heap/GC allocation).
    let mut rnd: [16]U8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    match Random::fill(mut rnd) {{
        Ok() -> ()
        Err(_) -> Sys::exit_immediate(14)
    }}
    var nz = false
    if len(ref rnd) == 16 {{
        per 0..16 as i {{
            if rnd[i] != 0 {{
                nz = true
            }}
        }}
    }}
    if !nz {{
        Sys::exit_immediate(15)
    }}
    let _ = Result::to_option(Fd::write_stdout(bytes"B2_C11_OK\n", 0, 10))
}}
"#
    );

    // 1. Verify `--target c --freestanding` rejects `Random::fill`.
    let fs_rand_src = r#"
@no(gc)
use std/random
use std/sys
fn main() @io -> () {
    let mut buf: [8]U8 = [0, 0, 0, 0, 0, 0, 0, 0]
    match Random::fill(mut buf) {
        Ok() -> ()
        Err(_) -> ()
    }
}
"#;
    let mut fs_pkg = VirtualPackage::new(Unit::Bin);
    fs_pkg.target = CompileTarget::C;
    fs_pkg.no = NoProfile::NOGC;
    fs_pkg.insert(fs_pkg.entry.clone(), fs_rand_src.as_bytes().to_vec());
    let fs_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: true,
        module_stem: "rand_fs".to_owned(),
    };
    assert!(
        Compiler::default().compile_c(&fs_pkg, &fs_opts).is_err(),
        "expected --freestanding to reject Random::fill"
    );

    // 2. Compile & run hosted C11 `@no(gc)` executable with strict `-std=c11 -Wall -Wextra -Werror -Wpedantic`.
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let c_opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "b2_c11".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &c_opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:#?}"))?;
    let run = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "b2_c11")?;
    assert!(
        run.status.success(),
        "b2_c11 failed: status={:?} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(run.stdout, b"B2_C11_OK\n");
    let final_bytes = std::fs::read(&backing_path).map_err(|e| e.to_string())?;
    assert_eq!(&final_bytes, b"WXYZEFGH12345678");
    Ok(())
}

#[test]
fn c_target_mcu_atomics_mmio_bss_statics_interrupts_and_narrow_32bit() -> Result<(), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let fw_src = r#"
@no(alloc)
use std/core::Sync
use std/bits
use std/sys

type Cfg = .{ var kp: int |> I32, var kd: int |> I32 }

let tick_cnt = Sys::Atomic::static_cell<U32>(0)
let flag_u8 = Sys::Atomic::static_cell<U8>(254)
let delta_i32 = Sys::Atomic::static_cell<I32>(-10)
let cfg_cell = Sys::Static::critical_cell<Cfg>(Cfg.{ var kp: 10, var kd: 3 })
let bias_cell = Sys::Static::critical_cell<I32>(-5)
let uart_rx = Sys::Static::IrqRing::create_u8(4)

meta[Sys::Interrupt::("TIM2_IRQHandler")]
fn tim2_isr() @Sync @no(alloc, ctl, block, panic, abort, diverge) -> () {
    let _ = Sys::Atomic::fetch_add(ref tick_cnt, 1)
    let _ = Sys::Atomic::fetch_add(ref flag_u8, 3)
    let _ = Sys::Atomic::fetch_add(ref delta_i32, 3)
    Sys::Static::lock(cfg_cell, \mut c -> {
        if c.kp < 1000 {
            c.kp = c.kp + 5
        }
        -- Nested critical section inside `lock` exercises reentrant IRQ masking.
        let _ = Sys::Static::IrqRing::push(uart_rx, 0x5A)
        ()
    })
}

pub fn read_mmio_demo(base |> U64 |> Sys::Mmio::Aligned<U32>) @io @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    if base > 0xFFFFFFFFFFFFFFF0 {
        return 0
    }
    Sys::Mmio::write<U32>(base, 0x11223344)
    Sys::Mmio::write<U16>(base + 4, 0x5566)
    Sys::Mmio::write<U8>(base + 6, 0x77)
    let a = Sys::Mmio::read<U32>(base)
    let b = Sys::Mmio::read<U16>(base + 4)
    let c = Sys::Mmio::read<U8>(base + 6)
    Bits::wrapping_add_u32(Bits::wrapping_add_u32(a, b), c)
}

pub fn check_aligned_guard(addr |> U64) @io @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    let v1 = if macro(bits { integer and {addr} 3 }) == 0 {
        Sys::Mmio::read<U32>(addr)
    } else {
        0
    }
    let v2 = if (addr % 4) == 0 {
        Sys::Mmio::read<U32>(addr)
    } else {
        0
    }
    if v1 == v2 { v1 } else { 0 }
}

pub fn narrow_pid_step(err |> -1000..=1000, prev |> -1000..=1000, acc |> U32) @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    let d = err - prev
    let neg_e = -err
    let p = err * 3 + d * 2 + neg_e
    let adj = if p >= 0 { p } else { -p }
    let w1 = Bits::wrapping_add_u32(acc, adj)
    let w2 = Bits::rotate_left_u32(w1, 4)
    let bsw = Bits::swap_bytes_u32(w2)
    let bits = Bits::leading_zeros_u32(bsw) + Bits::count_ones_u32(bsw)
    Bits::wrapping_add_u32(bsw, bits)
}

pub fn run_mcu_checks() @Sync @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    -- Verify TIM2_IRQHandler updates on `.bss` statics.
    let ticks = Sys::Atomic::load(ref tick_cnt)
    let wrapped_u8 = Sys::Atomic::load(ref flag_u8)
    let signed_i32 = Sys::Atomic::load(ref delta_i32)
    let snap = Sys::Static::get(cfg_cell)
    let old_bias = Sys::Static::get(bias_cell)
    Sys::Static::set(bias_cell, -12)
    let new_bias = Sys::Static::get(bias_cell)
    let rlen_before = Sys::Static::IrqRing::len(uart_rx)
    let popped = match Sys::Static::IrqRing::pop(uart_rx) {
        Some(b) -> b
        None -> 0
    }
    let rlen_after = Sys::Static::IrqRing::len(uart_rx)

    -- Stack-scoped width-specialized atomics: bool, U8, U32, I32, U64, I64.
    let bool_ok = Sys::Atomic::scoped<bool, bool>(false, \ref b -> {
        let prev = Sys::Atomic::swap(ref b, true)
        let cas_ok = match Sys::Atomic::compare_exchange(ref b, true, false) {
            Ok(p) -> p
            Err(_) -> false
        }
        !prev && cas_ok && !Sys::Atomic::load(ref b)
    })
    let u32_wrap = Sys::Atomic::scoped<U32, U32>(0xFFFFFFFF, \ref u -> {
        let _ = Sys::Atomic::fetch_add(ref u, 2)
        Sys::Atomic::load(ref u)
    })
    let i32_cas = Sys::Atomic::scoped<I32, I32>(-20, \ref s -> {
        let _ = Sys::Atomic::fetch_sub(ref s, 5)
        match Sys::Atomic::compare_exchange(ref s, -25, -3) {
            Ok(_) -> Sys::Atomic::load(ref s)
            Err(_) -> 0
        }
    })
    let u64_ok = Sys::Atomic::scoped<U64, bool>(100, \ref q -> {
        let _ = Sys::Atomic::fetch_add(ref q, 50)
        Sys::Atomic::load(ref q) == 150
    })
    let i64_ok = Sys::Atomic::scoped<I64, bool>(-100, \ref q -> {
        let _ = Sys::Atomic::fetch_add(ref q, 40)
        Sys::Atomic::load(ref q) == -60
    })

    let all_ok = ticks == 1 && wrapped_u8 == 1 && signed_i32 == -7 && snap.kp == 15 && snap.kd == 3 && old_bias == -5 && new_bias == -12 && rlen_before == 1 && popped == 0x5A && rlen_after == 0 && bool_ok && u32_wrap == 1 && i32_cas == -3 && u64_ok && i64_ok
    if all_ok { 1 } else { 0 }
}
"#;
    let out_dir = dir.path().join("mcu_fw");
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOALLOC;
    pkg.insert(pkg.entry.clone(), fw_src.as_bytes().to_vec());
    let opts = CEmitOptions {
        is_executable: false,
        emit_header: true,
        inline_runtime: false,
        freestanding: true,
        module_stem: "mcu_fw".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, &out_dir, None, &opts)
        .map_err(|diags| format!("mcu_fw emit failed: {diags:#?}"))?;

    let c_src = std::fs::read_to_string(&artifacts.c_path).map_err(|e| e.to_string())?;
    let h_path = artifacts
        .header_path
        .as_ref()
        .ok_or("expected mcu_fw.h to be generated")?;
    let h_src = std::fs::read_to_string(h_path).map_err(|e| e.to_string())?;

    // Verify header & C11 codegen properties:
    // 1. ISR prototype exported in `.h` and zero-stack `NULL` rt elision in `.c`.
    assert!(
        h_src.contains("void TIM2_IRQHandler(void);"),
        "missing ISR prototype in mcu_fw.h:\n{h_src}"
    );
    let isr_pos = c_src
        .find("void TIM2_IRQHandler(void)")
        .ok_or("missing TIM2_IRQHandler definition in mcu_fw.c")?;
    let isr_snippet = &c_src[isr_pos..(isr_pos + 220).min(c_src.len())];
    assert!(
        isr_snippet.contains("(NULL, RIL_TAG_UNIT)"),
        "expected zero-stack NULL rt elision in TIM2_IRQHandler:\n{isr_snippet}"
    );
    assert!(
        !isr_snippet.contains("RilCoreRuntime rt"),
        "TIM2_IRQHandler should not allocate RilCoreRuntime on stack:\n{isr_snippet}"
    );
    // 2. `.bss` static slots & separate ring byte array.
    assert!(
        c_src.contains("static _Alignas(8)"),
        "missing _Alignas(8) static slots"
    );
    assert!(
        c_src.contains("_buf[4];"),
        "missing separate .bss ring buffer array"
    );
    // 3. Narrow 32-bit native C arithmetic in `narrow_pid_step`.
    assert!(
        c_src.contains("uint32_t")
            && c_src.contains("int32_t")
            && c_src.contains("ril_u32_")
            && c_src.contains("ril_i32_"),
        "expected narrow 32-bit C11 types/helpers in mcu_fw.c"
    );

    // Host test harness providing mock MCU `ril_irq_disable` / `ril_irq_restore` hooks
    // and calling the freestanding `.o` symbols directly!
    let harness_c = dir.path().join("harness.c");
    std::fs::write(
        &harness_c,
        r#"
#include <stdint.h>
#include <stdio.h>
#include "mcu_fw.h"

static uint32_t g_irq_mask = 0u;
static uint32_t g_irq_disable_calls = 0u;
static uint32_t g_irq_restore_calls = 0u;

uint32_t ril_irq_disable(void) {
    uint32_t prev = g_irq_mask;
    g_irq_mask = 1u;
    g_irq_disable_calls++;
    return prev;
}

void ril_irq_restore(uint32_t state) {
    g_irq_mask = state;
    g_irq_restore_calls++;
}

int main(void) {
    TIM2_IRQHandler();
    uint32_t ok = mcu_fw_run_mcu_checks();
    _Alignas(8) uint32_t regs[4] = { 0u, 0u, 0u, 0u };
    uint64_t base = (uint64_t)(uintptr_t)regs;
    uint32_t mmio = mcu_fw_read_mmio_demo(base);
    uint32_t aligned = mcu_fw_check_aligned_guard(base);
    uint32_t misaligned = mcu_fw_check_aligned_guard(base + 1u);
    uint32_t pid = mcu_fw_narrow_pid_step(10, 4, 100u);
    if (ok != 1u || g_irq_mask != 0u || g_irq_disable_calls == 0u
        || g_irq_disable_calls != g_irq_restore_calls) {
        fprintf(stderr, "FAIL ok=%u mask=%u dis=%u res=%u\n",
                ok, g_irq_mask, g_irq_disable_calls, g_irq_restore_calls);
        return 1;
    }
    if (mmio != (0x11223344u + 0x5566u + 0x77u) || aligned != 0x11223344u || misaligned != 0u) {
        fprintf(stderr, "FAIL mmio=0x%x aligned=0x%x misaligned=0x%x\n", mmio, aligned, misaligned);
        return 2;
    }
    printf("MCU_OK:%u:%u\n", pid, g_irq_disable_calls);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;

    let cc = find_c_compiler(None).ok_or("no C11 compiler found")?;
    for (label, extra_flags) in [
        ("c11_atomics", vec![]),
        ("sw_atomics", vec!["-DRIL_FREESTANDING_SW_ATOMICS"]),
    ] {
        let fw_obj = out_dir.join(format!("mcu_fw_{label}.o"));
        let mut cc_cmd = Command::new(&cc);
        cc_cmd.args([
            "-std=c11",
            "-ffreestanding",
            "-DRIL_FREESTANDING",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-O2",
            "-c",
        ]);
        for flag in &extra_flags {
            cc_cmd.arg(flag);
        }
        cc_cmd.args([
            "-I",
            out_dir.to_str().unwrap(),
            artifacts.c_path.to_str().unwrap(),
            "-o",
            fw_obj.to_str().unwrap(),
        ]);
        let obj_out = cc_cmd.output().map_err(|e| format!("spawn {cc}: {e}"))?;
        assert!(
            obj_out.status.success(),
            "{label} freestanding compile failed:\n{}",
            String::from_utf8_lossy(&obj_out.stderr)
        );

        let exe_path = out_dir.join(format!("mcu_harness_{label}"));
        let link_out = Command::new(&cc)
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-I",
                out_dir.to_str().unwrap(),
                harness_c.to_str().unwrap(),
                fw_obj.to_str().unwrap(),
                "-o",
                exe_path.to_str().unwrap(),
            ])
            .output()
            .map_err(|e| format!("link {label}: {e}"))?;
        assert!(
            link_out.status.success(),
            "{label} harness link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        );
        let run = Command::new(&exe_path)
            .output()
            .map_err(|e| format!("run {label}: {e}"))?;
        assert!(
            run.status.success(),
            "{label} harness failed: status={:?} stderr={}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            stdout.starts_with("MCU_OK:"),
            "{label} unexpected output: {stdout}"
        );
    }

    // Compile-fail MCU safety guards:
    let bad_cases: &[(&str, lang_source::diag::Code)] = &[
        // 1. Misaligned MMIO u32 read (base + 1) -> E0364
        (
            r#"
use std/sys
pub fn bad_mmio32(base |> U64 |> Sys::Mmio::Aligned<U32>) @io -> U32 {
    if base < 100000 { Sys::Mmio::read<U32>(base + 1) } else { 0 }
}
"#,
            lang_source::diag::Code::E0364,
        ),
        // 2. Misaligned MMIO u16 read (base + 1) -> E0364
        (
            r#"
use std/sys
pub fn bad_mmio16(base |> U64 |> Sys::Mmio::Aligned<U16>) @io -> U16 {
    if base < 100000 { Sys::Mmio::read<U16>(base + 1) } else { 0 }
}
"#,
            lang_source::diag::Code::E0364,
        ),
        // 3. `Sys::Atomic::static_cell` inside a function -> E0906
        (
            r#"
use std/sys
pub fn bad_local_static() -> Sys::Atomic<U32> {
    Sys::Atomic::static_cell<U32>(0)
}
"#,
            lang_source::diag::Code::E0906,
        ),
        // 4. Unbounded `int` in `Sys::Atomic::Cell` -> E0301
        (
            r#"
use std/sys
pub fn bad_atomic_ty() -> () {
    let _ = Sys::Atomic::scoped<int, int>(0, \ref _ -> 1)
    ()
}
"#,
            lang_source::diag::Code::E0301,
        ),
        // 5. Panicking `Sys::Interrupt` violates `@no(alloc, ctl, block, panic, abort, diverge)` -> E0628
        (
            r#"
use std/sys
meta[Sys::Interrupt::("BAD_PANIC_ISR")]
fn bad_panic_isr() -> () {
    panic("no panic in isr")
}
"#,
            lang_source::diag::Code::E0628,
        ),
        // 6. Invalid C identifier `"main"` in `Sys::Interrupt` -> E0708
        (
            r#"
use std/sys
meta[Sys::Interrupt::("main")]
fn bad_main_isr() -> () { () }
"#,
            lang_source::diag::Code::E0708,
        ),
        // 7. Duplicate `Sys::Interrupt` symbol -> E0708
        (
            r#"
use std/sys
meta[Sys::Interrupt::("DUP_ISR")]
fn isr_a() -> () { () }
meta[Sys::Interrupt::("DUP_ISR")]
fn isr_b() -> () { () }
"#,
            lang_source::diag::Code::E0708,
        ),
        // 8. `Sys::Interrupt` taking a parameter -> E0708
        (
            r#"
use std/sys
meta[Sys::Interrupt::("PARAM_ISR")]
fn isr_param(x: int) -> () { let _ = x; () }
"#,
            lang_source::diag::Code::E0708,
        ),
    ];
    for (i, &(bad_src, expected_code)) in bad_cases.iter().enumerate() {
        let mut bad_pkg = VirtualPackage::new(Unit::Lib);
        bad_pkg.target = CompileTarget::C;
        bad_pkg.no = NoProfile::NOALLOC;
        bad_pkg.insert(bad_pkg.entry.clone(), bad_src.as_bytes().to_vec());
        let res = Compiler::default().compile_c(&bad_pkg, &opts);
        match res {
            Ok(_) => panic!(
                "MCU compile-fail case #{} unexpectedly succeeded:\n{bad_src}",
                i + 1
            ),
            Err(diags) => assert!(
                diags.iter().any(|d| d.code == Some(expected_code)),
                "MCU compile-fail case #{} expected {expected_code:?}, got: {diags:#?}",
                i + 1
            ),
        }
    }
    Ok(())
}

#[test]
fn c_safe_index_and_array_first_last_no_gc() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

ref fn check_arr(ref xs: [3]I32) @no(gc) -> I32 {
    let a: I32 = xs?[0] ?? -1
    let b: I32 = xs?[9] ?? -2
    let f: I32 = Array::first(ref xs) ?? -3
    let l: I32 = Array::last(ref xs) ?? -4
    if a == 10 && b == -2 && f == 10 && l == 30 { 48 } else { 0 }
}

fn main() @io @no(gc) -> () {
    let xs: [3]I32 = [10, 20, 30]
    let total = check_arr(xs)
    if total != 48 {
        Sys::exit_immediate(1)
    }
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, 48) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "safe_idx_demo".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:?}"))?;
    let output = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "safe_idx_demo")?;
    assert!(
        output.status.success(),
        "safe_idx_demo exited {:?}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "48");
    Ok(())
}

#[test]
fn c_target_zero_gc_with_records_where_fn_and_closure_records() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/number_text
use std/sys

type Pair = .{ a |> U32, b |> U32 }

eff Arith {
    fn add(x |> U32, y |> U32) -> U32
    fn mul(x |> U32, y |> U32) -> U32
}

eff Step {
    fn next(x |> U32) @ctl -> U32
}

eff PairEff {
    fn make(x |> U32) -> Pair
}

fn clamp_add(a |> U32, b |> U32) -> U32 {
    if a <= 100000 && b <= 100000 { a + b } else { 0 }
}

fn clamp_mul(a |> U32, b |> U32) -> U32 {
    if a <= 1000 && b <= 1000 { a * b } else { 0 }
}

fn run_math_inline() @Arith -> U32 {
    with Arith = .{
        add: \a, b -> clamp_add(a, b),
        mul: \a, b -> Arith::add(a, b),
    }
    Arith::mul(2, 3)
}

fn run_math_local() -> U32 {
    let h = .{
        add: \a, b -> clamp_add(clamp_add(a, b), 1),
        mul: \a, b -> clamp_mul(a, b),
    }
    with Arith = h
    clamp_add(Arith::add(2, 3), Arith::mul(2, 3))
}

fn run_ctl_where() -> U32 {
    with @ctl Step::next = \x, k -> {
        Ctl::resume(k, bump(x))
        where fn bump(v |> U32) -> U32 {
            clamp_add(v, 7)
        }
    }
    Step::next(3)
}

fn run_where_sret_handler() -> U32 {
    with PairEff::make = mk
    let p = PairEff::make(4)
    clamp_add(p.a, p.b)
    where fn mk(x |> U32) -> Pair {
        .{ a: x, b: clamp_add(x, x) }
    }
}

fn pick_pure(flag: bool) -> fn(U32) @no(gc) &no(up) -> U32 {
    if flag {
        \x -> clamp_add(x, 1)
    } else {
        \x -> clamp_add(x, x)
    }
}

fn pick_mixed(flag: bool, k |> U32) -> fn(U32) @no(gc) -> U32 {
    if flag {
        \x -> clamp_add(x, k)
    } else {
        \x -> clamp_add(x, x)
    }
}

fn make_ops(flag: bool, base |> U32) -> .{ add: fn(U32) @no(gc) -> U32, diff: fn(U32) @no(gc) -> U32, tag |> U32 } {
    if flag {
        .{
            add: \x -> clamp_add(base, x),
            diff: \x -> if base >= x { base - x } else { 0 },
            tag: base,
        }
    } else {
        .{
            add: \x -> clamp_add(clamp_add(base, x), 1),
            diff: \x -> clamp_add(x, 2),
            tag: clamp_add(base, 5),
        }
    }
}

fn main() @io -> () {
    let r1 = {
        with Arith = .{
            add: \a, b -> clamp_add(clamp_add(a, b), 100),
            mul: \a, b -> clamp_mul(a, b),
        }
        run_math_inline()
    }
    let r2 = run_math_local()
    let r3 = run_ctl_where()
    let r4 = run_where_sret_handler()
    let p1 = pick_pure(true)(5)
    let p2 = pick_pure(false)(5)
    let m1 = pick_mixed(true, 9)(4)
    let m2 = pick_mixed(false, 9)(4)
    let ops1 = make_ops(true, 20)
    let ops2 = make_ops(false, 20)
    let r5 = clamp_add(clamp_add(ops1.add(5), ops1.diff(3)), ops1.tag)
    let r6 = clamp_add(clamp_add(ops2.add(5), ops2.diff(3)), ops2.tag)
    let total = clamp_add(
        clamp_add(clamp_add(r1, r2), clamp_add(r3, r4)),
        clamp_add(
            clamp_add(clamp_add(p1, p2), clamp_add(m1, m2)),
            clamp_add(r5, r6),
        ),
    )
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, total) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "nogc_with_closure_recs".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:#?}"))?;
    let output =
        strict_compile_and_run(dir.path(), &[&artifacts.c_path], "nogc_with_closure_recs")?;
    assert!(
        output.status.success(),
        "nogc_with_closure_recs exited {:?}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "294");
    Ok(())
}

#[test]
fn c_e2e_math_system_clock_and_sys_format_str_floats() -> Result<(), String> {
    let source = r#"
use std/float
use std/math
use std/fd
use std/number_text
use std/sys
use std/time

fn main() @io -> () {
    with Time::system_clock_host()
    let ums = Time::unix_ms()
    let uns = Time::unix_ns()
    if ums <= 1700000000000 || uns <= 1700000000000000000 {
        Sys::exit_immediate(2)
    }
    let a = Math::asin(0.5)
    let b = Math::acos(0.5)
    let c = Math::atan(1.0)
    let l2 = Math::log2(16.0)
    let l10 = Math::log10(1000.0)
    let h = Math::hypot(3.0, 4.0)
    let sh = Math::sinh(0.0)
    let ch = Math::cosh(0.0)
    let th = Math::tanh(0.0)
    let fm = Math::fma(1.0e308, 2.0, -1.0e308)
    let f32_h = Math::hypot<f32>(3.0, 4.0)
    let f32_fm = Math::fma<f32>(2.0, 3.0, 4.0)
    if Float::abs((a + b) - (Math::PI / 2.0)) > 1.0e-12 ||
        Float::abs(c - (Math::PI / 4.0)) > 1.0e-12 ||
        l2 != 4.0 ||
        l10 != 3.0 ||
        h != 5.0 ||
        sh != 0.0 ||
        ch != 1.0 ||
        th != 0.0 ||
        fm != 1.0e308 ||
        f32_h != 5.0 ||
        f32_fm != 10.0 {
        Sys::exit_immediate(3)
    }
    let mut stack_buf: [32]U8 = [per 0..32 -> 0]
    let Ok(ns) = String::encode_utf8_into(mut stack_buf, "ok:") else { Sys::exit_immediate(4) }
    let _ = Result::to_option(Fd::write_stdout(ref stack_buf, 0, ns))
    let Ok(nf) = NumberText::write_f64(mut stack_buf, 3.14) else { Sys::exit_immediate(5) }
    let _ = Result::to_option(Fd::write_stdout(ref stack_buf, 0, nf))
    let _ = Result::to_option(Fd::write_stdout(bytes":", 0, 1))
    let f32_v: f32 = 1.5
    let Ok(nf32) = NumberText::write_f32(mut stack_buf, f32_v) else { Sys::exit_immediate(6) }
    let _ = Result::to_option(Fd::write_stdout(ref stack_buf, 0, nf32))
    let _ = Result::to_option(Fd::write_stdout(bytes":", 0, 1))
    let Ok(nnan) = NumberText::write_f64(mut stack_buf, Math::asin(2.0)) else { Sys::exit_immediate(7) }
    let _ = Result::to_option(Fd::write_stdout(ref stack_buf, 0, nnan))
    let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
    let mut tiny: [2]U8 = [0, 0]
    match String::encode_utf8_into(mut tiny, "toolong") {
        Err(Bytes::WriteError::BufferTooSmall) -> ()
        _ -> Sys::exit_immediate(8)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "math_clock_fmt".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:#?}"))?;
    let output = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "math_clock_fmt")?;
    assert!(
        output.status.success(),
        "math_clock_fmt exited {:?}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        "ok:3.14:1.5:NaN"
    );
    Ok(())
}

#[test]
fn c_e2e_per_loop_leave_onward_lifo_defer_and_linear_cleanup() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

linear type nom Tok(I32)

mut fn record_close(mut trace: [16]I32, mut pos: .{ var i: 0..=16 }, t: Tok) -> () {
    let Tok::(v) = t
    if pos.i < 16 {
        trace[pos.i] = v
        pos.i += 1
    }
}

mut fn write_int(mut buf: [64]U8, n: I32) @io -> () {
    let Ok(len_n) = NumberText::write_i32(mut buf, n) else { Sys::exit_immediate(2) }
    let _ = Result::to_option(Fd::write_stdout(ref buf, 0, len_n))
}

fn main() @io -> () {
    let mut trace: [16]I32 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let mut pos: .{ var i: 0..=16 } = .{ var i: 0 }

    -- Fold `per` with `onward`, `leave`, LIFO `defer`, and `linear` cleanup on every path.
    let fold_sum = per 1..=6 as i, 0 as acc: 0..=1000 {
        let t1 = Tok::(i * 10 + 1)
        defer record_close(mut trace, mut pos, t1)
        let t2 = Tok::(i * 10 + 2)
        defer record_close(mut trace, mut pos, t2)
        match {
            acc > 800 -> leave acc
            i == 2 -> onward acc + 100
            i == 4 -> leave acc + i
            _ -> acc + i
        }
    }

    -- Search `per ... else` (hit and miss) + range `in(x, a..b)`.
    let hit: I32 = per 0..5 as i {
        if i == 3 && in(i, 1..5) {
            leave i * 10
        }
    } else {
        -1
    }
    let miss: I32 = per 0..3 as i {
        if i == 9 {
            leave i
        }
    } else {
        -7
    }

    -- Dual-endpoint `loop` with `recur(lo: ...)` and `else`.
    let dual: I32 = loop 0..5 as lo..hi, 0 as s: 0..=100 {
        if lo == 2 || s > 50 {
            leave s + hi
        }
        recur(lo: lo + 1, s: s + lo)
    } else {
        -99
    }

    -- Expected LIFO trace for i=1 (normal), i=2 (onward), i=3 (normal), i=4 (leave):
    -- [12, 11, 22, 21, 32, 31, 42, 41], count = 8.
    let lifo_ok = pos.i == 8 &&
        trace[0] == 12 &&
        trace[1] == 11 &&
        trace[2] == 22 &&
        trace[3] == 21 &&
        trace[4] == 32 &&
        trace[5] == 31 &&
        trace[6] == 42 &&
        trace[7] == 41

    let mut buf: [64]U8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    write_int(mut buf, fold_sum)
    let _ = Result::to_option(Fd::write_stdout(bytes"|", 0, 1))
    write_int(mut buf, hit)
    let _ = Result::to_option(Fd::write_stdout(bytes"|", 0, 1))
    write_int(mut buf, miss)
    let _ = Result::to_option(Fd::write_stdout(bytes"|", 0, 1))
    write_int(mut buf, dual)
    let _ = Result::to_option(Fd::write_stdout(bytes"|", 0, 1))
    write_int(mut buf, if lifo_ok { 1 } else { 0 })
    let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "track_b_loops".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("build_c_to_dir failed: {diags:#?}"))?;
    let output = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "track_b_loops")?;
    assert!(
        output.status.success(),
        "track_b_loops exited {:?}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    // fold_sum = 0 + 1 (i=1) + 100 (i=2 continue) + 3 (i=3) + 4 (i=4 break) = 108
    // hit = 30, miss = -7, dual = (0 + 1) + 5 = 6, lifo_ok = 1
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        "108|30|-7|6|1"
    );
    Ok(())
}

#[test]
fn c_target_compares_immediate_tags_and_preserves_compound_bounds() -> Result<(), String> {
    let source = r#"
use std/sys

type sum State { Ready; Done }

sub Check {
    use Super::State

    @no(Effect::Managed)

    pub fn matches(a: State, b: State) -> bool {
        a == b && a != State::Done
    }

    pub fn reduce(n: U32, bits: U62) -> bool {
        var rem: U32 = n
        var shifted: U62 = bits
        rem /= 10
        shifted = macro(bits { integer shift_right {shifted} 4 })
        rem == 123 && shifted == 16
    }
}

fn main() @io -> () {
    if !Check::matches(State::Ready, State::Ready) ||
        Check::matches(State::Ready, State::Done) ||
        Check::matches(State::Done, State::Done) ||
        !Check::reduce(1234, 256) {
        Sys::exit_immediate(1)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let options = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "immediate_tags".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &options)
        .map_err(|diags| format!("C emit failed: {diags:?}"))?;
    let output = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "immediate_tags")?;
    assert!(output.status.success(), "{output:?}");
    Ok(())
}

#[test]
fn c_target_compares_flat_payloads_by_value_without_allocation() -> Result<(), String> {
    let source = r#"
use std/core::Ordering
use std/test

type nom Pair(.{ x: U32, y: I32, active: bool })
type nom Sample(.{ value: f64, weight: f32 })
type nom Day(I32)
type sum Event {
    Empty
    Value(U16)
    Changed(Pair, Ordering)
}

fn pair(x: U32, y: I32, active: bool) -> Pair { Pair::(.{ x, y, active }) }
fn wrap(x: U32) -> Event { Event::Changed(pair(x, -4, true), Ordering::Less) }
fn same(a: Event, b: Event) -> bool { a == b }
fn sample(value: f64, weight: f32) -> Sample { Sample::(.{ value, weight }) }
fn equal(a: Sample, b: Sample) -> bool { a == b }
fn result(v: U16) -> !<U16, Ordering> { Ok(v) }
fn day(v: I32) -> !<Day, Ordering> { Ok(Day::(v)) }
fn same_day(a: I32, b: I32) -> bool {
    let Ok(x) = day(a) else { return false }
    let Ok(y) = day(b) else { return false }
    x == y
}

fn main() @no(alloc) -> () {
    Test::assert(same_day(-1, -1))
    Test::assert(!same_day(-1, 1))
    Test::assert(Day::(-1) != Day::(1))
    let a = wrap(42)
    Test::assert(same(a, wrap(42)))
    Test::assert(!same(a, wrap(43)))
    Test::assert(!same(a, Event::Empty))
    Test::assert(!same(Event::Value(42), a))
    Test::assert(same(Event::Empty, Event::Empty))
    Test::assert(!same(a, Event::Changed(pair(42, -4, true), Ordering::Equal)))
    Test::assert(pair(1, -4, true) != pair(1, -4, false))
    Test::assert(pair(1, -4, true) != pair(1, -3, true))
    Test::assert(result(42) == Ok(42))
    Test::assert(result(42) != Err(Ordering::Less))
    let t: (U16, U8) = (65535, 1)
    let same_t: (U16, U8) = (65535, 1)
    Test::assert(t == same_t)
    let z = Float::to_f32(0.0)
    let nan = Float::to_f32(Float::NAN)
    Test::assert(equal(sample(0.0, z), sample(-0.0, Float::to_f32(-0.0))))
    Test::assert(!equal(sample(Float::NAN, z), sample(Float::NAN, z)))
    Test::assert(!equal(sample(1.0, nan), sample(1.0, nan)))
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let options = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "flat_equality".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &options)
        .map_err(|diags| format!("C emit failed: {diags:?}"))?;
    let output = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "flat_equality")?;
    assert!(output.status.success(), "{output:?}");
    Ok(())
}

#[test]
fn refined_tuples_compare_with_integer_literals_on_either_side() -> Result<(), String> {
    let source = r#"
fn fixed() -> (0..2, 0..8, 0..16) { (1, 3, 5) }
macro(bits) fn header(byte: U8) -> (0..2, 0..8, 0..16) { byte -> 1 | 3 | 4 }
fn main() -> () {
    if fixed() != (1, 3, 5) { panic("hand written") }
    if (1, 3, 5) != header(0xb5) { panic("expanded") }
    if header(0xb5) == (1, 3, 6) { panic("distinct") }
}
"#;
    let mut package = VirtualPackage::new(Unit::Bin);
    package.target = CompileTarget::C;
    package.no = NoProfile::NOGC;
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let options = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "tuple_literals".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&package, directory.path(), None, &options)
        .map_err(|errors| format!("C emission failed {errors:?}"))?;
    let output = strict_compile_and_run(directory.path(), &[&artifacts.c_path], "tuple_literals")?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    Ok(())
}
