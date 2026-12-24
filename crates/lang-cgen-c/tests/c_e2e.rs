#![forbid(unsafe_code)]

use std::{fs, path::Path, process::Command};

use lang_cgen_c::CEmitOptions;
use lang_driver::{Compiler, Driver, c::find_c_compiler};
use lang_pkg::{Stage, Unit, VirtualPackage};
use lang_source::{
    diag::Code,
    target::{CompileTarget, RuntimeProfile},
};

fn strict_compile_and_run(
    work_dir: &Path,
    c_files: &[&Path],
    exe_name: &str,
) -> Result<std::process::Output, String> {
    let cc = find_c_compiler(None).ok_or("no C11 compiler found (cc/gcc/clang)")?;
    let exe = work_dir.join(format!("{exe_name}{}", std::env::consts::EXE_SUFFIX));
    let mut cmd = Command::new(&cc);
    cmd.arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wpedantic")
        .arg("-O2")
        .arg("-I")
        .arg(work_dir);
    for f in c_files {
        cmd.arg(f);
    }
    cmd.arg("-o").arg(&exe);
    if !cfg!(target_os = "windows") {
        cmd.arg("-lm");
    }
    let build = cmd.output().map_err(|e| format!("spawn {cc}: {e}"))?;
    if !build.status.success() {
        return Err(format!(
            "strict C11 compile failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        ));
    }
    Command::new(&exe)
        .output()
        .map_err(|e| format!("run {exe:?}: {e}"))
}

#[test]
fn c_target_forbids_gc_runtime_and_gc_allocations() {
    let err = CompileTarget::C
        .validate_runtime(RuntimeProfile::Gc)
        .expect_err("target = c must reject runtime = gc");
    assert!(err.contains("nogc"));
    assert_eq!(CompileTarget::C.default_runtime(), RuntimeProfile::NoGc);

    let source = r#"
fn main() -> () {
    let xs = [1, 2, 3]
    let _ = len(ref xs)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
use std/sys

type Pt = .{ x |> U32, y |> U32 }

fn run_all() @io @no(Eff::Runtime) -> |> I32 {
    -- Stack fixed-size array
    let mut arr: [4]f64 = [1.0, 2.0, 3.0, 4.0]
    arr[0] = 1.0
    let s = Math::sqrt(arr[0] + arr[1] + arr[2] + arr[3] + 6.0)
    if s < 3.99 || s > 4.01 {
        return 1
    }

    -- Manual linear f64 buffer + direct indexing + resize
    let mut fbuf = Sys::Buf::alloc_or_exit<f64>(3, 1.5)
    defer Sys::Buf::free(fbuf)
    fbuf[0] = 2.5
    if !Sys::Buf::resize(mut fbuf, 5, 4.0) || len(ref fbuf) != 5 {
        return 2
    }
    let fsum = fbuf[0] + fbuf[4]
    if fsum < 6.49 || fsum > 6.51 {
        return 3
    }

    -- Bump arena with overflow chunks and nested evacuation
    let mut arena = Sys::Arena::create_or_exit(128)
    defer Sys::Arena::free(arena)
    let arena_ans: int |> U32 = {
        with Sys::Arena::scope<U32>(mut arena)
        let mut pts: []Pt = []
        recur in(let i, 0..32) {
            Array::push(mut pts, .{ x: i, y: i * 2 })
        }
        if len(ref pts) == 32 {
            let p = pts[31]
            if p.x <= 100 && p.y <= 100 { p.x + p.y } else { 0 }
        } else {
            0
        }
    }
    if arena_ans != 93 || Sys::Arena::used(ref arena) != 0 {
        return 4
    }

    -- Bitops and endian buffer codec
    let mut raw = Sys::Buf::alloc_or_exit<U8>(8, 0)
    defer Sys::Buf::free(raw)
    Sys::Endian::write_u32_be(mut raw, 0, 0x12345678)
    if Sys::Endian::read_u32_be(ref raw, 0) != 0x12345678 {
        return 5
    }
    if Sys::Bits::popcount_u32(0xF0F0) != 8 || Sys::Bits::clz_u32(1) != 31 {
        return 6
    }
    0
}

fn main() @io @no(Eff::Runtime) -> () {
    let code = run_all()
    if code != 0 {
        Sys::exit(code)
    }
    let mut out = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(out)
    let n = Sys::Fmt::write_u32(mut out, 42)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref out, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
use std/sys

pub fn add_u32(a |> U32, b |> U32) @no(Eff::Runtime) -> |> U32 {
    Sys::Bits::wrapping_add_u32(a, b)
}

pub fn hypot_f64(a: f64, b: f64) @no(Eff::Runtime) -> f64 {
    Math::sqrt(a * a + b * b)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
        pkg.runtime = RuntimeProfile::NoGc;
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
use std/sys

decl Host: c {
    fn sum_bytes(ref buf: Sys::Buffer<U8>) @no(io, Eff::Runtime) -> |> U32
    fn checked_score(mode |> U32) @no(io, Eff::Trap) -> new !<0..=100, Ffi::Fault>
    fn checked_float(bad: bool) @no(io, Eff::Trap) -> new !<f64 |> Finite, Ffi::Fault>
    fn mutate_buf(mut buf: Sys::Buffer<U8>, fail: bool) @no(io, Eff::Trap) -> new !<(), Ffi::Fault>
    fn open_box(val |> I32) @io @no(Eff::Trap) -> new !<Ffi::Handle, Ffi::Fault>
    fn read_box(ref h: Ffi::Handle) @io @no(Eff::Trap) -> new !<I32, Ffi::Fault>
    fn close_box(ref h: Ffi::Handle) @io @no(Eff::Trap) -> new !<(), Ffi::Fault>
    fn forged_handle() @no(io, Eff::Trap) -> new !<Ffi::Handle, Ffi::Fault>
}

fn bit(ok: bool, v |> U16) @no(Eff::Runtime) -> |> U16 {
    if ok { v } else { 0 }
}

fn emit_u32(v |> U32) @io @no(Eff::Runtime) -> () {
    let mut b = Sys::Buf::alloc_or_exit<U8>(32, 0)
    defer Sys::Buf::free(b)
    let n = Sys::Fmt::write_u32(mut b, v)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref b, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}

fn main() @io @no(gc) -> () {
    let mut arena = Sys::Arena::create_or_exit(4096)
    defer Sys::Arena::free(arena)

    {
        with Sys::Arena::scope(mut arena)
        let mut buf = Sys::Buf::alloc_or_exit<U8>(4, 10)
        defer Sys::Buf::free(buf)
        -- 1. Pure @no(io, Eff::Runtime) C helper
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
                let h1 = bit(Ffi::same_handle(ref h, ref h), 256)
                let h2 = bit(match Host::read_box(ref h) {
                    Ok(v) -> v == 123
                    Err(_) -> false
                }, 512)
                let h_close = bit(match Host::close_box(ref h) {
                    Ok(()) -> true
                    Err(_) -> false
                }, 0)
                let h3 = bit(match Host::read_box(ref h) {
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
    pkg.runtime = RuntimeProfile::NoGc;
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
use std/sys
use std/time

eff MotorBus {
    fn stamp(cmd |> I32) -> |> Size
}

fn control_step(cmd |> I32) @MotorBus @no(Eff::Runtime) -> |> Size {
    MotorBus::stamp(cmd)
}

fn hw_stamp(cmd |> I32) @Time::Clock @no(Eff::Runtime) -> |> Size {
    let t0 = Time::now_ns()
    let dt = Time::elapsed_ns(t0)
    if cmd > 0 && dt <= 1000000000000 { dt + 42 } else { 0 }
}

fn main() @io @no(Eff::Runtime) -> () {
    let res = Time::with_clock_host(\-> {
        with MotorBus::stamp = \cmd -> hw_stamp(cmd)
        control_step(1)
    })
    let mut out = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(out)
    let clamped = if res >= 42 { 42 } else { 0 }
    let n = Sys::Fmt::write_u32(mut out, clamped)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref out, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
use std/sys

let type ImuSample(.{ ax: f64, ay: f64, az: f64, ts |> Size })

fn push_imu(
    mut ring: Sys::Buffer<ImuSample>,
    idx |> Size,
    ax: f64,
    ay: f64,
    az: f64,
    ts |> Size,
) @no(Eff::Runtime) -> ()
    where idx < len(ring) {
    ring[idx] = ImuSample::(.{ ax: ax, ay: ay, az: az, ts: ts })
}

fn read_sum(ref ring: Sys::Buffer<ImuSample>) @no(Eff::Runtime) -> |> U32 {
    let n = len(ring)
    recur 0..n as i, 0 as total
    where 0 <= total && total <= 1000000 {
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

fn main() @io @no(Eff::Runtime) -> () {
    let mut arena = Sys::Arena::create_or_exit(4096)
    defer Sys::Arena::free(arena)
    with Sys::Arena::scope(mut arena)

    let mut ring =
        Sys::Buf::alloc_or_exit<ImuSample>(4, ImuSample::(.{ ax: 0.0, ay: 0.0, az: 0.0, ts: 0 }))
    defer Sys::Buf::free(ring)

    push_imu(mut ring, 0, 1.0, 2.0, 3.0, 100)
    push_imu(mut ring, 1, 0.5, 0.5, 0.5, 200)
    push_imu(mut ring, 2, 2.0, 2.0, 2.0, 300)

    -- Copy slot 0 into slot 3 via full-record arena read + write.
    let copy_ok = if len(ring) >= 4 {
        let s0 = ring[0]
        ring[3] = s0
        ring[3]._.ts == 100
    } else {
        false
    }

    let total = read_sum(ref ring)
    let ans = if copy_ok && total <= 10000 { total + 1 } else { 0 }

    let mut out = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(out)
    let n = Sys::Fmt::write_u32(mut out, ans)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref out, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
fn c_target_std_crypto_crc_sha256_and_ed25519_verify() -> Result<(), String> {
    let source = r#"
use std/crypto
use std/sys

fn main() @io @no(Eff::Runtime) -> () {
    let check: [9]U8 = [49, 50, 51, 52, 53, 54, 55, 56, 57]
    let crc16_ok = Crypto::crc16_ccitt(ref check) == 0x29B1
    let crc32_ok = Crypto::crc32(ref check) == 0xCBF43926

    let abc: [3]U8 = [97, 98, 99]
    let mut digest: [32]U8 = [in(let _, 0..32) -> 0]
    Crypto::sha256_into(ref abc, mut digest)
    let sha_ok = digest[0] == 0xba && digest[1] == 0x78 && digest[31] == 0xad

    -- RFC 8032 Section 7.1 TEST 2 (1-byte message 0x72)
    let pk2: [32]U8 = [
        0x3d, 0x40, 0x17, 0xc3, 0xe8, 0x43, 0x89, 0x5a,
        0x92, 0xb7, 0x0a, 0xa7, 0x4d, 0x1b, 0x7e, 0xbc,
        0x9c, 0x98, 0x2c, 0xcf, 0x2e, 0xc4, 0x96, 0x8c,
        0xc0, 0xcd, 0x55, 0xf1, 0x2a, 0xf4, 0x66, 0x0c,
    ]
    let sig2: [64]U8 = [
        0x92, 0xa0, 0x09, 0xa9, 0xf0, 0xd4, 0xca, 0xb8,
        0x72, 0x0e, 0x82, 0x0b, 0x5f, 0x64, 0x25, 0x40,
        0xa2, 0xb2, 0x7b, 0x54, 0x16, 0x50, 0x3f, 0x8f,
        0xb3, 0x76, 0x22, 0x23, 0xeb, 0xdb, 0x69, 0xda,
        0x08, 0x5a, 0xc1, 0xe4, 0x3e, 0x15, 0x99, 0x6e,
        0x45, 0x8f, 0x36, 0x13, 0xd0, 0xf1, 0x1d, 0x8c,
        0x38, 0x7b, 0x2e, 0xae, 0xb4, 0x30, 0x2a, 0xee,
        0xb0, 0x0d, 0x29, 0x16, 0x12, 0xbb, 0x0c, 0x00,
    ]
    let msg2: [1]U8 = [0x72]
    let ed_ok = Crypto::ed25519_verify(ref pk2, ref msg2, ref sig2)
    let ed_bad = !Crypto::ed25519_verify(ref pk2, ref abc, ref sig2)

    let s0 |> 0..=1 = if crc16_ok { 1 } else { 0 }
    let s1 |> 0..=2 = if crc32_ok { 2 } else { 0 }
    let s2 |> 0..=4 = if sha_ok { 4 } else { 0 }
    let s3 |> 0..=8 = if ed_ok { 8 } else { 0 }
    let s4 |> 0..=16 = if ed_bad { 16 } else { 0 }
    let score = s0 + s1 + s2 + s3 + s4

    let mut out = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(out)
    let n = Sys::Fmt::write_u32(mut out, score)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref out, 0, n)
        let _ = Sys::Io::write_byte(Sys::STDOUT_FD, 10)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let opts = CEmitOptions {
        is_executable: true,
        emit_header: false,
        inline_runtime: false,
        freestanding: false,
        module_stem: "std_crypto_nogc".to_owned(),
    };
    let artifacts = Compiler::default()
        .build_c_to_dir(&pkg, dir.path(), None, &opts)
        .map_err(|diags| format!("C std/crypto emit failed: {diags:#?}"))?;

    let out = strict_compile_and_run(dir.path(), &[&artifacts.c_path], "std_crypto_nogc")?;
    if !out.status.success() {
        return Err(format!(
            "std_crypto_nogc failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    assert_eq!(out.stdout, b"31\n");
    Ok(())
}

#[test]
fn c_target_freestanding_compiles_with_ffreestanding_and_rejects_os_host() -> Result<(), String> {
    let source = r#"
use std/crypto
use std/math

pub fn frame_crc16(b0 |> U8, b1 |> U8, b2 |> U8, b3 |> U8) @no(Eff::Runtime) -> |> U16 {
    let frame: [4]U8 = [b0, b1, b2, b3]
    Crypto::crc16_ccitt(ref frame)
}

pub fn mcu_hypot(x: f64, y: f64) @no(Eff::Runtime) -> f64 {
    Math::floor(Math::sqrt(x * x + y * y) * 100.0)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
pub fn bad_tick() @io @no(Eff::Runtime) -> |> Size {
    Time::with_clock_host(\-> Time::now_ns())
}
"#;
    let mut os_pkg = VirtualPackage::new(Unit::Lib);
    os_pkg.target = CompileTarget::C;
    os_pkg.runtime = RuntimeProfile::NoGc;
    os_pkg.insert(os_pkg.entry.clone(), os_source.as_bytes().to_vec());
    let os_res = Compiler::default().build_c_to_dir(&os_pkg, dir.path(), None, &opts);
    assert!(
        os_res.is_err(),
        "freestanding C11 must reject OS Time::with_clock_host"
    );
    Ok(())
}

#[test]
fn c_target_unit_lib_rich_exports_opaque_state_slices_option_and_result() -> Result<(), String> {
    let source = r#"
use std/crypto
use std/ffi
use std/sys

pub type Vec2(.{ x: f64, y: f64 })

pub type MotorCtrl(sub .{ var pos: f64, var ticks |> U32 })

pub fn motor_init(start_pos: f64) -> new MotorCtrl {
    let z |> U32 = 0
    MotorCtrl::(.{ pos: start_pos, ticks: z })
}

pub fn motor_step(mut ctrl: MotorCtrl, vel: f64, dt: f64) @no(Eff::Runtime) -> f64 {
    ctrl._.pos = ctrl._.pos + vel * dt
    let t = ctrl._.ticks
    if t >= 0 && t < 1000000 {
        ctrl._.ticks = t + 1
    }
    ctrl._.pos
}

pub fn motor_ticks(ref ctrl: MotorCtrl) @no(Eff::Runtime) -> |> U32 {
    let t = ctrl._.ticks
    if t >= 0 && t <= 4294967295 { t } else { 0 }
}

pub fn parse_crc_frame(ref buf: Sys::Buffer<U8>) -> new !<Vec2, Ffi::Fault> {
    let n = len(buf)
    if n < 4 {
        return Err(Ffi::Fault::LengthMismatch)
    }
    let crc = Crypto::crc16_ccitt(ref buf)
    Ok(Vec2::(.{ x: Numeric::to_f64(crc), y: Numeric::to_f64(n) }))
}

pub fn scale_inplace(mut samples: Sys::Buffer<f64>, gain: f64) @no(Eff::Runtime) -> () {
    let n = len(samples)
    recur in(let i, 0..n) {
        samples[i] = samples[i] * gain
    }
}

pub fn maybe_positive(x |> I32) -> new ?I32 {
    if x > 0 { Some(x) } else { None }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.target = CompileTarget::C;
    pkg.runtime = RuntimeProfile::NoGc;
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
use std/sys

decl NativeLed: c {
    fn c_led_value(v |> I32) @no(io) -> |> I32
}

decl WebLed: js/browser {
    fn js_led_value(v |> I32) @io -> |> I32
}

fn led_step(v |> I32) @no(gc) -> |> I32 {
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
        let _ = Sys::Io::write_byte(1, 48 + digit)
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
    pkg.runtime = RuntimeProfile::NoGc;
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
