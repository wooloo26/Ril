#![forbid(unsafe_code)]

use std::process::Command;

use lang_driver::Driver;
use lang_source::diag::Code;
use lang_source::target::{CompileTarget, NoProfile};
use lang_test::{Stage, Unit, VirtualPackage, run_worker};

#[test]
fn nogc_aot_binary_runs_and_strips_gc_runtime_symbols() -> Result<(), String> {
    let source = r#"
use std/bits
use std/fd
use std/number_text
use std/sys

fn compute(a |> U32, b |> U32) @no(gc, panic, abort, diverge) -> int |> U32 {
    let sum = Bits::wrapping_add_u32(a, b)
    let mul = Bits::wrapping_mul_u32(sum, 7)
    Bits::rotate_left_u32(mul, 3)
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)

    let val = compute(10, 5)
    match NumberText::write_u32(mut buf, val) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref buf, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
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
                syms.contains("lrt_core_finish"),
                "zero-GC binary should link `liblrt_core.a` (`lrt_core_finish`)"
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
    with Io::host()
    let xs = [1, 2, 3]
    Io::println("${len(xs)}")
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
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
        .validate_no(NoProfile::NOGC)
        .expect_err("js/node must reject gc in no");
    assert!(err.contains("gc"));
}

#[test]
fn zero_coloring_hof_and_effect_work_under_no_gc() -> Result<(), String> {
    let source = r#"
use std/bits
use std/endian
use std/sys
use std/test::assert

eff Gain {
    fn scale(x |> U32) -> int |> U32
}

fn process_signal(x |> U32) @Gain @no(gc, panic, abort, diverge) -> int |> U32 {
    let y = Gain::scale(x)
    Bits::wrapping_add_u32(y, 1)
}

fn fold_small(n |> 0..=100) @no(gc, panic, abort, diverge) -> int |> 0..=10000 {
    loop 0..n as i, 0 as acc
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
    let ok_u32 = meta(Meta::is_flat(<U32>))
    let ok_arr = meta(Meta::is_flat(<[4]U8>))
    let not_str = meta(!Meta::is_flat(<str>))
    let sz_u32 = meta(Meta::size_of(<U32>))
    let al_u32 = meta(Meta::align_of(<U32>))
    let sz_u8 = meta(Meta::size_of(<U8>))
    let sz_arr = meta(Meta::size_of(<[4]U8>))
    ok_u32 && ok_arr && not_str && sz_u32 == 4 && al_u32 == 4 && sz_u8 == 1 && sz_arr == 4
}

fn endian_roundtrip() @no(gc, panic, abort, diverge) -> int |> U32 {
    let mut buf: [4]U8 = [per 0..4 as _ -> 0]
    Endian::write_u32_be(mut buf, 0, 0x12345678)
    Endian::read_u32_be(ref buf, 0)
}

fn main() -> () {
    with Gain::scale = \x -> Bits::wrapping_mul_u32(x, 3)
    assert(process_signal(10) == 31)
    assert(fold_small(10) == 45)
    assert(check_flat_meta())
    assert(endian_roundtrip() == 0x12345678)
    let raw_bytes = bytes"\x12\x34\x56\x78"
    assert(Endian::read_u32_be(raw_bytes, 0) == 0x12345678)
    assert(Bits::leading_zeros_u32(1) == 31)
    assert(Bits::trailing_zeros_u32(8) == 3)
    assert(Bits::count_ones_u32(0xF0F0) == 8)
    assert(Bits::swap_bytes_u16(0x1234) == 0x3412)
    assert(Bits::swap_bytes_u32(0x12345678) == 0x78563412)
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
use std/fd
use std/number_text
use std/sys

ref fn sum_proved(n |> 1..=16, ref xs: [n]U32) @no(gc, panic, abort, diverge) -> U32 {
    loop 0..n as i, 0 as acc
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

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let Ok(mut b_i8) = Sys::Buffer::alloc<I8>(4, -7) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b_i8)
    b_i8[1] = 127
    b_i8[2] = -128
    let v_i8_0 = b_i8[0]
    let v_i8_1 = b_i8[1]
    let v_i8_2 = b_i8[2]

    let Ok(mut b_i32) = Sys::Buffer::alloc<I32>(2, -100000) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b_i32)
    b_i32[1] = 500000
    let v_i32_0 = b_i32[0]
    let v_i32_1 = b_i32[1]

    let Ok(mut b_u8) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b_u8)

    let arr: [3]U32 = [10, 20, 30]
    let arr_sum = sum_proved(3, arr)

    let total: int = arr_sum + (v_i8_1 + v_i8_2 - v_i8_0) + (v_i32_1 + v_i32_0)
    if total >= 0 && total <= 0xFFFFFFFF {
        match NumberText::write_u32(mut b_u8, total) {
            Ok(n) -> {
                let _ = Result::to_option(Fd::write_stdout(ref b_u8, 0, n))
                let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
            }
            Err(_) -> ()
        }
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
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
fn fixed_stack_array_and_arena_helper_run_in_nogc_aot_without_gc() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

fn make_grid(n |> 1..=64) -> new []U32 {
    Array::repeat<U32>(7, n)
}

fn compute_stack_and_arena() @io @no(gc, panic, abort, diverge) -> U32 {
    -- Compile-time fixed-size non-escaping scalar array -> true native stack slot (0 GC/malloc).
    let mut fixed: []U32 = [30, 10, 20]
    Array::sort(mut fixed)
    Array::reverse(mut fixed)
    let ys: [3]U32 = [1, 2, 3]
    let snap = ys

    -- Dynamic allocation helper (`make_grid` -> `Array::repeat`) monomorphized into active arena!
    let Ok(mut arena) = Sys::Arena::create(1024) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    let grid_res = Sys::Arena::frame(mut arena, \ref _ -> {
        let g = make_grid(4)
        if len(g) == 4 { g[0] } else { 0 }
    })
    let grid_val: int |> U32 = match grid_res {
        Ok(v) -> v
        Err(_) -> 0
    }

    if len(ref fixed) == 3 {
        let a = fixed[0]
        let b = fixed[1]
        let c = fixed[2]
        let s = snap[0]
        if a <= 100 && b <= 100 && c <= 100 && s <= 10 && grid_val <= 10 {
            a * 100 + b * 10 + c + s + grid_val
        } else {
            0
        }
    } else {
        0
    }
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    let res = compute_stack_and_arena()
    match NumberText::write_u32(mut out, res) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp.path().join(format!(
        "stack_and_arena_helper{}",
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
    // sorted & reversed: [30, 20, 10] -> 30*100 + 20*10 + 10 + snap[0](1) + grid_val(7) = 3218
    assert_eq!(output.stdout, b"3218\n");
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
                    "nogc binary must not link `{forbidden}`"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn dynamic_array_push_outside_arena_rejected_in_no_gc_e0628() {
    let source = r#"
fn bad() @no(gc) -> int {
    let mut xs: []U32 = []
    Array::push(mut xs, 1)
    len(ref xs)
}

fn main() -> () {
    let _ = bad()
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
        "expected E0628 for dynamic Array::push outside Sys::Arena, got: {:?}",
        checked.result.diagnostics
    );
}

#[test]
fn layer2_arena_scope_runs_in_nogc_aot_with_nesting_and_overflow() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

type Pt = .{ x |> U32, y |> U32 }

fn run_arena() @io @no(gc, panic, abort, diverge) -> U32 {
    -- Small initial capacity (128 bytes) forces overflow chunk allocation and cleanup on rewind.
    let Ok(mut outer) = Sys::Arena::create(128) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(outer)

    let total_res: !<U32, Sys::AllocError> = Sys::Arena::frame(mut outer, \ref _ -> {
        let mut xs: []U32 = []
        loop 0..80 as i {
            Array::push(mut xs, i)
            recur(i + 1)
        }
        -- Nested arena returning a flat composite evacuated into `outer` before `inner` rewinds.
        let Ok(mut inner) = Sys::Arena::create(128) else { Sys::exit_immediate(12) }
        defer Sys::Arena::free(inner)
        let pt_res = Sys::Arena::frame(mut inner, \ref _ -> {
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
        })
        let pt: Pt = match pt_res {
            Ok(p) -> p
            Err(_) -> .{ x: 0, y: 0 }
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
    })
    let total: int |> U32 = match total_res {
        Ok(v) -> v
        Err(_) -> 0
    }
    let outer_after = Sys::Arena::used(ref outer)
    if outer_after == 0 { total } else { 0 }
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    let res = run_arena()
    match NumberText::write_u32(mut out, res) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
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
    let Ok(mut arena) = Sys::Arena::create(1024) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    var leaked: []U32 = []
    let res = Sys::Arena::frame(mut arena, \ref _ -> {
        let tmp: []U32 = [42]
        leaked = tmp
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
    let _ = len(leaked)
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
            .any(|d| d.code == Some(Code::E0608)),
        "expected E0608 for arena escape, got: {:?}",
        checked.result.diagnostics
    );

    let ctl_source = r#"
use std/sys

eff Abort {
    fn stop() @ctl -> never
}

fn bad_ctl() @io @Abort -> () {
    let Ok(mut arena) = Sys::Arena::create(1024) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    let res = Sys::Arena::frame(mut arena, \ref _ -> {
        Abort::stop()
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
}

fn main() @io -> () {
    with @ctl Abort::stop = \_ -> ()
    bad_ctl()
}
"#;
    let mut ctl_pkg = VirtualPackage::new(Unit::Bin);
    ctl_pkg.insert(ctl_pkg.entry.clone(), ctl_source.as_bytes().to_vec());
    let ctl_checked = Driver.check(&ctl_pkg, Stage::Access);
    assert!(
        !ctl_checked.result.diagnostics.is_empty(),
        "expected error rejecting ctl across Sys::Arena::frame"
    );
}

#[test]
fn mixed_gc_mode_arena_scope_evacuates_composite_return() -> Result<(), String> {
    let source = r#"
use std/sys
use std/test::assert

type Pair = .{ a |> U32, b |> U32 }

fn make_pair() @io -> !<Pair, Sys::AllocError> {
    let Ok(mut arena) = Sys::Arena::create(256) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    Sys::Arena::frame(mut arena, \ref _ -> {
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
    })
}

fn main() @io -> () {
    match make_pair() {
        Ok(p) -> {
            assert(p.a == 19)
            assert(p.b == 23)
        }
        Err(_) -> assert(false)
    }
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

#[test]
fn hardened_sys_buf_f64_proved_ops_bits_and_endian_in_nogc_aot() -> Result<(), String> {
    let source = r#"
use std/meta
use std/bits
use std/endian
use std/fd
use std/sys

type(sub) nom Score(f64)
type(sub) nom ByteTag(U8)
type(sub) nom WordId(U64)
type PairF64 = .{ x: f64, y: f64 }

ref fn read_pair_field(
    ref buf: Sys::Buffer<PairF64> |> NonEmpty,
    meta k: str |> Meta::KeyOf<PairF64>,
) @no(gc, panic, abort, diverge) -> PairF64.[k] {
    buf[0].[k]
}

fn check_f64_buf() @io @no(gc, panic, abort, diverge) -> int |> I32 {
    let Ok(mut b) = Sys::Buffer::alloc<f64>(4, 1.5) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b)
    -- Proved bounds via LenEquals<4> postcondition + direct indexing!
    b[0] = 2.25
    b[1] = 3.75
    let sum0 = b[0] + b[1] + b[2]
    -- sum0 = 2.25 + 3.75 + 1.5 = 7.5
    if sum0 < 7.4 || sum0 > 7.6 {
        return 1
    }
    let Ok(mut b2) = Sys::Buffer::alloc<f64>(4, 0.0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b2)
    if !Sys::Buffer::copy_from(mut b2, 0, ref b, 0, 4) {
        return 2
    }
    if !Sys::Buffer::equal(ref b, ref b2) {
        return 3
    }
    Sys::Buffer::fill(mut b2, 4.0)
    if Sys::Buffer::equal(ref b, ref b2) {
        return 4
    }
    let v = b2[3]
    if v < 3.9 || v > 4.1 {
        return 5
    }
    -- copy_within overlapping shift right by 1
    if !Sys::Buffer::copy_within(mut b, 0, 1, 3) {
        return 6
    }
    let shifted = b[1] + b[2]
    if shifted < 5.9 || shifted > 6.1 {
        return 7
    }
    -- resize in place (zero allocation, works directly in @no(gc)!)
    if !Sys::Buffer::resize(mut b, 6, 9.0) || len(ref b) != 6 {
        return 8
    }
    let tail = b[5]
    if tail < 8.9 || tail > 9.1 {
        return 9
    }
    -- Flat record with f64 fields in `@no(gc)` AOT: IEEE-754 (+0.0 == -0.0, NaN != NaN)
    let Ok(zero_pos) = Sys::Buffer::alloc<.{ x: f64, y: f64 }>(1, .{ x: 0.0, y: 1.0 }) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(zero_pos)
    let Ok(zero_neg) = Sys::Buffer::alloc<.{ x: f64, y: f64 }>(1, .{ x: -0.0, y: 1.0 }) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(zero_neg)
    if !Sys::Buffer::equal(ref zero_pos, ref zero_neg) {
        return 10
    }
    let nan_v = 0.0 / 0.0
    let Ok(nan_buf) = Sys::Buffer::alloc<.{ x: f64, y: f64 }>(1, .{ x: nan_v, y: 1.0 }) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(nan_buf)
    if Sys::Buffer::equal(ref nan_buf, ref nan_buf) {
        return 11
    }
    -- Computed meta field projection `buf[0].[k]` in `@no(gc)` AOT (zero GC allocation).
    let Ok(pair_buf) = Sys::Buffer::alloc<PairF64>(1, .{ x: 2.5, y: 7.25 }) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(pair_buf)
    let py = read_pair_field(ref pair_buf, "y")
    if py < 7.2 || py > 7.3 {
        return 12
    }
    -- Nominal scalars (`Score(sub f64)`, `ByteTag(sub U8)`, `WordId(sub U64)`) in `@no(gc)` AOT.
    let Ok(mut sb) = Sys::Buffer::alloc<Score>(2, Score::(1.25)) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(sb)
    sb[1] = Score::(3.5)
    if sb[1]._ < 3.4 || sb[1]._ > 3.6 {
        return 13
    }
    if !Sys::Buffer::resize(mut sb, 3, Score::(4.5)) || len(ref sb) != 3 {
        return 14
    }
    let stail = sb[2]._
    if stail < 4.4 || stail > 4.6 {
        return 15
    }
    let Ok(mut bb) = Sys::Buffer::alloc<ByteTag>(2, ByteTag::(42)) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(bb)
    bb[0] = ByteTag::(200)
    if bb[0]._ != 200 || bb[1]._ != 42 {
        return 16
    }
    let Ok(mut wb) = Sys::Buffer::alloc<WordId>(1, WordId::(1000000000000)) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(wb)
    Sys::Buffer::fill(mut wb, WordId::(9000000000000))
    if wb[0]._ != 9000000000000 {
        return 17
    }
    0
}

fn check_bits_and_endian() @io @no(gc, panic, abort, diverge) -> int |> I32 {
    if Bits::rotate_left_u8(0x81, 1) != 0x03 {
        return 10
    }
    if Bits::rotate_right_u8(0x03, 1) != 0x81 {
        return 11
    }
    if Bits::rotate_left_u16(0x8001, 1) != 0x0003 {
        return 12
    }
    if Bits::rotate_right_u16(0x0003, 1) != 0x8001 {
        return 13
    }
    if Bits::reverse_bits_u8(0x01) != 0x80 {
        return 14
    }
    if Bits::reverse_bits_u32(0x80000001) != 0x80000001 {
        return 15
    }
    if Bits::reverse_bits_u32(0x12345678) != 0x1E6A2C48 {
        return 16
    }
    if Bits::extract_u32(0xABCD1234, 8, 8) != 0x12 {
        return 17
    }
    if Bits::insert_u32(0xABCD1234, 0xFF, 8, 8) != 0xABCDFF34 {
        return 18
    }
    let Ok(mut raw) = Sys::Buffer::alloc<U8>(8, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(raw)
    Endian::write_u16_be(mut raw, 0, 0xCAFE)
    Endian::write_u32_le(mut raw, 2, 0xDEADBEEF)
    if Endian::read_u16_be(ref raw, 0) != 0xCAFE {
        return 19
    }
    if Endian::read_u32_le(ref raw, 2) != 0xDEADBEEF {
        return 20
    }
    0
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let e1 = check_f64_buf()
    if e1 != 0 {
        Sys::exit_immediate(e1)
    }
    let e2 = check_bits_and_endian()
    if e2 != 0 {
        Sys::exit_immediate(e2)
    }
    let _ = Result::to_option(Fd::write_stdout(bytes"OK\n", 0, 3))
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("hardened_sys_buf{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary exited with {:?}: {}",
            output.status.code(),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    assert_eq!(output.stdout, b"OK\n");

    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            let clif = Driver.clif(&pkg).unwrap_or_default();
            for forbidden in ["lrt_create", "lrt_finish", "immix", "num_bigint"] {
                assert!(
                    !syms.contains(forbidden),
                    "nogc binary must not link GC symbol `{forbidden}`\nCLIF:\n{clif}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn sys_buf_rejects_non_flat_and_nested_elements() {
    for (label, ty_arg, init_val) in [
        ("str", "str", r#""""#),
        ("non-flat record", ".{ name: str }", r#".{ name: "" }"#),
        (
            "nested record",
            ".{ p: .{ x |> U32 } }",
            ".{ p: .{ x: 0 } }",
        ),
        ("payload sum", "MaybeU8", "MaybeU8::None"),
    ] {
        let source = format!(
            r#"
use std/sys

type sum MaybeU8 {{
    None
    Some(U8)
}}

fn main() @io -> () {{
    let Ok(b) = Sys::Buffer::alloc<{ty_arg}>(4, {init_val}) else {{ Sys::exit_immediate(12) }}
    Sys::Buffer::free(b)
}}
"#
        );
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(Code::E0301)),
            "expected E0301 rejecting Sys::Buf<{label}>, got: {:?}",
            checked.result.diagnostics
        );
    }
}

#[test]
fn cross_file_type_fn_calling_generic_meta_fn_independent_of_file_order() {
    // `a_main.ril` sorts alphabetically before `z_pred.ril`, exercising uncached
    // cross-file `meta fn` generic argument resolution (explicit `<T>` and inferred `<T>`).
    let a_main = r#"
use pkg/z_pred

type Pt = .{ a |> U32, b |> U32 }

fn accept_explicit<T |> ZPred::IsFlatRecord>(x: T) -> T {
    x
}

fn accept_inferred<T |> ZPred::IsFlatRecordInferred>(x: T) -> T {
    x
}

fn main() -> () {
    let p: Pt = .{ a: 1, b: 2 }
    let _ = accept_explicit(p)
    let _ = accept_inferred(p)
}
"#;
    let z_pred = r#"
use std/meta

pub meta fn is_rec_explicit<U>() -> bool {
    meta match <U> {
        <.{ .. }> -> Meta::is_flat<U>(<U>)
        _ -> false
    }
}

pub meta fn is_rec_inferred<U>(t: type<U>) -> bool {
    meta match t {
        <.{ .. }> -> Meta::is_flat<U>(<U>)
        _ -> false
    }
}

pub type fn IsFlatRecord<T> -> bool { is_rec_explicit<T>() }

pub type fn IsFlatRecordInferred<T> -> bool { is_rec_inferred(<T>) }
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.entry = std::path::PathBuf::from("pkg/a_main.ril");
    pkg.insert(
        std::path::PathBuf::from("pkg/a_main.ril"),
        a_main.as_bytes().to_vec(),
    );
    pkg.insert(
        std::path::PathBuf::from("pkg/z_pred.ril"),
        z_pred.as_bytes().to_vec(),
    );
    let checked = Driver.check(&pkg, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected cross-file generic meta fn in type lambda to succeed regardless of file order, got: {:?}",
        checked.result.diagnostics
    );
}

#[test]
fn native_nogc_aot_safe_decl_c_and_compile_time_guards() -> Result<(), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let ril_src = r#"
use std/ffi
use std/fd
use std/number_text
use std/sys

ffi(c) Host {
    ref fn sum_bytes(ref buf: Sys::Buffer<U8>) @no(all) -> U32
    fn checked_score(mode |> U32) @no(io, panic, abort, diverge) -> !<0..=100, Ffi::Fault>
    mut fn mutate_buf(mut buf: Sys::Buffer<U8>, fail: bool) @no(io, panic, abort, diverge) -> !<(), Ffi::Fault>
    fn open_box(val |> I32) @io @no(panic, abort, diverge) -> new !<Ffi::Handle, Ffi::Fault>
    ref fn read_box(ref h: Ffi::Handle) @io @no(panic, abort, diverge) -> !<I32, Ffi::Fault>
    ref fn close_box(ref h: Ffi::Handle) @io @no(panic, abort, diverge) -> !<(), Ffi::Fault>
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
        let b1 = bit(Host::sum_bytes(ref buf) == 40, 1)
        let b2 = bit(match Host::checked_score(0) {
            Ok(v) -> v == 42
            Err(_) -> false
        }, 2)
        let b4 = bit(match Host::checked_score(1) {
            Err(Ffi::Fault::OutOfRange) -> true
            _ -> false
        }, 4)
        let b8 = bit(match Host::mutate_buf(mut buf, true) {
            Err(Ffi::Fault::HostError(5)) ->
                len(ref buf) > 0 && buf[0] == 10
            _ -> false
        }, 8)
        let b16 = bit(match Host::mutate_buf(mut buf, false) {
            Ok(()) ->
                len(ref buf) > 0 && buf[0] == 99
            Err(_) -> false
        }, 16)
        let b_handle = match Host::open_box(77) {
            Ok(h) -> {
                let h1 = bit(Ffi::same_handle(h, h), 32)
                let h2 = bit(match Host::read_box(h) {
                    Ok(v) -> v == 77
                    Err(_) -> false
                }, 64)
                let h_close = bit(match Host::close_box(h) {
                    Ok(()) -> true
                    Err(_) -> false
                }, 0)
                let h3 = bit(match Host::read_box(h) {
                    Err(Ffi::Fault::InvalidHandle) -> true
                    _ -> false
                }, 128)
                h1 + h2 + h3 + h_close
            }
            Err(_) -> 0
        }
        let bh_u16 = if b_handle >= 0 && b_handle <= 65535 { b_handle } else { 0 }
        let mask = b1 + b2 + b4 + b8 + b16 + bh_u16
        emit_u32(mask)
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
}
"#;
    let ffi_c = r#"
#include "main.decl.h"
#include <stdlib.h>

#define BOX_TAG UINT32_C(0xBEEF)

uint32_t host_sum_bytes(RilSlice_u8 buf) {
    uint32_t acc = 0;
    for (size_t i = 0; i < buf.len; i++) acc += buf.ptr[i];
    return acc;
}

RilResult_i64 host_checked_score(uint32_t mode) {
    RilResult_i64 r = { true, mode == 1u ? 200 : 42, { RIL_FAULT_OUT_OF_RANGE, 0 } };
    return r;
}

RilResult_unit host_mutate_buf(RilMutSlice_u8 buf, bool fail) {
    RilResult_unit r = { !fail, 0, { RIL_FAULT_HOST_ERROR, 5 } };
    if (buf.len > 0u) buf.ptr[0] = 99u;
    return r;
}

RilResult_handle host_open_box(int32_t val) {
    RilResult_handle r = { false, { 0u, 0u }, { RIL_FAULT_OUT_OF_MEMORY, 0 } };
    int32_t *p = (int32_t *)malloc(sizeof(int32_t));
    if (p == NULL) return r;
    *p = val;
    RilFfiHandle h = ril_ffi_handle_alloc(p, BOX_TAG);
    if (h.gen == 0u) { free(p); return r; }
    r.ok = true;
    r.value = h;
    return r;
}

RilResult_i32 host_read_box(RilFfiHandle h) {
    int32_t *p = (int32_t *)ril_ffi_handle_get(h, BOX_TAG);
    if (p == NULL) {
        RilResult_i32 r = { false, 0, { RIL_FAULT_INVALID_HANDLE, 0 } };
        return r;
    }
    RilResult_i32 r = { true, *p, { RIL_FAULT_OUT_OF_RANGE, 0 } };
    return r;
}

RilResult_unit host_close_box(RilFfiHandle h) {
    int32_t *p = (int32_t *)ril_ffi_handle_take(h, BOX_TAG);
    if (p == NULL) {
        RilResult_unit r = { false, 0, { RIL_FAULT_INVALID_HANDLE, 0 } };
        return r;
    }
    free(p);
    RilResult_unit r = { true, 0, { RIL_FAULT_OUT_OF_RANGE, 0 } };
    return r;
}
"#;
    std::fs::write(dir.path().join("main.ffi.c"), ffi_c).map_err(|e| e.to_string())?;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.entry = dir.path().join("main.ril");
    pkg.insert(pkg.entry.clone(), ril_src.as_bytes().to_vec());

    let exe = dir.path().join("decl_c_native");
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("native nogc decl c AOT failed: {diags:#?}"))?;
    let out = Command::new(&exe)
        .output()
        .map_err(|e| format!("run decl_c_native: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "decl_c_native failed ({:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    // 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 = 255
    assert_eq!(out.stdout, b"255\n");

    // Verify negative compile-time guards on `decl c`:
    // 1. `@no(panic)` on refined non-Result return is rejected with E0912.
    let bad_no_panic = r#"
ffi(c) Bad {
    fn bad() @no(io, panic) -> 0..=100
}
fn main() -> () { let _ = Bad::bad() }
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Bin);
    bad_pkg.insert(bad_pkg.entry.clone(), bad_no_panic.as_bytes().to_vec());
    let chk = Driver.check(&bad_pkg, Stage::Access);
    assert!(
        chk.result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0912)),
        "expected E0912 for @no(panic) on refined non-Result decl c, got: {:?}",
        chk.result.diagnostics
    );

    // 2. `@Ffi::Async` on `decl c` is rejected with E0912.
    let bad_async = r#"
use std/ffi
ffi(c) Bad {
    fn bad() @io @Ffi::Async -> ()
}
fn main() -> () {}
"#;
    let mut async_pkg = VirtualPackage::new(Unit::Bin);
    async_pkg.insert(async_pkg.entry.clone(), bad_async.as_bytes().to_vec());
    let chk2 = Driver.check(&async_pkg, Stage::Type);
    assert!(
        chk2.result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0912)),
        "expected E0912 for @Ffi::Async on decl c, got: {:?}",
        chk2.result.diagnostics
    );
    Ok(())
}

#[test]
fn match_type_refined_aliases_and_unified_buffer_len() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

meta fn tag_of<T>() -> int {
    match <T> {
        <U8> -> 1
        <U16> | <I16> -> 2
        <int> -> 3
        _ -> 0
    }
}

ref fn check_len(ref buf: Sys::Buffer<U8>) @no(gc, panic, abort, diverge) -> 0..=1000
where
    Len<buf> == 4
{
    let n = len(ref buf)
    let first = buf[0]
    let checked |> U8 = first
    n * 10 + checked
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let a = meta(tag_of<U8>())
    let b = meta(tag_of<U16>())
    let c = meta(tag_of<I16>())
    let d = meta(tag_of<int>())
    let e = meta(tag_of<U32>())
    let f = meta(tag_of<f64>())
    let Ok(buf) = Sys::Buffer::alloc<U8>(4, 7) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    let total = a + b * 10 + c * 100 + d * 1000 + e * 10000 + f * 100000 + check_len(ref buf)
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    if 0 <= total && total <= 4294967295 {
        match NumberText::write_u32(mut out, total) {
            Ok(n) -> {
                let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
                let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
            }
            Err(_) -> ()
        }
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp.path().join(format!(
        "match_type_and_buf_len{}",
        std::env::consts::EXE_SUFFIX
    ));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    // a=1, b=2, c=2, d=3, e=3 (U32 falls through to <int>), f=0, check_len = 4*10+7 = 47
    // total = 1 + 20 + 200 + 3000 + 30000 + 0 + 47 = 33268
    assert_eq!(output.stdout, b"33268\n");
    Ok(())
}

#[test]
fn file_level_no_gc_proof_bridges_and_nostd_tiny_binary() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

@no(gc)

meta let STEP: int = 2

ref fn check_prefix(ref buf: Sys::Buffer<U8>, n |> U62, pos |> 0..n) -> bool
where n <= len(ref buf) {
    let needle = bytes"RI"
    let m = len(needle)
    if n - pos < m {
        return false
    }
    -- Relational SmallInt proof: `j <= n - (m - i)` with `n <= U62` proves `j + 1 <= U62`
    loop 0..m as i, pos as j |> U62
    where j <= n - (m - i) {
        if buf[j] != needle[i] {
            return false
        }
        recur(i + 1, j + 1)
    } else {
        true
    }
}

fn pick_code(flag: bool, a |> U8, b |> I8) -> int {
    -- `if` joins `U8` (0..=255) and `I8` (-128..=127) cleanly to `-128..=255` + meta let STEP
    let v = if flag { a } else { b }
    v + STEP
}

fn main() @io -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U8>(4, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    buf[0] = 'R'
    buf[1] = 'I'
    let matched = check_prefix(ref buf, 4, 0)
    let code = pick_code(matched, 40, -10)
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    if in(code, 0..=4294967295) {
        match NumberText::write_u32(mut out, code) {
            Ok(n) -> {
                let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
                let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
            }
            Err(_) -> ()
        }
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp.path().join(format!(
        "file_level_nogc_tiny{}",
        std::env::consts::EXE_SUFFIX
    ));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    assert_eq!(output.stdout, b"42\n");
    if cfg!(target_os = "linux") {
        let size = std::fs::metadata(&exe)
            .map_err(|err| err.to_string())?
            .len();
        assert!(
            size < 256 * 1024,
            "no_std nogc binary with static bytes should be tiny (< 256 KiB), got {size} bytes"
        );
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            assert!(syms.contains("lrt_core_finish"));
            assert!(!syms.contains("lrt_create"));
        }
    }

    // Verify file-level `@no(gc)` rejects GC allocation inside a GC-mode package too.
    let bad_gc = r#"
@no(gc)

fn oops(x: int) -> new []int {
    [x]
}
"#;
    let mut gc_pkg = VirtualPackage::new(Unit::Lib);
    gc_pkg.insert(gc_pkg.entry.clone(), bad_gc.as_bytes().to_vec());
    let diags = Driver
        .check(&gc_pkg, lang_session::Stage::Access)
        .result
        .diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
        "expected E0628, got: {diags:#?}"
    );

    // Verify misplaced file-level `@no(gc)` after a declaration fails E0120.
    let bad_pos = r#"
fn ok() -> int { 1 }
@no(gc)
"#;
    let mut pos_pkg = VirtualPackage::new(Unit::Lib);
    pos_pkg.insert(pos_pkg.entry.clone(), bad_pos.as_bytes().to_vec());
    let pos_diags = Driver
        .check(&pos_pkg, lang_session::Stage::Parse)
        .result
        .diagnostics;
    assert!(
        pos_diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0120)),
        "expected E0120, got: {pos_diags:#?}"
    );
    Ok(())
}

#[test]
fn flat_composites_sret_derive_recur_swap_and_mixed_gc_boundary() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/number_text
use std/sys

type Point = .{ x: int |> U32, y: int |> U32, w: f64 }

fn make_pair(a |> U32, b |> U8) -> (int |> U32, int |> U8) {
    let next = if a < 100000 { a + 1 } else { a }
    (next, b)
}

fn maybe_double(v |> U32) -> ?(int |> U32) {
    if v < 1000 { Some(v * 2) } else { None }
}

fn parse_point(ok: bool, x |> U32, y |> U32) -> !<Point, int |> U8> {
    if ok {
        Ok(.{ x, y, w: 2.5 })
    } else {
        Err(7)
    }
}

fn nested_pt(ok: bool, x |> U32, y |> U32) -> ?Point {
    if ok {
        Some(.{ x, y, w: 1.5 })
    } else {
        None
    }
}

fn move_point(base: Point, dx |> U32) -> Point {
    derive base {
        base.x = if base.x <= 100000 && dx <= 100000 { base.x + dx } else { base.x }
    }
}

fn swap_points(p1: Point, p2: Point, steps |> U8) -> Point {
    loop p1 as a, p2 as b, steps as n {
        if n == 0 {
            a
        } else {
            recur(b, a, n - 1)
        }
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
    let (pa, pb) = make_pair(9, 5)
    let doubled = match maybe_double(15) {
        Some(v) -> if 0 <= v && v <= 4294967295 { v } else { 0 }
        None -> 0
    }
    let pt_ok = match parse_point(true, 10, 20) {
        Ok(p) -> p.x + p.y + (if p.w == 2.5 { 1 } else { 0 })
        Err(_) -> 0
    }
    let pt_err = match parse_point(false, 1, 2) {
        Ok(_) -> 0
        Err(code) -> if 0 <= code && code <= 255 { code } else { 0 }
    }
    let base = match nested_pt(true, 3, 4) {
        Some(p) -> p
        None -> .{ x: 0, y: 0, w: 0.0 }
    }
    let moved = move_point(base, 10)
    let derive_ok = base.x + moved.x
    let swapped = swap_points(.{ x: 11, y: 0, w: 0.0 }, .{ x: 22, y: 0, w: 0.0 }, 3)

    var prev: Point = .{ x: 1, y: 0, w: 0.0 }
    var sum = 0
    per 0..3 as _ {
        let cur = move_point(prev, 2)
        if in(sum, 0..=100000) {
            sum += prev.x + cur.x
        }
        prev = cur
    }

    -- Expected: pa(10) + pb(5) + doubled(30) + pt_ok(31) + pt_err(7)
    --   + derive_ok(3+13=16) + swapped.x(22) + sum((1+3)+(3+5)+(5+7)=24) = 145
    let s1 = pa + pb + doubled
    let s2 = pt_ok + pt_err + derive_ok
    let total = if in(s1, 0..=100000) && in(s2, 0..=100000) && in(sum, 0..=100000) {
        s1 + s2 + swapped.x + sum
    } else {
        0
    }
    if in(total, 0..=4294967295) {
        emit_u32(total)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("flat_sret_nogc{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    assert_eq!(output.stdout, b"145\n");
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            assert!(syms.contains("lrt_core_finish"));
            assert!(!syms.contains("lrt_create"));
        }
    }

    // Also verify mixed GC caller calling `@no(gc)` flat-sret helpers seamlessly!
    let mixed_source = r#"
use std/io

type Point = .{ x: int |> U32, y: int |> U32, w: f64 }

fn make_pt(x |> U32, y |> U32) @no(gc) -> Point {
    .{ x, y, w: 3.5 }
}

fn opt_pt(ok: bool) @no(gc) -> ?Point {
    if ok { Some(make_pt(7, 8)) } else { None }
}

fn main() @io -> () {
    let p1 = make_pt(10, 20)
    let p2 = match opt_pt(true) {
        Some(p) -> p
        None -> .{ x: 0, y: 0, w: 0.0 }
    }
    let arr = [p1, p2]
    let bonus = if p1.w == 3.5 && p2.w == 3.5 { 1 } else { 0 }
    with Io::host()
    Io::println("{arr[0].x + arr[0].y + arr[1].x + arr[1].y + bonus}")
}
"#;
    let mut gc_pkg = VirtualPackage::new(Unit::Bin);
    gc_pkg.insert(gc_pkg.entry.clone(), mixed_source.as_bytes().to_vec());
    let gc_exe = tmp.path().join(format!(
        "flat_sret_mixed_gc{}",
        std::env::consts::EXE_SUFFIX
    ));
    Driver
        .compile_aot(&gc_pkg, &gc_exe)
        .map_err(|diags| format!("mixed GC compile failed: {diags:#?}"))?;
    let mut gc_cmd = Command::new(&gc_exe);
    let out = run_worker(&mut gc_cmd).map_err(|err| err.to_string())?;
    assert!(out.status.success());
    assert_eq!(out.stdout, b"46\n");
    Ok(())
}

#[test]
fn zero_gc_escaping_closures_defunctionalize_and_eff_fn() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/number_text
use std/sys

type Point = .{ x: int |> U32, y: int |> U32 }

eff Lookup {
    fn find(k |> U32) -> ?(int |> U32)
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

fn make_point_fn(x |> U32) -> fn(int |> U32) @no(gc) -> Point {
    \y -> .{ x, y }
}

fn apply_u32(f: fn(int |> U32) @no(gc) -> U32, v |> U32) -> U32 {
    f(v)
}

fn apply_mut(f: fn(int |> U32) @no(gc) &.. -> ()) -> () {
    f(10)
    f(20)
}

fn lookup_sum(k |> U32) @Lookup -> U32 {
    match Lookup::find(k) {
        Some(v) -> if in(v, 0..=4294967295) { v } else { 0 }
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
    let g = pick(true, 3, 5)
    let h = pick(false, 3, 5)
    let mk = make_point_fn(7)

    let r1 = apply_u32(f, 5)          -- 15
    let r2 = g(4)                     -- 7
    let r3 = h(4)                     -- 17
    let pt = mk(9)                    -- {7, 9} -> 16

    var acc = 0
    apply_mut(\d -> {
        if in(acc, 0..=100000) && d <= 1000 {
            acc += d
        }
    })                                -- 30

    let eff_val = {
        with Lookup::find = \k -> if k < 100 { Some(k + 5) } else { None }
        let e1 = lookup_sum(10)
        let e2 = lookup_sum(200)
        e1 + e2
    }                                 -- 15

    -- Expected: 15 + 7 + 17 + 16 + 30 + 15 = 100
    let s1 = r1 + r2 + r3
    let total = if in(s1, 0..=100000) && in(acc, 0..=100000) && in(eff_val, 0..=100000) {
        s1 + pt.x + pt.y + acc + eff_val
    } else {
        0
    }
    if in(total, 0..=4294967295) {
        emit_u32(total)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp.path().join(format!(
        "defunc_closures_nogc{}",
        std::env::consts::EXE_SUFFIX
    ));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    assert_eq!(output.stdout, b"100\n");
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            assert!(syms.contains("lrt_core_finish"));
            assert!(!syms.contains("lrt_create"));
        }
    }

    // Negative check: escaping mutable closure factory must be rejected with E0628 in `@no(gc)`.
    let bad_shared_closure = r#"
@no(gc)

fn make_counter() -> new fn(int |> U32) @no(gc) &up -> int {
    let ^mut box_n = .{ n: 0 }
    \d -> {
        if 0 <= box_n.n && box_n.n <= 1000 && d <= 1000 {
            box_n.n += d
        }
        box_n.n
    }
}
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Lib);
    bad_pkg.insert(
        bad_pkg.entry.clone(),
        bad_shared_closure.as_bytes().to_vec(),
    );
    let diags = Driver
        .check(&bad_pkg, lang_session::Stage::Access)
        .result
        .diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
        "expected E0628 for escaping mutable closure in @no(gc), got: {diags:#?}"
    );
    Ok(())
}

#[test]
fn abort_only_ctl_runs_zero_gc_with_lifo_defer_and_rejects_resumable_ctl() -> Result<(), String> {
    let source = r#"
@no(gc)

use std/fd
use std/number_text
use std/sys

eff Bail {
    fn fail(code |> U8) @ctl -> never
}

fn check_val(v |> U8) @Bail -> () {
    if v > 50 {
        Bail::fail(v)
    }
}

mut fn run_case(v |> U8, mut trace: Sys::Buffer<U8>) @io -> U8 {
    with @ctl Bail::fail = \code -> code
    let Ok(scratch) = Sys::Buffer::alloc<U8>(4, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(scratch)
    defer {
        if len(ref trace) >= 2 {
            trace[1] = 20
        }
    }
    defer {
        if len(ref trace) >= 2 {
            trace[0] = 10
        }
    }
    check_val(v)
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
    let Ok(mut tr1) = Sys::Buffer::alloc<U8>(2, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(tr1)
    let r1 = run_case(77, mut tr1)

    let Ok(mut tr2) = Sys::Buffer::alloc<U8>(2, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(tr2)
    let r2 = run_case(12, mut tr2)

    -- Expected: r1(77) + tr1[0](10) + tr1[1](20) + r2(12) + tr2[0](10) + tr2[1](20) = 149
    let t1 = if len(ref tr1) >= 2 { tr1[0] + tr1[1] } else { 0 }
    let t2 = if len(ref tr2) >= 2 { tr2[0] + tr2[1] } else { 0 }
    let total = r1 + t1 + r2 + t2
    if in(total, 0..=4294967295) {
        emit_u32(total)
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("abort_ctl_nogc{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "binary failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    assert_eq!(output.stdout, b"149\n");
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            assert!(syms.contains("lrt_core_finish"));
            assert!(!syms.contains("lrt_create"));
        }
    }

    // Negative check: non-tail-resumable `ctl` (which genuinely requires a coroutine stack)
    // MUST still fail E0628 in `@no(gc)` (whereas strictly tail-resumptive `Ctl::resume(k, ...)` runs
    // zero-stack without GC).
    let resumable_ctl = r#"
@no(gc)

eff Yield {
    fn emit(x |> U8) @ctl -> U8
}

fn bad() -> U8 {
    with @ctl Yield::emit = \x, k -> {
        let r = Ctl::resume(k, x)
        if r < 255 { r + 1 } else { r }
    }
    Yield::emit(5)
}
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Lib);
    bad_pkg.insert(bad_pkg.entry.clone(), resumable_ctl.as_bytes().to_vec());
    let diags = Driver
        .check(&bad_pkg, lang_session::Stage::Access)
        .result
        .diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
        "expected E0628 for non-tail-resumable ctl in @no(gc), got: {diags:#?}"
    );
    Ok(())
}

#[test]
fn use_no_syntax_and_manifest_no_unification() -> Result<(), String> {
    // 1. `pub @no(gc)` fails E0120 and removed `use @no(gc)` fails E0208 (invalid import path).
    for (bad_src, expected) in [
        (
            "pub @no(gc)\nfn f() -> int { 1 }\n",
            lang_source::diag::Code::E0120,
        ),
        (
            "use @no(gc)\nfn f() -> int { 1 }\n",
            lang_source::diag::Code::E0208,
        ),
    ] {
        let mut pkg = VirtualPackage::new(Unit::Lib);
        pkg.insert(pkg.entry.clone(), bad_src.as_bytes().to_vec());
        let diags = Driver
            .check(&pkg, lang_session::Stage::Parse)
            .result
            .diagnostics;
        assert!(
            diags.iter().any(|d| d.code == Some(expected)),
            "expected {expected:?} for `{bad_src}`, got: {diags:#?}"
        );
    }

    // 2. `ril.toml` `no = [...]` supports built-in lowercase atoms + `all`, rejects Ril aliases.
    let m1 =
        lang_driver::parse_manifest("[package]\nname = \"p\"\nno = [\"gc\", \"io\", \"panic\"]\n")?;
    assert!(m1.no.gc && m1.no.io && m1.no.panic && !m1.no.abort && !m1.no.diverge);
    let m_all = lang_driver::parse_manifest("[package]\nname = \"p\"\nno = [\"all\"]\n")?;
    assert_eq!(m_all.no, NoProfile::ALL);
    assert!(
        lang_driver::parse_manifest("[package]\nname = \"p\"\nno = [\"CustomAlias\"]\n").is_err(),
        "manifest `no` must reject Ril-level Eff aliases"
    );
    assert!(
        lang_driver::parse_manifest(
            "[package]\nname = \"p\"\nno = [\"gc\"]\n[test]\ngc_stress = true\n"
        )
        .is_err(),
        "manifest must reject gc_stress when gc is in no"
    );

    // 3. Package-level `no = ["io"]` rejects `@io` on `main` with E0628.
    let io_src =
        "use std/io\nfn main() @io -> () {\n    with Io::host()\n    Io::println(\"hi\")\n}\n";
    let mut io_pkg = VirtualPackage::new(Unit::Bin);
    io_pkg.no = NoProfile::parse_csv("io")?;
    io_pkg.insert(io_pkg.entry.clone(), io_src.as_bytes().to_vec());
    let io_diags = Driver
        .check(&io_pkg, lang_session::Stage::Access)
        .result
        .diagnostics;
    assert!(
        io_diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
        "expected E0628 for @io in no = [\"io\"] package, got: {io_diags:#?}"
    );

    // 4. Package-level `no = ["diverge"]` rejects unproved `recur @diverge` on `main`.
    let div_src = "fn main() -> () {\n    loop @diverge {\n        recur()\n    }\n}\n";
    let mut div_pkg = VirtualPackage::new(Unit::Bin);
    div_pkg.no = NoProfile::parse_csv("diverge")?;
    div_pkg.insert(div_pkg.entry.clone(), div_src.as_bytes().to_vec());
    let div_diags = Driver
        .check(&div_pkg, lang_session::Stage::Access)
        .result
        .diagnostics;
    assert!(
        div_diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
        "expected E0628 for diverge in no = [\"diverge\"] package, got: {div_diags:#?}"
    );

    // 5. `no = ["io", "panic"]` is allowed on `js/node` (only `"gc"` is native/C-only).
    assert!(
        CompileTarget::JsNode
            .validate_no(NoProfile::parse_csv("io,panic")?)
            .is_ok()
    );

    // 6. `inspect_stdlib` classifies 4-state memory tiers (`no_alloc`, `alloc`, `poly`, `gc`),
    //    and core zero-GC stdlib modules (`math`, `sys`, `par`, `ring` ops, `sync` Mutex/Channel)
    //    have zero `@gc` functions.
    let compiler = lang_driver::Compiler::default();
    let math_report = compiler.inspect_stdlib(Some("math"), NoProfile::NONE, &[])?;
    assert!(!math_report.functions.is_empty());
    assert!(
        math_report
            .functions
            .iter()
            .all(|f| f.gc_class == "no_alloc" && !f.may_gc),
        "std/math must be 100% no_alloc: {:#?}",
        math_report.functions
    );
    let sys_report = compiler.inspect_stdlib(Some("sys"), NoProfile::NONE, &[])?;
    assert!(
        sys_report.functions.iter().all(|f| f.gc_class != "gc"),
        "std/sys must have zero @gc functions"
    );
    assert!(
        sys_report
            .functions
            .iter()
            .any(|f| f.sym == "Sys::Buffer::alloc" && f.gc_class == "alloc")
    );
    assert!(
        sys_report
            .functions
            .iter()
            .any(|f| f.sym == "Sys::Arena::scoped" && f.gc_class == "alloc")
    );
    assert!(
        sys_report
            .functions
            .iter()
            .any(|f| f.sym == "Sys::Arena::fixed" && f.gc_class == "no_alloc")
    );
    let par_report = compiler.inspect_stdlib(Some("parallel"), NoProfile::NONE, &[])?;
    assert!(
        par_report.functions.iter().all(|f| f.gc_class != "gc"),
        "std/par must have zero @gc functions"
    );
    let sync_report = compiler.inspect_stdlib(Some("sync"), NoProfile::NONE, &[])?;
    assert!(
        sync_report
            .functions
            .iter()
            .filter(|f| !f.sym.starts_with("Sync::SharedCell::"))
            .all(|f| f.gc_class != "gc"),
        "std/sync Mutex/Channel/host must have zero @gc functions"
    );
    assert!(
        sync_report
            .functions
            .iter()
            .any(|f| f.sym == "Sync::Mutex::scoped" && f.gc_class == "alloc")
    );
    assert!(
        sync_report
            .functions
            .iter()
            .any(|f| f.sym == "Sync::SharedCell::create" && f.gc_class == "gc")
    );
    let aio_report = compiler.inspect_stdlib(Some("async_io"), NoProfile::NONE, &[])?;
    assert!(
        aio_report
            .functions
            .iter()
            .filter(|f| f.sym != "AsyncIo::simulate")
            .all(|f| f.gc_class != "gc"),
        "std/async_io host/op APIs must have zero @gc functions"
    );
    let int_nogc = compiler.inspect_stdlib(Some("int"), NoProfile::NOGC, &[])?;
    assert!(
        int_nogc
            .functions
            .iter()
            .any(|f| f.sym == "Int::clamp" && f.gc_class == "no_alloc")
    );
    assert!(!int_nogc.functions.iter().any(|f| f.sym == "Int::parse"));
    let options_report = compiler.inspect_stdlib(Some("option"), NoProfile::NONE, &[])?;
    assert!(
        options_report
            .functions
            .iter()
            .any(|f| f.sym == "Option::map" && f.gc_class == "poly")
    );
    let fs_report = compiler.inspect_stdlib(Some("fs"), NoProfile::NONE, &[])?;
    assert!(
        fs_report
            .functions
            .iter()
            .any(|f| f.sym == "Fs::read_bytes" && f.gc_class == "poly")
    );
    let bytes_nogc = compiler.inspect_stdlib(Some("bytes"), NoProfile::NOGC, &[])?;
    for sym in [
        "Bytes::matches_at",
        "Bytes::starts_with",
        "Bytes::ends_with",
        "Bytes::index_of",
        "Bytes::last_index_of",
        "Bytes::contains",
    ] {
        assert!(
            bytes_nogc
                .functions
                .iter()
                .any(|f| f.sym == sym && f.gc_class == "no_alloc"),
            "expected `{sym}` to be no_alloc in std/bytes"
        );
    }
    let array_report = compiler.inspect_stdlib(Some("array"), NoProfile::NONE, &[])?;
    assert!(
        array_report
            .functions
            .iter()
            .any(|f| f.sym == "Array::binary_search_by" && f.gc_class == "poly"),
        "expected Array::binary_search_by to be poly without bigint_overflow"
    );
    assert!(
        array_report
            .functions
            .iter()
            .any(|f| f.sym == "Array::repeat" && f.gc_class == "gc"),
        "expected Array::repeat to classify as gc (not poly)"
    );
    assert!(
        array_report
            .functions
            .iter()
            .any(|f| f.sym == "Array::map" && f.gc_class == "gc"),
        "expected Array::map to classify as gc (not poly)"
    );

    // 7. Zero-GC AOT execution of `Bytes` `ByteSeq` search helpers over `[N]U8` and `Sys::Buffer<U8>`.
    let bytes_src = r#"@no(gc)
use std/sys

fn main() @io -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U8>(6, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    buf[0] = 97
    buf[1] = 98
    buf[2] = 97
    buf[3] = 98
    buf[4] = 97
    buf[5] = 99
    let pat_ab: [2]U8 = [97, 98]
    let pat_ba: [2]U8 = [98, 97]
    let pat_ac: [2]U8 = [97, 99]
    let pat_zz: [2]U8 = [122, 122]

    let ok1 = Bytes::starts_with(ref buf, pat_ab)
    let ok2 = Bytes::ends_with(ref buf, pat_ac)
    let ok3 = Bytes::matches_at(ref buf, 2, pat_ab)
    let ok4 = Bytes::contains(ref buf, pat_ba) && !Bytes::contains(ref buf, pat_zz)
    let idx1 = Bytes::index_of(ref buf, pat_ba) ?? 99
    let idx2 = Bytes::last_index_of(ref buf, pat_ba) ?? 99
    let idx3 = Bytes::index_of(ref buf, pat_zz) ?? 77
    if !ok1 || !ok2 || !ok3 || !ok4 || idx1 != 1 || idx2 != 3 || idx3 != 77 {
        Sys::exit_immediate(1)
    }
    Sys::exit_immediate(0)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), bytes_src.as_bytes().to_vec());
    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("bytes_seq_nogc{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("bytes_seq_nogc AOT compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    assert!(
        output.status.success(),
        "bytes_seq_nogc exited with {:?}",
        output.status
    );
    Ok(())
}

#[test]
fn unboxed_u64_i64_nogc_aot_links_zero_gc_and_runs_exact() -> Result<(), String> {
    let src = r#"
@no(gc, panic, abort, diverge)
use std/bits
use std/endian
use std/sys

fn mix64(a |> U64, b |> U64) -> U64 {
    let mut xs: [4]U64 = [0, b, Bits::swap_bytes_u64(a), Bits::rotate_right_u64(b, 13)]
    xs[0] = a
    let s0 = Bits::wrapping_add_u64(xs[0], xs[1])
    let s1 = Bits::wrapping_mul_u64(s0, 0x9E3779B97F4A7C15)
    let c = Bits::count_ones_u64(s1) + Bits::leading_zeros_u64(xs[2]) + Bits::trailing_zeros_u64(xs[3])
    let x = Bits::wrapping_add_u64(macro(bits { integer xor {s1} {xs[2]} }), c)
    let mut raw: [8]U8 = [per 0..8 as _ -> 0]
    Endian::write_u64_be(mut raw, 0, x)
    Endian::read_u64_be(ref raw, 0)
}

fn main() @io -> () {
    let a |> U64 = 0xFEDCBA9876543210
    let b |> U64 = 0x0123456789ABCDEF
    let got = mix64(a, b)
    let expected |> U64 = meta {
        let s0 = Bits::wrapping_add_u64(0xFEDCBA9876543210, 0x0123456789ABCDEF)
        let s1 = Bits::wrapping_mul_u64(s0, 0x9E3779B97F4A7C15)
        let bs = Bits::swap_bytes_u64(0xFEDCBA9876543210)
        let r = Bits::rotate_right_u64(0x0123456789ABCDEF, 13)
        let c = Bits::count_ones_u64(s1) + Bits::leading_zeros_u64(bs) + Bits::trailing_zeros_u64(r)
        Bits::wrapping_add_u64(macro(bits { integer xor {s1} {bs} }), c)
    }
    let min_i64 |> I64 = -9223372036854775808
    let shifted = macro(bits { integer shift_right {min_i64} 3 })
    if got != expected || shifted != -1152921504606846976 {
        Sys::exit_immediate(1)
    }
    Sys::exit_immediate(0)
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("u64_nogc_aot{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("u64_nogc_aot AOT compile failed: {diags:?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    assert!(
        output.status.success(),
        "u64_nogc_aot exited with {:?}",
        output.status
    );
    if cfg!(target_os = "linux") {
        let nm = Command::new("nm")
            .arg(&exe)
            .output()
            .map_err(|err| format!("nm failed: {err}"))?;
        if nm.status.success() {
            let syms = String::from_utf8_lossy(&nm.stdout);
            for forbidden in ["lrt_create", "lrt_box_u64", "immix", "num_bigint"] {
                assert!(
                    !syms.contains(forbidden),
                    "u64 nogc AOT binary must not link `{forbidden}`"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn equal_flat_sums_packed_arrays_zero_len_buf_fmt_and_polymorphic_io() -> Result<(), String> {
    let nogc_src = r#"
@no(gc, panic, abort, diverge)
use std/meta
use std/fd
use std/number_text
use std/sys

type sum Shape {
    Dot
    Circle(f64)
    Rect(f64, f64)
}

fn make_shape(kind |> U8) -> Shape {
    match kind {
        0 -> Shape::Dot
        1 -> Shape::Circle(3.0)
        _ -> Shape::Rect(4.0, 5.0)
    }
}

fn shape_area(s: Shape) -> f64 {
    match s {
        Shape::Dot -> 0.0
        Shape::Circle(r) -> r * r
        Shape::Rect(w, h) -> w * h
    }
}

fn main() @io -> () {
    -- Equal flat layout for non-recursive user sums
    let sum_flat = meta(Meta::is_flat(<Shape>))
    let sum_sz = meta(Meta::size_of(<Shape>))
    let sum_al = meta(Meta::align_of(<Shape>))
    let a1 = shape_area(make_shape(1))
    let a2 = shape_area(make_shape(2))
    let a0 = shape_area(make_shape(0))
    if !sum_flat || sum_sz != 24 || sum_al != 8 || a1 != 9.0 || a2 != 20.0 || a0 != 0.0 {
        Sys::exit_immediate(1)
    }

    -- Large 4096-byte stack array (breaks old 512 limit)
    let mut big: [4096]U8 = [per 0..4096 as _ -> 7]
    big[0] = 42
    big[4095] = 99
    if big[0] != 42 || big[2048] != 7 || big[4095] != 99 {
        Sys::exit_immediate(2)
    }

    -- n == 0 Sys::Buffer<U64> and Sys::Buffer<I64> + resize 0 -> 2 -> 0
    let Ok(mut b64) = Sys::Buffer::alloc<U64>(0, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b64)
    if len(ref b64) != 0 {
        Sys::exit_immediate(3)
    }
    if !Sys::Buffer::resize(mut b64, 2, 0xFEDCBA9876543210) {
        Sys::exit_immediate(4)
    }
    if len(ref b64) != 2 || b64[0] != 0xFEDCBA9876543210 || b64[1] != 0xFEDCBA9876543210 {
        Sys::exit_immediate(5)
    }
    b64[1] = 12345678901234567890
    if b64[1] != 12345678901234567890 {
        Sys::exit_immediate(6)
    }
    if !Sys::Buffer::resize(mut b64, 0, 0) || len(ref b64) != 0 {
        Sys::exit_immediate(7)
    }

    let Ok(bi64) = Sys::Buffer::alloc<I64>(1, -9223372036854775808) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(bi64)
    if bi64[0] != -9223372036854775808 {
        Sys::exit_immediate(8)
    }

    -- Sys::Fmt write_u64 + parse_u32 + parse_u62 + BufferTooSmall + InvalidNumber
    let mut small: [3]U8 = [0, 0, 0]
    let small_err = match NumberText::write_u32(mut small, 1234) {
        Ok(_) -> false
        Err(Bytes::WriteError::BufferTooSmall) -> true
        Err(_) -> false
    }
    if !small_err {
        Sys::exit_immediate(9)
    }

    let mut fbuf: [24]U8 = [per 0..24 as _ -> 0]
    let u64_ok = match NumberText::write_u64(mut fbuf, 18446744073709551615) {
        Ok(n) -> n == 20 && fbuf[0] == '1' && fbuf[19] == '5'
        Err(_) -> false
    }
    let p32_ok = match NumberText::parse_u32(bytes"4294967295", 0, 10) {
        Ok(v) -> v == 4294967295
        Err(_) -> false
    }
    let p32_ovf = match NumberText::parse_u32(bytes"4294967296", 0, 10) {
        Ok(_) -> false
        Err(NumberText::ParseError::InvalidNumber) -> true
        Err(_) -> false
    }
    let p62_ok = match NumberText::parse_u62(bytes"4611686018427387903", 0, 19) {
        Ok(v) -> v == 4611686018427387903
        Err(_) -> false
    }
    if !u64_ok || !p32_ok || !p32_ovf || !p62_ok {
        Sys::exit_immediate(10)
    }

    -- Polymorphic Fd::write_bytes over bytes, [N]U8, and Sys::Buffer<U8>
    let _ = Result::to_option(Fd::write_stdout(bytes"OK:", 0, 3))
    let arr_out: [2]U8 = ['1', 'B']
    let _ = Result::to_option(Fd::write_stdout(arr_out, 0, 2))
    let Ok(b_nl) = Sys::Buffer::alloc<U8>(1, 10) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(b_nl)
    let _ = Result::to_option(Fd::write_stdout(ref b_nl, 0, 1))
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), nogc_src.as_bytes().to_vec());
    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("stage1b_nogc{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("stage1b_nogc compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "stage1b_nogc exited {:?}: stdout={:?} stderr={:?}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    assert_eq!(output.stdout, b"OK:1B\n");

    let gc_src = r#"
use std/io

ref fn sum_ints(ref xs: []int) -> int {
    let n = len(ref xs)
    loop 0..n as i, 0 as acc {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}

fn sorted_u8() -> new []U8 {
    let mut bs: []U8 = [200, 10, 50]
    Array::sort(mut bs)
    bs
}

fn sorted_i16() -> new []I16 {
    let mut is: []I16 = [-300, 500, -10]
    Array::sort(mut is)
    is
}

fn sorted_u32() -> new []U32 {
    let mut us: []U32 = [100000, 5, 42]
    Array::sort(mut us)
    us
}

fn main() @io -> () {
    let bs = sorted_u8()
    let is = sorted_i16()
    let us = sorted_u32()
    let s_u8 = sum_ints(bs)
    let s_i16 = sum_ints(is)
    let s_u32 = sum_ints(us)
    let eq_ok = bs == [10, 50, 200] && us == [5, 42, 100000]
    with Io::host()
    Io::println("{s_u8}|{s_i16}|{s_u32}|{eq_ok}")
}
"#;
    let mut gc_pkg = VirtualPackage::new(Unit::Bin);
    gc_pkg.insert(gc_pkg.entry.clone(), gc_src.as_bytes().to_vec());
    let gc_exe = tmp
        .path()
        .join(format!("stage1b_gc_packed{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&gc_pkg, &gc_exe)
        .map_err(|diags| format!("stage1b_gc_packed compile failed: {diags:#?}"))?;
    let mut gc_cmd = Command::new(&gc_exe);
    let gc_out = run_worker(&mut gc_cmd).map_err(|err| err.to_string())?;
    assert!(gc_out.status.success());
    assert_eq!(gc_out.stdout, b"260|190|100047|true\n");
    Ok(())
}

#[test]
fn nogc_aot_f32_math_packed_array_and_buffer() -> Result<(), String> {
    let source = r#"
use std/fd
use std/number_text
use std/sys

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let mut arr: [4]f32 = [0.0, 2.5, 3.5, 9.0]
    arr[0] = 1.0
    let s = Math::sqrt(arr[0] + arr[1] + arr[2] + arr[3])
    let Ok(mut buf) = Sys::Buffer::alloc<f32>(2, 1.5) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    buf[1] = s
    let sum = buf[0] + buf[1]
    -- 1.5 + 4.0 = 5.5 -> IEEE-754 f32 bits 0x40B00000 = 1085276160
    let bits = Float::to_bits_u32(sum)
    let Ok(mut out) = Sys::Buffer::alloc<U8>(16, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(out)
    match NumberText::write_u32(mut out, bits) {
        Ok(n) -> {
            let _ = Result::to_option(Fd::write_stdout(ref out, 0, n))
            let _ = Result::to_option(Fd::write_stdout(bytes"\n", 0, 1))
        }
        Err(_) -> ()
    }
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("nogc_f32{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("nogc_f32 compile failed: {diags:#?}"))?;

    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    assert!(
        output.status.success(),
        "nogc_f32 failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"1085276160\n");
    Ok(())
}

#[test]
fn arena_fixed_oom_cross_frame_lifo_defer_and_dual_arena_in_nogc_and_gc() -> Result<(), String> {
    // 1. `@no(Unbounded)` `Arena::fixed(mut backing)` + cross-frame OOM unwind + LIFO `defer`s + `Array::with_capacity`
    //    AND `Arena::scoped` + `as ref outer` + `Arena::in_region` dual-arena in `@no(gc)` AOT!
    let nogc_source = r#"
use std/fd
use std/number_text
use std/sys

type Pt = .{ x |> U32, y |> U32 }
type Log = .{ var a |> U8, var b |> U8, var c |> U8, var d |> U8 }

mut fn push_many(n |> U32, mut log: Log) @no(panic, abort, diverge) -> U32 {
    defer { log.b = 2 }
    let mut xs: []U32 = Array::with_capacity(n)
    per 0..n as i {
        Array::push(mut xs, i)
    }
    if len(ref xs) == n && n > 0 { xs[n - 1] } else { 0 }
}

mut fn outer_helper(n |> U32, mut log: Log) @no(panic, abort, diverge) -> U32 {
    defer { log.c = 3 }
    log.a = 1
    push_many(n, mut log)
}

fn run_fixed_ok() @no(alloc, ctl, block, panic, abort, diverge) -> !<U32, Sys::AllocError> {
    let mut backing: [512]U8 = [per 0..512 as _ -> 0]
    let mut log: Log = Log.{ var a: 0, var b: 0, var c: 0, var d: 0 }
    Sys::Arena::fixed(mut backing, \ref _ -> {
        let v = outer_helper(16, mut log)
        if log.a == 1 && log.b == 2 && log.c == 3 && v == 15 { v } else { 0 }
    })
}

mut fn run_fixed_oom(mut log: Log) @no(alloc, ctl, block, panic, abort, diverge) -> !<U32, Sys::AllocError> {
    let mut backing: [64]U8 = [per 0..64 as _ -> 0]
    Sys::Arena::fixed(mut backing, \ref _ -> {
        defer { log.d = 4 }
        outer_helper(64, mut log)
    })
}

fn run_dual_arena() @no(gc, panic, abort, diverge) -> !<U32, Sys::AllocError> {
    Sys::Arena::scoped(4096, \ref _ -> {
        let mut out_pts: []Pt = Array::with_capacity(8)
        let inner_res: !<Nat, Sys::AllocError> = Sys::Arena::scoped(512, \ref outer -> {
            let mut scratch: []U32 = Array::with_capacity(8)
            per 0..6 as i {
                Array::push(mut scratch, i * 10)
            }
            per scratch as v {
                Sys::Arena::in_region(ref outer, \-> {
                    let y |> U32 = if v < 1000 { v + 1 } else { 0 }
                    Array::push(mut out_pts, .{ x: v, y })
                })
            }
            len(ref scratch)
        })
        let sc_len = match inner_res {
            Ok(n) -> n
            Err(_) -> 0
        }
        if sc_len == 6 && len(ref out_pts) == 6 {
            let last = out_pts[5]
            if last.x <= 100 && last.y <= 100 { last.x + last.y } else { 0 }
        } else {
            0
        }
    })
}

fn main() @io @no(gc, panic, abort, diverge) -> () {
    let a = match run_fixed_ok() {
        Ok(v) -> v
        Err(_) -> 999
    }
    let mut log: Log = Log.{ var a: 0, var b: 0, var c: 0, var d: 0 }
    let b = match run_fixed_oom(mut log) {
        Err(Sys::AllocError::OutOfMemory) ->
            if log.a == 1 && log.b == 2 && log.c == 3 && log.d == 4 { 100 } else { 1 }
        _ -> 2
    }
    let c = match run_dual_arena() {
        Ok(v) -> v
        Err(_) -> 999
    }
    -- a=15, b=100, c=50+51=101 -> sum = 216
    let total = if a <= 1000 && b <= 1000 && c <= 1000 { a + b + c } else { 0 }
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
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), nogc_source.as_bytes().to_vec());

    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp.path().join(format!(
        "arena_fixed_oom_nogc{}",
        std::env::consts::EXE_SUFFIX
    ));
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("arena_fixed_oom_nogc compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
    assert!(
        output.status.success(),
        "arena_fixed_oom_nogc failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"216\n");

    // 2. GC-mode `Arena::scoped` + `as ref outer` + `Arena::in_region(ref outer)` + `Arena::fixed` OOM!
    let gc_source = r#"
use std/io
use std/sys

fn gc_dual_arena() -> new !<[]int, Sys::AllocError> {
    let mut keep: []int = Array::with_capacity(4)
    let inner = Sys::Arena::scoped(1024, \ref outer -> {
        let scratch: []U32 = [10, 20, 30]
        per scratch as x {
            Sys::Arena::in_region(ref outer, \-> {
                Array::push(mut keep, x + 1)
            })
        }
    })
    ^inner
    Ok(keep)
}

fn gc_fixed_oom() -> bool {
    let mut buf: [64]U8 = [per 0..64 as _ -> 0]
    let mut mark: .{ var flag |> U8 } = .{ var flag: 0 }
    let res = Sys::Arena::fixed(mut buf, \ref _ -> {
        defer { mark.flag = 7 }
        let mut xs: []U32 = Array::with_capacity(64)
        Array::push(mut xs, 1)
        len(ref xs)
    })
    match res {
        Err(Sys::AllocError::OutOfMemory) -> mark.flag == 7
        _ -> false
    }
}

fn main() @io -> () {
    let xs = match gc_dual_arena() {
        Ok(v) -> v
        Err(_) -> []
    }
    let oom_ok = gc_fixed_oom()
    with Io::host()
    Io::println("{len(xs)}:{xs == [11, 21, 31]}:{oom_ok}")
}
"#;
    let mut gc_pkg = VirtualPackage::new(Unit::Bin);
    gc_pkg.insert(gc_pkg.entry.clone(), gc_source.as_bytes().to_vec());
    let gc_exe = tmp
        .path()
        .join(format!("arena_dual_gc{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&gc_pkg, &gc_exe)
        .map_err(|diags| format!("arena_dual_gc compile failed: {diags:#?}"))?;
    let mut gc_cmd = Command::new(&gc_exe);
    let gc_out = run_worker(&mut gc_cmd).map_err(|err| err.to_string())?;
    assert!(
        gc_out.status.success(),
        "arena_dual_gc failed: {}",
        String::from_utf8_lossy(&gc_out.stderr)
    );
    assert_eq!(gc_out.stdout, b"3:true:true\n");
    Ok(())
}

#[test]
fn arena_horn_region_escape_and_invalid_usages_rejected() {
    let cases = [
        (
            "direct push to outer array inside inner arena without in_region",
            Code::E0608,
            r#"
use std/sys

fn main() -> () {
    let mut nodes: []U32 = []
    let res = Sys::Arena::scoped(1024, \ref _ -> {
        Array::push(mut nodes, 7)
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
    let _ = len(ref nodes)
}
"#,
        ),
        (
            "helper alloc_into_mut push to outer array without in_region",
            Code::E0608,
            r#"
use std/sys

mut fn push_one(mut dst: []U32, x |> U32) -> () {
    Array::push(mut dst, x)
}

fn main() -> () {
    let mut nodes: []U32 = []
    let res = Sys::Arena::scoped(1024, \ref _ -> {
        push_one(mut nodes, 9)
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
    let _ = len(ref nodes)
}
"#,
        ),
        (
            "region_to_return via plain let param leaks inner slice into outer",
            Code::E0608,
            r#"
use std/sys

type Holder = .{ items: []U32 }

fn wrap_items(items: []U32) -> Holder {
    .{ items }
}

fn main() -> () {
    let mut out: []Holder = []
    let res = Sys::Arena::scoped(1024, \ref outer -> {
        let inner: []U32 = [1, 2, 3]
        Sys::Arena::in_region(ref outer, \-> {
            Array::push(mut out, wrap_items(inner))
        })
    })
    match res {
        Ok(()) -> ()
        Err(_) -> ()
    }
    let _ = len(ref out)
}
"#,
        ),
        (
            "returning inner arena slice directly from Arena::scoped",
            Code::E0608,
            r#"
use std/sys

fn bad() -> new !<[]U32, Sys::AllocError> {
    Sys::Arena::scoped(1024, \ref _ -> {
        let xs: []U32 = [1, 2, 3]
        xs
    })
}

fn main() -> () {
    match bad() {
        Ok(_) -> ()
        Err(_) -> ()
    }
}
"#,
        ),
        (
            "escaping RegionToken out of Arena::scoped",
            Code::E0528,
            r#"
use std/sys

fn bad() -> !<Sys::RegionToken, Sys::AllocError> {
    Sys::Arena::scoped(1024, \ref outer -> outer)
}

fn main() -> () {
    match bad() {
        Ok(_) -> ()
        Err(_) -> ()
    }
}
"#,
        ),
        (
            "Arena::scoped rejected inside @no(alloc)",
            Code::E0628,
            r#"
use std/sys

fn bad() @no(alloc) -> !<U32, Sys::AllocError> {
    Sys::Arena::scoped(256, \ref _ -> 42)
}

fn main() -> () {
    match bad() {
        Ok(_) -> ()
        Err(_) -> ()
    }
}
"#,
        ),
    ];

    for (label, expected_code, source) in cases {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(expected_code)),
            "case `{label}` expected {expected_code:?}, got: {:#?}",
            checked.result.diagnostics
        );
    }
}

#[test]
fn native_unit_lib_and_cdylib_with_symbol_owned_handle_and_cfn() -> Result<(), String> {
    // 1. Static safety checks for `&no(up)` C callbacks (E0534), Ffi::OwnedHandle (E0625/E0549), and tightened is_total_c_type (E0628).
    let reject_cases = [
        (
            "capturing closure into &no(up) C callback",
            Code::E0534,
            r#"
use std/ffi

ffi(c) Host {
    fn apply(f: fn(U32) @no(gc, ctl, panic) &no(up) -> U32, x |> U32) @no(io, gc, ctl, panic) -> U32
}

fn main() -> () {
    let bias |> U32 = 5
    let cb: fn(U32) @no(gc, ctl, panic) &no(up) -> U32 = \x -> if x <= 100 && bias <= 100 { x + bias } else { 0 }
    let _ = Host::apply(cb, 10)
}
"#,
        ),
        (
            "leaking linear Ffi::OwnedHandle",
            Code::E0625,
            r#"
use std/ffi

type nom ResTag

ffi(c) Host {
    fn open_res() @io @no(panic, abort, diverge) -> !<Ffi::OwnedHandle<ResTag>, Ffi::Fault>
}

fn main() @io -> () {
    match Host::open_res() {
        Ok(h) -> { let _ = h }
        Err(_) -> ()
    }
}
"#,
        ),
        (
            "reusing consumed Ffi::OwnedHandle",
            Code::E0549,
            r#"
use std/ffi

type nom ResTag

ffi(c) Host {
    fn open_res() @io @no(panic, abort, diverge) -> !<Ffi::OwnedHandle<ResTag>, Ffi::Fault>
    fn close_res(h: Ffi::OwnedHandle<ResTag>) @io @no(panic, abort, diverge) -> ()
}

fn main() @io -> () {
    match Host::open_res() {
        Ok(h) -> {
            Host::close_res(h)
            Host::close_res(h)
        }
        Err(_) -> ()
    }
}
"#,
        ),
        (
            "bare @no(panic) decl c returning bool rejected",
            Code::E0912,
            r#"
ffi(c) Host {
    fn bad_flag(x |> U32) @no(io, panic) -> bool
}

fn main() -> () {
    let _ = Host::bad_flag(1)
}
"#,
        ),
    ];

    for (label, expected_code, source) in reject_cases {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(expected_code)),
            "FFI reject case `{label}` expected {expected_code:?}, got: {:#?}",
            checked.result.diagnostics
        );
    }

    // 2. E2E `--target native --unit lib` and `--unit cdylib` with `meta(Ffi::Symbol("..."))`
    //    and C entry slice alignment guard.
    let lib_src = r#"
@no(gc)
use std/bits
use std/ffi

meta[Ffi::Symbol::("ril_native_sum_u32")]
pub ref fn sum_u32(ref xs: []U32) @no(gc, ctl, panic) -> U32 {
    let n = len(ref xs)
    loop 0..n as i, 0 as acc
    where 0 <= acc && acc <= 0xFFFFFFFF {
        let next = Bits::wrapping_add_u32(acc, xs[i])
        recur(i + 1, next)
    } else {
        acc
    }
}
"#;
    let lib_src = format!("use std/sys\n{lib_src}");

    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let lib_dir = tmp.path().join("native_lib");
    let mut lib_pkg = VirtualPackage::new(Unit::Lib);
    lib_pkg.no = NoProfile::NOGC;
    lib_pkg.insert(lib_pkg.entry.clone(), lib_src.as_bytes().to_vec());
    let lib_artifacts = lang_driver::Compiler::default()
        .compile_native_library(&lib_pkg, &lib_dir, None, "sumlib", &[], None, false)
        .map_err(|diags| format!("compile_native_library(Lib) failed: {diags:#?}"))?;
    let header_text = std::fs::read_to_string(&lib_artifacts.header_path)
        .map_err(|e| format!("read header: {e}"))?;
    assert!(
        header_text.contains("ril_native_sum_u32"),
        "expected custom symbol in header:\n{header_text}"
    );
    assert!(lib_artifacts.rili_path.exists());

    // Link a C driver against the native staticlib `.a` and call `ril_native_sum_u32`.
    let c_driver = lib_dir.join("driver.c");
    std::fs::write(
        &c_driver,
        r#"
#include "sumlib.h"
#include <stdio.h>

int main(void) {
    uint32_t data[4] = { 10, 20, 30, 40 };
    RilSlice_u32 s = { .ptr = data, .len = 4 };
    uint32_t ans = ril_native_sum_u32(s);
    printf("%u\n", ans);
    return 0;
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let driver_exe = lib_dir.join("driver_bin");
    let cc_out = Command::new("cc")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            lib_dir.to_str().unwrap(),
            c_driver.to_str().unwrap(),
            lib_artifacts.dylib_path.to_str().unwrap(),
            "-lm",
            "-o",
            driver_exe.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("cc failed: {e}"))?;
    assert!(
        cc_out.status.success(),
        "C link against native lib failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_out = Command::new(&driver_exe)
        .output()
        .map_err(|e| format!("run driver_bin failed: {e}"))?;
    assert!(run_out.status.success());
    assert_eq!(run_out.stdout, b"100\n");

    // Also build `--target native --unit cdylib` and verify `.so` + `.h` + `.rili`.
    let cdylib_dir = tmp.path().join("native_cdylib");
    let mut cdylib_pkg = VirtualPackage::new(Unit::Cdylib);
    cdylib_pkg.no = NoProfile::NOGC;
    cdylib_pkg.insert(cdylib_pkg.entry.clone(), lib_src.as_bytes().to_vec());
    let cdylib_artifacts = lang_driver::Compiler::default()
        .compile_native_library(
            &cdylib_pkg,
            &cdylib_dir,
            None,
            "sumcdylib",
            &[],
            None,
            false,
        )
        .map_err(|diags| format!("compile_native_library(Cdylib) failed: {diags:#?}"))?;
    assert!(cdylib_artifacts.dylib_path.exists());
    assert!(cdylib_artifacts.header_path.exists());
    assert!(cdylib_artifacts.rili_path.exists());
    Ok(())
}

#[test]
fn nogc_aot_par_join_split_mut_atomic_mutex_and_channel_multicore() -> Result<(), String> {
    // 1. Native `--no gc` AOT multi-core: Parallel::join + Array::split_mut + Atomic contention
    //    + Mutex flat-record contention + Channel with flat records & linear Sys::Buffer<U8>.
    let nogc_src = r#"
@no(gc)
use std/parallel
use std/sync
use std/bits
use std/fd
use std/number_text
use std/sys

type Counter = .{ var total |> U64, var hits |> U32 }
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

ref fn bump_atomic(ref a: Sys::Atomic<U64>, n |> U32) @Sync @no(alloc, ctl, block, panic, abort, diverge) -> U32 {
    loop 0..n as i {
        let _ = Sys::Atomic::fetch_add(ref a, 1)
        recur(i + 1)
    } else {
        n
    }
}

ref fn bump_mutex(ref m: Sync::Mutex<Counter>, n |> U32) @Sync @no(alloc, ctl, block, panic, abort, diverge) -> () {
    loop 0..n as i {
        Sync::Mutex::lock(ref m, \mut c -> {
            c.total = Bits::wrapping_add_u64(c.total, 3)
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
    let mut arr: [256]U32 = [per 0..256 as i -> i + 1]
    par_scale(mut arr, 2)
    let arr_sum = loop 0..256 as i, 0 as acc
    where 0 <= acc && acc <= 0xFFFFFFFF {
        recur(i + 1, Bits::wrapping_add_u32(acc, arr[i]))
    } else {
        acc
    }

    with Sync::host()

    let atomic_total = Sys::Atomic::scoped<U64, U64>(0, \ref a -> {
        let _ = Parallel::join((
            \-> Parallel::join((\-> bump_atomic(ref a, 5000), \-> bump_atomic(ref a, 5000))),
            \-> Parallel::join((\-> bump_atomic(ref a, 5000), \-> bump_atomic(ref a, 5000))),
        ))
        let cas1 = match Sys::Atomic::compare_exchange(ref a, 20000, 20042) {
            Ok(p) -> p == 20000
            Err(_) -> false
        }
        let cas2 = match Sys::Atomic::compare_exchange(ref a, 0, 1) {
            Err(cur) -> cur == 20042
            Ok(_) -> false
        }
        Sys::Atomic::fence(order: Sys::Atomic::Order::SeqCst)
        if cas1 && cas2 { Sys::Atomic::load(ref a) } else { 0 }
    })

    let mutex_res = Sync::Mutex::scoped<Counter, U64>(Counter.{ var total: 0, var hits: 0 }, \ref m -> {
        let _ = Parallel::join((
            \-> Parallel::join((\-> bump_mutex(ref m, 1000), \-> bump_mutex(ref m, 1000))),
            \-> Parallel::join((\-> bump_mutex(ref m, 1000), \-> bump_mutex(ref m, 1000))),
        ))
        let tried = match Sync::Mutex::try_lock(ref m, \mut c -> {
            c.hits = Bits::wrapping_add_u32(c.hits, 1)
            c.hits
        }) {
            Some(h) -> h
            None -> 0
        }
        let snap = Sync::Mutex::get(ref m)
        if tried == 4001 && snap.hits == 4001 { snap.total } else { 0 }
    })
    let mutex_total = match mutex_res {
        Ok(v) -> v
        Err(_) -> 0
    }

    -- Bounded channel transferring flat records AND linear Sys::Buffer<U8>.
    let chan_sum = match Sync::Channel::create<Packet>(4) {
        Ok((tx, rx)) -> {
            defer Sync::Channel::close_receiver(rx)
            match Sync::Channel::try_send(tx, Packet.{ a: 10, b: 20 }) { Ok(()) -> (); Err(_) -> () }
            match Sync::Channel::try_send(tx, Packet.{ a: 30, b: 40 }) { Ok(()) -> (); Err(_) -> () }
            Sync::Channel::close_sender(tx)
            let p1 = match Sync::Channel::receive(ref rx) {
                Ok(p) -> Bits::wrapping_add_u32(p.a, p.b)
                Err(_) -> 0
            }
            let p2 = match Sync::Channel::receive(ref rx) {
                Ok(p) -> Bits::wrapping_add_u32(p.a, p.b)
                Err(_) -> 0
            }
            let closed = match Sync::Channel::receive(ref rx) {
                Err(Sync::Channel::ReceiveError::Closed) -> 1
                _ -> 0
            }
            Bits::wrapping_add_u32(Bits::wrapping_add_u32(p1, p2), closed)
        }
        Err(_) -> 0
    }

    let buf_val = match Sync::Channel::create<Sys::Buffer<U8>>(2) {
        Ok((tx, rx)) -> {
            defer Sync::Channel::close_receiver(rx)
            match Sys::Buffer::alloc<U8>(4, 7) {
                Ok(mut b) -> {
                    b[2] = 99
                    match Sync::Channel::try_send(tx, b) {
                        Ok(()) -> ()
                        Err(Sync::Channel::TrySendError::Full(ret_b)) -> Sys::Buffer::free(ret_b)
                        Err(Sync::Channel::SendError::Closed(ret_b)) -> Sys::Buffer::free(ret_b)
                    }
                    Sync::Channel::close_sender(tx)
                    match Sync::Channel::receive(ref rx) {
                        Ok(got) -> {
                            defer Sys::Buffer::free(got)
                            if len(ref got) > 2 { got[2] } else { 0 }
                        }
                        Err(_) -> 0
                    }
                }
                Err(_) -> 0
            }
        }
        Err(_) -> 0
    }

    let cpus = Parallel::available_parallelism()
    let cpus_ok = if cpus >= 1 { 1 } else { 0 }
    let Ok(mut sbuf) = Sys::Buffer::alloc<U32>(128, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(sbuf)
    loop 0..128 as i {
        sbuf[i] = i + 1
        recur(i + 1)
    }
    par_scale_seq(mut sbuf, 3)
    let sbuf_sum = sum_seq(ref sbuf)
    let five = Sys::Atomic::scoped<U64, U64>(0, \ref a -> {
        let (p, q, r, s, t) = Parallel::join((
            \-> bump_atomic(ref a, 1),
            \-> bump_atomic(ref a, 2),
            \-> bump_atomic(ref a, 4),
            \-> bump_atomic(ref a, 8),
            \-> bump_atomic(ref a, 16),
        ))
        if p == 1 && q == 2 && r == 4 && s == 8 && t == 16 { Sys::Atomic::load(ref a) } else { 0 }
    })
    write_u64_line(five)
    write_u64_line(arr_sum)
    write_u64_line(atomic_total)
    write_u64_line(mutex_total)
    write_u64_line(chan_sum)
    write_u64_line(buf_val)
    write_u64_line(cpus_ok)
    write_u64_line(sbuf_sum)
}
"#;
    let mut nogc_pkg = VirtualPackage::new(Unit::Bin);
    nogc_pkg.no = NoProfile::NOGC;
    nogc_pkg.insert(nogc_pkg.entry.clone(), nogc_src.as_bytes().to_vec());
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let exe = tmp
        .path()
        .join(format!("stage3_multicore{}", std::env::consts::EXE_SUFFIX));
    Driver
        .compile_aot(&nogc_pkg, &exe)
        .map_err(|diags| format!("stage3_multicore AOT compile failed: {diags:#?}"))?;
    let mut cmd = Command::new(&exe);
    let out = run_worker(&mut cmd).map_err(|e| e.to_string())?;
    assert!(
        out.status.success(),
        "stage3_multicore failed status={:?} stdout={:?} stderr={:?}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    // sum(2*(1..=256)) = 2 * 256 * 257 / 2 = 65792
    // sum(3*(1..=128)) = 3 * 128 * 129 / 2 = 24768
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "31\n65792\n20042\n12000\n101\n99\n1\n24768\n"
    );

    // 2. Native GC JIT: Parallel::join panic waits for sibling to finish + Channel::send_new/recv_new isolation.
    let gc_src = r#"
use std/io
use std/parallel
use std/sync
use std/sys

fn spin_inc(cell: Sync::SharedCell<int>, n: int) @Sync @gc @no(ctl, block) -> int {
    loop 0..n as i {
        let _ = Sync::SharedCell::store(cell, i + 1)
        recur(i + 1)
    } else {
        n
    }
}

fn main() @io -> () {
    with Io::host()
    with Sync::host()
    let cell = Sync::SharedCell::create(0)
    let res = Panic::recover(\-> {
        let _ = Parallel::join((
            \-> { panic("left_boom"); 0 },
            \-> spin_inc(cell, 5000),
        ))
        0
    })
    let panicked = match res {
        Err(_) -> true
        Ok(_) -> false
    }
    let final_c = Sync::SharedCell::load(cell)
    let panic_sibling_count = if panicked { final_c } else { 0 }

    let (tx, rx) = match Sync::Channel::create<[]int>(4) {
        Ok(pair) -> pair
        Err(_) -> panic("oom")
    }
    defer Sync::Channel::close_receiver(rx)
    let shared = [1, 2, 3]
    match Sync::Channel::try_send(tx, shared) { Ok(()) -> (); Err(_) -> () }
    match Sync::Channel::try_send_new(tx, [10, 20]) { Ok(()) -> (); Err(_) -> () }
    Sync::Channel::close_sender(tx)

    let Ok(mut got1) = Sync::Channel::receive_new(ref rx) else {
        panic("closed")
    }
    if len(ref got1) > 0 { got1[0] = 999 }
    let Ok(mut got2) = Sync::Channel::receive_new(ref rx) else {
        panic("closed")
    }
    if len(ref got2) > 0 { got2[0] = 777 }
    let g1_0 = got1?[0] ?? 0
    let g2_0 = got2?[0] ?? 0
    Io::println("{panic_sibling_count}:{shared[0]}:{g1_0}:{g2_0}")
}
"#;
    let mut gc_pkg = VirtualPackage::new(Unit::Bin);
    gc_pkg.insert(gc_pkg.entry.clone(), gc_src.as_bytes().to_vec());
    let gc_out = Driver
        .execute_jit(&gc_pkg)
        .map_err(|diags| format!("stage3 GC JIT failed: {diags:#?}"))?;
    assert!(
        gc_out.status.success(),
        "stage3 GC JIT status={:?} stdout={:?} stderr={:?}",
        gc_out.status,
        String::from_utf8_lossy(&gc_out.stdout),
        String::from_utf8_lossy(&gc_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&gc_out.stdout).trim(),
        "5000:1:999:777"
    );
    Ok(())
}

#[test]
fn stage3_concurrency_static_safety_and_compile_fail_guards() {
    let cases: &[(&str, Code, NoProfile)] = &[
        // 1. Parallel::join conflicting `mut` captures -> E0523
        (
            r#"
use std/parallel
type Cell = .{ var v: int }
fn main() -> () {
    let mut c = Cell.{ var v: 0 }
    let _ = Parallel::join((\-> { c.v = 10 }, \-> { c.v = 20 }))
    ()
}
"#,
            Code::E0523,
            NoProfile::NONE,
        ),
        // 2. Parallel::join capturing non-portable `Sys::Arena::Arena` -> E0534
        (
            r#"
use std/parallel
use std/sys
fn main() -> () {
    match Sys::Arena::create(1024) {
        Ok(r) -> {
            defer Sys::Arena::free(r)
            let _ = Parallel::join((\-> Sys::Arena::used(ref r), \-> 1))
            ()
        }
        Err(_) -> ()
    }
}
"#,
            Code::E0534,
            NoProfile::NONE,
        ),
        // 3. Parallel::join capturing `^mut` -> E0534
        (
            r#"
use std/parallel
type Cell = .{ var v: int }
^mut fn f(^mut c: Cell) -> () {
    let _ = Parallel::join((\-> { c.v = 1 }, \-> 2))
    ()
}
fn main() -> () { () }
"#,
            Code::E0534,
            NoProfile::NONE,
        ),
        // 4. Parallel::join allocating inside outer `Sys::Arena::fixed` without own Arena -> E0628
        (
            r#"
@no(gc)
use std/parallel
use std/sys
fn main() @no(gc) -> () {
    let mut backing: [512]U8 = [per 0..512 as _ -> 0]
    match Sys::Arena::fixed(mut backing, \ref _ -> {
        let _ = Parallel::join((
            \-> {
                let mut a: []U32 = Array::with_capacity(4)
                Array::push(mut a, 1)
                len(ref a)
            },
            \-> 1,
        ))
        ()
    }) {
        Ok(_) -> ()
        Err(_) -> ()
    }
}
"#,
            Code::E0628,
            NoProfile::NOGC,
        ),
        // 5. Parallel::join calling blocking `Channel::recv` -> E0534 (`@no(block)`)
        (
            r#"
use std/parallel
use std/sync
fn main() @io -> () {
    with Sync::host()
    match Sync::Channel::create<int>(2) {
        Ok((tx, rx)) -> {
            defer Sync::Channel::close_receiver(rx)
            let _ = Parallel::join((
                \-> match Sync::Channel::try_send(tx, 1) { Ok(()) -> (); Err(_) -> () },
                \-> match Sync::Channel::receive(ref rx) { Ok(_) -> (); Err(_) -> () },
            ))
            ()
        }
        Err(_) -> ()
    }
}
"#,
            Code::E0534,
            NoProfile::NONE,
        ),
        // 6. Array::split_mut forbids resizing split slice view -> E0301 (fixed length view!)
        (
            r#"
fn main() -> () {
    let mut xs = [1, 2, 3, 4]
    Array::split_mut(mut xs, 2, \mut left, mut right -> {
        Array::push(mut left, 99)
        right[0] = 1
    })
}
"#,
            Code::E0301,
            NoProfile::NONE,
        ),
        // 6b. Sys::Buffer::split_mut on Sys::Buffer<T> forbids Sys::Buffer::resize on split view -> E0301
        (
            r#"
use std/sys
fn main() @io -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U32>(4, 1) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    Sys::Buffer::split_mut(mut buf, 2, \mut left, mut right -> {
        let _ = Sys::Buffer::resize(mut left, 8, 0)
        right[0] = 2
    })
}
"#,
            Code::E0301,
            NoProfile::NONE,
        ),
        // 6c. Sys::Buffer::split_mut on Sys::Buffer<T> forbids freeing borrowed split view -> E0553
        (
            r#"
use std/sys
fn main() @io -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U32>(4, 1) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    Sys::Buffer::split_mut(mut buf, 2, \mut left, mut right -> {
        Sys::Buffer::free(left)
        right[0] = 2
    })
}
"#,
            Code::E0553,
            NoProfile::NONE,
        ),
        // 6d. Sys::Buffer<U8> cannot coerce to resizable `mut []U8` -> E0301
        (
            r#"
use std/sys
fn main() @io -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U8>(4, 0) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    Array::push(mut buf, 1)
}
"#,
            Code::E0301,
            NoProfile::NONE,
        ),
        // 6e. AoS Sys::Buffer<FlatRecord> cannot coerce to borrowed view `mut [n]FlatRecord` -> E0301
        (
            r#"
use std/sys
type Point = .{ x |> U32, y |> U32 }
fn main() @io -> () {
    let Ok(mut pts) = Sys::Buffer::alloc<Point>(4, Point.{ x: 1, y: 2 }) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(pts)
    Array::split_mut(mut pts, 2, \mut l, mut r -> {
        l[0] = Point.{ x: 10, y: 20 }
        r[0] = Point.{ x: 30, y: 40 }
    })
}
"#,
            Code::E0301,
            NoProfile::NONE,
        ),
        // 6f. Immutable `bytes` cannot coerce to `mut [n]U8` -> E0301
        (
            r#"
use std/endian
use std/sys
fn main() -> () {
    let b = bytes"abcd"
    Endian::write_u16_le(b, 0, 42)
}
"#,
            Code::E0301,
            NoProfile::NONE,
        ),
        // 7. Array::split_mut forbids aliasing outer `xs` inside body -> E0523
        (
            r#"
fn main() -> () {
    let mut xs = [1, 2, 3, 4]
    Array::split_mut(mut xs, 2, \mut left, mut right -> {
        if len(ref left) > 0 && len(ref xs) > 0 {
            left[0] = xs[0]
        }
        if len(ref right) > 0 {
            right[0] = 1
        }
    })
}
"#,
            Code::E0523,
            NoProfile::NONE,
        ),
        // 8. Sys::Atomic::scoped handle escape -> E0553
        (
            r#"
use std/sys
fn main() -> () {
    let _leaked = Sys::Atomic::scoped<U64>(0, \ref a -> a)
    ()
}
"#,
            Code::E0553,
            NoProfile::NONE,
        ),
        // 9. Sys::Atomic invalid compile-time ordering -> E0832
        (
            r#"
use std/sync
use std/sys
fn main() @io -> () {
    with Sync::host()
    Sys::Atomic::scoped<U64>(0, \ref a -> {
        let _ = Sys::Atomic::load(ref a, order: Sys::Atomic::Order::Release)
        ()
    })
}
"#,
            Code::E0832,
            NoProfile::NONE,
        ),
        // 10. Sync::Mutex::scoped handle escape -> E0553
        (
            r#"
use std/sync
fn main() -> () {
    let _ = Sync::Mutex::scoped(1, \ref m -> m)
    ()
}
"#,
            Code::E0553,
            NoProfile::NONE,
        ),
        // 11. Sync::Mutex::lock panicking body rejected (`@no(Suspend, panic)`) -> E0534
        (
            r#"
use std/sync
type Boxed = .{ var v: int }
fn run_bad(flag: bool) @io -> () {
    with Sync::host()
    match Sync::Mutex::scoped(Boxed.{ var v: 0 }, \ref m -> {
        Sync::Mutex::lock(ref m, \mut b -> {
            b.v = 1
            if flag { panic("boom") }
            ()
        })
    }) {
        Ok(_) -> ()
        Err(_) -> ()
    }
}
fn main() @io -> () { run_bad(true) }
"#,
            Code::E0534,
            NoProfile::NONE,
        ),
        // 12. Local-arena dynamic array cannot enter Mutex/Channel -> E0608
        (
            r#"
@no(gc)
use std/sync
use std/sys
fn main() @io @no(gc) -> () {
    with Sync::host()
    match Sync::Channel::create<[]U32>(2) {
        Ok((tx, rx)) -> {
            defer Sync::Channel::close_receiver(rx)
            let mut backing: [512]U8 = [per 0..512 as _ -> 0]
            match Sys::Arena::fixed(mut backing, \ref _ -> {
                let mut local_arr: []U32 = Array::with_capacity(4)
                Array::push(mut local_arr, 7)
                match Sync::Channel::try_send(tx, local_arr) { Ok(()) -> (); Err(_) -> () }
            }) {
                Ok(_) -> ()
                Err(_) -> ()
            }
        }
        Err(_) -> ()
    }
}
"#,
            Code::E0608,
            NoProfile::NOGC,
        ),
        // 13. Unconsumed `Channel::Rx<T>` linear leak -> E0625
        (
            r#"
use std/sync
fn main() -> () {
    match Sync::Channel::create<int>(2) {
        Ok((_tx, _rx)) -> ()
        Err(_) -> ()
    }
}
"#,
            Code::E0625,
            NoProfile::NONE,
        ),
        // 14. Unconsumed `Sync::Mutex::create` linear leak -> E0625
        (
            r#"
use std/sync
fn main() -> () {
    match Sync::Mutex::create(1) {
        Ok(_m) -> ()
        Err(_) -> ()
    }
}
"#,
            Code::E0625,
            NoProfile::NONE,
        ),
        // 15. Unconsumed `Sys::Atomic::create` linear leak -> E0625
        (
            r#"
use std/sys
fn main() -> () {
    match Sys::Atomic::create<U64>(1) {
        Ok(_a) -> ()
        Err(_) -> ()
    }
}
"#,
            Code::E0625,
            NoProfile::NONE,
        ),
        // 16. Omitting `as` on `with fn` returning a linear value -> E0625
        (
            r#"
linear type nom Tok(int)
with fn open_tok() -> Tok { Tok::(1) }
fn main() -> () {
    with open_tok()
    ()
}
"#,
            Code::E0625,
            NoProfile::NONE,
        ),
        // 17. Consuming immortal `.bss` `Sys::Atomic::static_cell` via `Sys::Atomic::free` rejected -> E0553
        (
            r#"
use std/sync
use std/sys
let g = Sys::Atomic::static_cell<U32>(0)
fn main() @io -> () {
    with Sync::host()
    Sys::Atomic::free(g)
}
"#,
            Code::E0553,
            NoProfile::NONE,
        ),
        // 18. Omitting `ref` on immortal `.bss` `Sys::Atomic::static_cell` -> E0405
        (
            r#"
use std/sync
use std/sys
let g = Sys::Atomic::static_cell<U32>(0)
fn main() @io -> () {
    with Sync::host()
    let _ = Sys::Atomic::load(g)
}
"#,
            Code::E0405,
            NoProfile::NONE,
        ),
    ];

    for (idx, &(src, expected_code, no_prof)) in cases.iter().enumerate() {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.no = no_prof;
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(expected_code)),
            "case #{} expected {expected_code:?}, got diagnostics: {:#?}",
            idx + 1,
            checked.result.diagnostics
        );
    }
}

#[test]
fn batch3_native_atomics_static_and_alignment_proofs() -> Result<(), String> {
    let src = r#"
use std/io
use std/sync
use std/sys

type State = .{ var count: int |> I32, var bias: int |> I32 }

let g_u8 = Sys::Atomic::static_cell<U8>(255)
let g_u32 = Sys::Atomic::static_cell<U32>(10)
let g_i32 = Sys::Atomic::static_cell<I32>(-4)
let g_state = Sys::Static::critical_cell<State>(State.{ var count: 1, var bias: -2 })
let g_scalar = Sys::Static::critical_cell<I32>(-9)
let g_ring = Sys::Static::IrqRing::create_u8(4)

fn aligned_ok(addr |> U64 |> Sys::Mmio::Aligned<U32>) -> U64 |> Sys::Mmio::Aligned<U32> {
    addr
}

fn main() @io -> () {
    with Io::host()
    with Sync::host()
    let _ = Sys::Atomic::fetch_add(ref g_u8, 3)
    let _ = Sys::Atomic::fetch_add(ref g_u32, 5)
    let _ = Sys::Atomic::fetch_sub(ref g_i32, 6)
    Sys::Static::lock(g_state, \mut s -> {
        if s.count < 1000 {
            s.count = s.count + 9
        }
        let _ = Sys::Static::IrqRing::push(g_ring, 77)
        let _ = Sys::Static::IrqRing::push(g_ring, 88)
        ()
    })
    let st = Sys::Static::get(g_state)
    let old_sc = Sys::Static::get(g_scalar)
    Sys::Static::set(g_scalar, 123)
    let new_sc = Sys::Static::get(g_scalar)
    let r1 = Sys::Static::IrqRing::pop(g_ring) ?? 0
    let r2 = Sys::Static::IrqRing::pop(g_ring) ?? 0
    let rlen = Sys::Static::IrqRing::len(g_ring)
    let a = aligned_ok(0x40000000)
    let a2 = if (a + 4) <= 0xFFFFFFFF { aligned_ok(a + 4) } else { 0 }
    let u8_v = Sys::Atomic::load(ref g_u8)
    let u32_v = Sys::Atomic::load(ref g_u32)
    let i32_v = Sys::Atomic::load(ref g_i32)
    Io::println("{u8_v}|{u32_v}|{i32_v}|{st.count}|{st.bias}|{old_sc}|{new_sc}|{r1}|{r2}|{rlen}|{a2}")
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
    let out = Driver
        .execute_jit(&pkg)
        .map_err(|diags| format!("batch3 native JIT failed: {diags:#?}"))?;
    assert!(
        out.status.success(),
        "batch3 native JIT failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "2|15|-10|10|-2|-9|123|77|88|0|1073741828"
    );
    Ok(())
}

#[test]
fn nogc_aot_with_records_where_fn_and_closure_records_and_rejects_mut_closure_record()
-> Result<(), String> {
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
    pkg.no = NoProfile::NOGC;
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let exe = dir.path().join("nogc_with_closure_recs");
    Driver
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("nogc AOT build failed: {diags:#?}"))?;
    let out = std::process::Command::new(&exe)
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        out.status.success(),
        "nogc AOT failed status={:?} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "294");

    // Negative soundness guard: escaping record holding a mutable `&up` closure still fails E0628 in `@no(gc)`.
    let bad_src = r#"
@no(gc)

fn make_counter() &env -> new .{ step: fn() &up(mut) -> U32 } {
    var n: U32 = 0
    .{
        step: \-> {
            n = if n < 1000 { n + 1 } else { n }
            n
        },
    }
}

fn main() -> () {
    let mut c = make_counter()
    let _ = c.step()
}
"#;
    let mut bad_pkg = VirtualPackage::new(Unit::Bin);
    bad_pkg.no = NoProfile::NOGC;
    bad_pkg.insert(bad_pkg.entry.clone(), bad_src.as_bytes().to_vec());
    let checked = Driver.check(&bad_pkg, Stage::Access);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0628)),
        "expected E0628 rejecting escaping mutable closure record in @no(gc), got: {:?}",
        checked.result.diagnostics
    );
    Ok(())
}
