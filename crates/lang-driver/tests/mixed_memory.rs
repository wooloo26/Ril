#![forbid(unsafe_code)]

use std::process::Command;

use lang_driver::{CompileOptions, Driver, OptLevel};
use lang_test::{Unit, VirtualPackage, run_worker};

fn compile_and_run_gc_stress(
    name: &str,
    source: &str,
    expected_stdout: &str,
) -> Result<(), String> {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let tmp = tempfile::tempdir().map_err(|err| err.to_string())?;
    let exe = tmp
        .path()
        .join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    Driver
        .with_options(CompileOptions {
            opt_stack_promote: true,
            opt_level: OptLevel::Speed,
        })
        .compile_aot(&pkg, &exe)
        .map_err(|diags| format!("{name} compile failed: {diags:#?}"))?;

    for stress in [false, true] {
        let mut cmd = Command::new(&exe);
        if stress {
            cmd.env("RIL_GC_STRESS", "1");
        }
        let output = run_worker(&mut cmd).map_err(|err| err.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "{name} (gc_stress={stress}) failed status={:?} stdout={:?} stderr={:?}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            ));
        }
        let got = String::from_utf8_lossy(&output.stdout);
        assert_eq!(
            got, expected_stdout,
            "{name} (gc_stress={stress}) stdout mismatch"
        );
    }
    Ok(())
}

#[test]
fn mixed_gc_calls_nogc_nested_sret_and_survives_major_gc() -> Result<(), String> {
    let source = r#"
use std/io
use std/test::assert

type Inner = .{ x: f64, y: f64 }
type sum Choice {
    Pair(int |> U32, f64)
    Empty
}
type Outer = .{ inner: Inner, tag: Choice, n |> U32 }

fn build_outer(i |> U32) @no(gc) -> Outer {
    let fx = Int::to_float<f64>(i) + 0.25
    let fy = Int::to_float<f64>(i) * 2.0 + 0.5
    let tag = if i % 2 == 0 {
        Choice::Pair(i, fx + fy)
    } else {
        Choice::Empty
    }
    .{ inner: .{ x: fx, y: fy }, tag, n: i }
}

fn main() @io -> () {
    let mut items: []Outer = []
    let mut junk: []str = []
    per 0..48 as i {
        let o = build_outer(i)
        Array::push(mut items, o)
        Array::push(mut junk, "gc-pressure-{i}")
    }
    assert(len(ref items) == 48 && len(ref junk) == 48)
    per 0..len(ref items) as i {
        let o = items[i]
        let fx = Int::to_float<f64>(i) + 0.25
        let fy = Int::to_float<f64>(i) * 2.0 + 0.5
        assert(o.n == i)
        assert(o.inner.x == fx && o.inner.y == fy)
        match o.tag {
            Choice::Pair(k, s) -> assert(i % 2 == 0 && k == i && s == fx + fy)
            Choice::Empty -> assert(i % 2 == 1)
        }
    }
    with Io::output_host()
    Io::println("nested-sret-ok")
}
"#;
    compile_and_run_gc_stress("mixed_nested_sret", source, "nested-sret-ok\n")
}

#[test]
fn mixed_gc_calls_nogc_boxed_f64_option_and_tuple_clone_under_gc_stress() -> Result<(), String> {
    let source = r#"
use std/io
use std/test::assert

fn maybe_f64(flag: bool, bits |> U64) @no(gc) -> ?f64 {
    if flag {
        Some(Float::from_bits_u64(bits))
    } else {
        None
    }
}

fn pair_f64(a: f64, b: f64) @no(gc) -> (f64, f64) {
    (a, b)
}

fn main() @io -> () {
    -- Include an 8-byte-aligned pointer-like bit pattern and negative zero.
    let ptr_like_bits: int |> U64 = 0x4029_0000_0000_0008
    let neg_zero_bits: int |> U64 = 0x8000_0000_0000_0000
    let mut opts: []?f64 = []
    let mut pairs: [](f64, f64) = []
    per 0..40 as i {
        let bits = if i % 2 == 0 { ptr_like_bits } else { neg_zero_bits }
        let opt = maybe_f64(i % 3 != 0, bits)
        let cloned_opt = clone([opt])[0]
        Array::push(mut opts, cloned_opt)
        let p = pair_f64(Float::from_bits_u64(bits), Int::to_float<f64>(i) + 0.125)
        let cloned_p = clone([p])[0]
        Array::push(mut pairs, cloned_p)
    }
    assert(len(ref opts) == 40 && len(ref pairs) == 40)
    per 0..len(ref opts) as i {
        let expected_bits = if i % 2 == 0 { ptr_like_bits } else { neg_zero_bits }
        match opts[i] {
            Some(v) -> assert(i % 3 != 0 && Float::to_bits_u64(v) == expected_bits)
            None -> assert(i % 3 == 0)
        }
    }
    per 0..len(ref pairs) as i {
        let expected_bits = if i % 2 == 0 { ptr_like_bits } else { neg_zero_bits }
        let (x, y) = pairs[i]
        assert(Float::to_bits_u64(x) == expected_bits)
        assert(y == Int::to_float<f64>(i) + 0.125)
    }
    with Io::output_host()
    Io::println("f64-clone-ok")
}
"#;
    compile_and_run_gc_stress("mixed_f64_clone", source, "f64-clone-ok\n")
}

#[test]
fn mixed_nogc_static_bytes_interops_with_gc_clone_map_and_bytes_ops() -> Result<(), String> {
    let source = r#"
use std/io
use std/test::assert

fn pick_static_bytes(idx |> U8) @no(gc) -> bytes {
    match idx {
        0 -> bytes"alpha-static"
        1 -> bytes"beta-static"
        _ -> bytes"gamma-static"
    }
}

fn main() @io -> () {
    let mut m: [bytes: int] = [:]
    per 0..30 as i {
        let idx = i % 3
        let raw = pick_static_bytes(idx)
        assert(len(raw) >= 11)
        m[raw] = i
        let hex = Bytes::to_hex(raw)
        assert(len(hex) == len(raw) * 2)
    }
    assert(len(ref m) == 3)
    assert(m?[bytes"alpha-static"] == Some(27))
    assert(m?[bytes"beta-static"] == Some(28))
    assert(m?[bytes"gamma-static"] == Some(29))
    assert(pick_static_bytes(0) == bytes"alpha-static")
    assert(pick_static_bytes(1) != pick_static_bytes(2))
    let joined = Bytes::concat_all([pick_static_bytes(0), bytes":", pick_static_bytes(1)])
    assert(joined == bytes"alpha-static:beta-static")
    with Io::output_host()
    Io::println("static-bytes-ok")
}
"#;
    compile_and_run_gc_stress("mixed_static_bytes", source, "static-bytes-ok\n")
}

#[test]
fn strict_arena_recur_pushes_boxed_f64_tuples_and_evacuates_without_aliasing() -> Result<(), String>
{
    let source = r#"
use std/io
use std/sys
use std/test::assert

type Summary = .{ first_x: f64, mid_y: f64, last_opt: ?f64, total: f64 }

fn compute_in_arena() @no(gc) -> !<Summary, Sys::AllocError> {
    Sys::Arena::scoped(65536, \ref _ -> {
        let mut pairs: [](f64, f64) = Array::with_capacity(32)
        let mut opts: []?f64 = Array::with_capacity(32)
        per 0..32 as i {
            let a = Int::to_float<f64>(i) + 0.5
            let b = Int::to_float<f64>(i) * 3.0 + 0.25
            Array::push(mut pairs, (a, b))
            Array::push(mut opts, Some(a + b))
        }
        var sum = 0.0
        per 0..len(ref pairs) as i {
            let (a, b) = pairs[i]
            sum += a + b
        }
        per 0..len(ref opts) as i {
            match opts[i] {
                Some(v) -> sum += v
                None -> ()
            }
        }
        let (fx, _) = if len(ref pairs) > 0 { pairs[0] } else { (0.0, 0.0) }
        let (_, my) = if len(ref pairs) > 16 { pairs[16] } else { (0.0, 0.0) }
        let lo = if len(ref opts) > 31 { opts[31] } else { None }
        .{ first_x: fx, mid_y: my, last_opt: lo, total: sum }
    })
}

fn main() @io -> () {
    let mut results: []Summary = []
    per 0..16 as _ {
        match compute_in_arena() {
            Ok(s) -> Array::push(mut results, s)
            Err(_) -> assert(false)
        }
    }
    assert(len(ref results) == 16)
    per 0..len(ref results) as i {
        let s = results[i]
        assert(s.first_x == 0.5)
        assert(s.mid_y == 48.25)
        match s.last_opt {
            Some(v) -> assert(v == 124.75)
            None -> assert(false)
        }
        -- sum_{i=0..31} 2 * (4*i + 0.75) = 2 * (4 * 496 + 24) = 4016.0
        assert(s.total == 4016.0)
    }
    with Io::output_host()
    Io::println("arena-boxf64-ok")
}
"#;
    compile_and_run_gc_stress("hard_arena_boxf64", source, "arena-boxf64-ok\n")
}

#[test]
fn nested_arena_scoped_evacuates_nested_records_and_pointer_like_f64_bits() -> Result<(), String> {
    let source = r#"
use std/io
use std/bits
use std/sys
use std/test::assert

type Pair = .{ k |> U32, v: f64 }
type NestedOut = .{ p: Pair, alt: ?f64, sum_u32 |> U32, sum_f64: f64 }

fn nested_evac() @no(gc) -> !<NestedOut, Sys::AllocError> {
    Sys::Arena::scoped(131072, \ref _ -> {
        let mut outer_ints: []U32 = Array::with_capacity(8)
        let mut outer_floats: []f64 = Array::with_capacity(8)
        let mut outer_pairs: []Pair = Array::with_capacity(8)
        let ptr_bits: int |> U64 = 0x4029_0000_0000_0010
        let inner_res: !<Pair, Sys::AllocError> = Sys::Arena::scoped(32768, \ref outer_tok -> {
            let mut scratch_ints: []U32 = Array::with_capacity(8)
            let mut scratch_floats: []f64 = Array::with_capacity(8)
            per 0..8 as i {
                let v_u32 = i * 10 + 1
                let f = if i == 3 {
                    Float::from_bits_u64(ptr_bits)
                } else {
                    Int::to_float<f64>(i) + 1.5
                }
                Array::push(mut scratch_ints, v_u32)
                Array::push(mut scratch_floats, f)
                Sys::Arena::in_region(ref outer_tok, \-> {
                    Array::push(mut outer_ints, v_u32)
                    Array::push(mut outer_floats, f)
                    Array::push(mut outer_pairs, .{ k: i, v: f })
                })
            }
            let picked = if len(ref scratch_floats) > 3 { scratch_floats[3] } else { 0.0 }
            let picked_k = if len(ref scratch_ints) > 5 { scratch_ints[5] } else { 0 }
            .{ k: picked_k, v: picked }
        })
        let inner_pair = match inner_res {
            Ok(p) -> p
            Err(_) -> .{ k: 0, v: 0.0 }
        }
        let sum_u32 = loop 0..len(ref outer_ints) as i, 0 as acc
        where 0 <= acc && acc <= 0xFFFFFFFF {
            recur(i + 1, Bits::wrapping_add_u32(acc, outer_ints[i]))
        } else {
            acc
        }
        var sum_f64 = 0.0
        per 0..len(ref outer_floats) as i {
            if i != 3 {
                sum_f64 += outer_floats[i]
            }
        }
        let alt = if len(ref outer_pairs) > 3 { Some(outer_pairs[3].v) } else { None }
        .{ p: inner_pair, alt, sum_u32, sum_f64 }
    })
}

fn main() @io -> () {
    let ptr_bits: int |> U64 = 0x4029_0000_0000_0010
    let mut kept: []NestedOut = []
    per 0..10 as _ {
        match nested_evac() {
            Ok(b) -> Array::push(mut kept, b)
            Err(_) -> assert(false)
        }
    }
    assert(len(ref kept) == 10)
    per 0..len(ref kept) as k {
        let b = kept[k]
        assert(b.p.k == 51)
        assert(Float::to_bits_u64(b.p.v) == ptr_bits)
        match b.alt {
            Some(v) -> assert(Float::to_bits_u64(v) == ptr_bits)
            None -> assert(false)
        }
        -- sum_{i=0..7} (10*i + 1) = 10*28 + 8 = 288
        assert(b.sum_u32 == 288)
        -- sum_{i=0..7, i!=3} (i + 1.5) = (28 - 3) + 7 * 1.5 = 35.5
        assert(b.sum_f64 == 35.5)
    }
    with Io::output_host()
    Io::println("nested-arena-ok")
}
"#;
    compile_and_run_gc_stress("nested_arena_evac", source, "nested-arena-ok\n")
}

#[test]
fn gc_caller_arena_scoped_evacuates_nested_f64_record_into_gc_heap() -> Result<(), String> {
    let source = r#"
use std/io
use std/sys
use std/test::assert

type Vec2 = .{ x: f64, y: f64 }
type Record = .{ pos: Vec2, vel: Vec2, id |> U32 }

fn main() @io -> () {
    let mut kept: []Record = []
    per 0..24 as i {
        let r: !<Record, Sys::AllocError> = Sys::Arena::scoped(4096, \ref _ -> {
            let mut tmp: []f64 = Array::with_capacity(4)
            Array::push(mut tmp, Int::to_float<f64>(i) + 0.5)
            Array::push(mut tmp, Int::to_float<f64>(i) + 1.5)
            let x = if len(ref tmp) >= 2 { tmp[0] } else { 0.0 }
            let y = if len(ref tmp) >= 2 { tmp[1] } else { 0.0 }
            .{ pos: .{ x, y }, vel: .{ x: -x, y: y * 2.0 }, id: i }
        })
        match r {
            Ok(rec) -> Array::push(mut kept, rec)
            Err(_) -> assert(false)
        }
        let _noise = "alloc-noise-{i}"
    }
    -- Also verify fixed small arena triggers OOM cleanly in GC mode.
    let mut tiny: [16]U8 = [per 0..16 as _ -> 0]
    let oom: !<int, Sys::AllocError> = Sys::Arena::fixed(mut tiny, \ref _ -> {
        let mut xs: []U32 = Array::with_capacity(64)
        Array::push(mut xs, 1)
        len(ref xs)
    })
    match oom {
        Err(Sys::AllocError::OutOfMemory) -> ()
        _ -> assert(false)
    }
    assert(len(ref kept) == 24)
    per 0..len(ref kept) as i {
        let rec = kept[i]
        let x = Int::to_float<f64>(i) + 0.5
        let y = Int::to_float<f64>(i) + 1.5
        assert(rec.id == i)
        assert(rec.pos.x == x && rec.pos.y == y)
        assert(rec.vel.x == -x && rec.vel.y == y * 2.0)
    }
    with Io::output_host()
    Io::println("gc-arena-evac-ok")
}
"#;
    compile_and_run_gc_stress("gc_arena_evac", source, "gc-arena-evac-ok\n")
}

#[test]
fn nogc_self_updating_nested_flat_var_double_buffers_sret_copy() -> Result<(), String> {
    let source = r#"
use std/io
use std/test::assert

type Inner = .{ a: f64, b: f64 }
type State = .{ inner: Inner, step |> U32 }

fn advance(s: State) @no(gc) -> State {
    let next = if s.step < 100000 { s.step + 1 } else { s.step }
    .{ inner: .{ a: s.inner.a + 1.0, b: s.inner.b + 2.0 }, step: next }
}

fn run_loop() @no(gc) -> State {
    var cur: State = .{ inner: .{ a: 1.5, b: 2.5 }, step: 0 }
    per 0..20 as _ {
        -- Direct self-referencing nested flat var assignment.
        cur = .{ inner: cur.inner, step: if cur.step < 100000 { cur.step + 1 } else { cur.step } }
        -- Self-updating via sret callee.
        cur = advance(cur)
    }
    cur
}

fn main() @io -> () {
    let mut states: []State = []
    per 0..16 as _ {
        Array::push(mut states, run_loop())
    }
    assert(len(ref states) == 16)
    per 0..len(ref states) as i {
        let s = states[i]
        assert(s.step == 40)
        assert(s.inner.a == 21.5)
        assert(s.inner.b == 42.5)
    }
    with Io::output_host()
    Io::println("double-buf-sret-ok")
}
"#;
    compile_and_run_gc_stress("double_buf_sret", source, "double-buf-sret-ok\n")
}

#[test]
fn par_join_inside_and_outside_arena_returns_flat_composites_under_gc_stress() -> Result<(), String>
{
    let source = r#"
use std/io
use std/parallel
use std/sys
use std/test::assert

type Pair = .{ id |> U32, score: f64 }

fn make_pair(id |> U32, scale: f64) @no(gc) -> Pair {
    .{ id, score: Int::to_float<f64>(id) * scale + 0.5 }
}

fn par_in_arena(base |> U32) @no(gc) -> !<Pair, Sys::AllocError> {
    Sys::Arena::scoped(32768, \ref _ -> {
        let (l, r) = Parallel::join((
            \-> make_pair(base, 2.0),
            \-> make_pair(if base < 100000 { base + 1 } else { base }, 3.0),
        ))
        let sum_id = if l.id < 100000 && r.id < 100000 { l.id + r.id } else { 0 }
        .{ id: sum_id, score: l.score + r.score }
    })
}

fn main() @io -> () {
    let mut out: [](Pair, Pair) = []
    per 0..16 as i {
        let more = Parallel::join(.{
            z: \-> make_pair(i, 1.25),
            x: \-> make_pair(i + 20, 1.75),
            y: \-> make_pair(i + 30, 2.25),
        })
        assert(more.z.id == i && more.x.id == i + 20 && more.y.id == i + 30)
        assert(more.y.score == Int::to_float<f64>(i + 30) * 2.25 + 0.5)
        -- GC caller running Parallel::join directly on @no(gc) flat-returning callees.
        let (a, b) = Parallel::join((
            \-> make_pair(i, 1.5),
            \-> make_pair(i + 10, 2.5),
        ))
        Array::push(mut out, (a, b))
        -- Mixed arena Parallel::join returning evacuated flat composite.
        match par_in_arena(i) {
            Ok(p) -> {
                assert(p.id == i + (i + 1))
                let expected = (Int::to_float<f64>(i) * 2.0 + 0.5) +
                    (Int::to_float<f64>(i + 1) * 3.0 + 0.5)
                assert(p.score == expected)
            }
            Err(_) -> assert(false)
        }
    }
    assert(len(ref out) == 16)
    per 0..len(ref out) as i {
        let (a, b) = out[i]
        assert(a.id == i && a.score == Int::to_float<f64>(i) * 1.5 + 0.5)
        assert(b.id == i + 10 && b.score == Int::to_float<f64>(i + 10) * 2.5 + 0.5)
    }
    with Io::output_host()
    Io::println("par-join-mixed-ok")
}
"#;
    compile_and_run_gc_stress("par_join_mixed", source, "par-join-mixed-ok\n")
}

#[test]
fn defunctionalized_escaping_closure_sret_called_from_gc_under_stress() -> Result<(), String> {
    let source = r#"
use std/io
use std/test::assert

type Point = .{ x |> U32, y |> U32, w: f64 }

fn make_builder(x |> U32, w: f64) @no(gc) -> fn(int |> U32) @no(gc) -> Point {
    \y -> .{ x, y, w: w + Int::to_float<f64>(y) }
}

fn main() @io -> () {
    let mk = make_builder(7, 0.25)
    let mut pts: []Point = []
    per 0..32 as i {
        let p = mk(i)
        Array::push(mut pts, p)
        let _junk = "closure-sret-{i}"
    }
    assert(len(ref pts) == 32)
    per 0..len(ref pts) as i {
        let p = pts[i]
        assert(p.x == 7 && p.y == i && p.w == 0.25 + Int::to_float<f64>(i))
    }
    with Io::output_host()
    Io::println("closure-sret-gc-ok")
}
"#;
    compile_and_run_gc_stress("closure_sret_gc", source, "closure-sret-gc-ok\n")
}

#[test]
fn mixed_gc_program_with_nogc_fn_using_fn_effect_and_abort_ctl() -> Result<(), String> {
    let source = r#"
use std/io
use std/sys
use std/test::assert

eff Scale {
    fn factor() -> U32
}

eff Bail {
    fn abort_with(code |> U8) @ctl -> never
}

fn scaled_check(v |> U32) @Scale @Bail @no(gc) -> U32 {
    let f = Scale::factor()
    if v >= 10 {
        Bail::abort_with(42)
    }
    if v <= 1000 && f <= 1000 { v * f } else { 0 }
}

fn run_nogc_effects(v |> U32) @no(gc) -> (int |> U32, int |> U8) {
    let mut trace: [1]U8 = [0]
    let res = {
        with Scale::factor = \-> 7
        with @ctl Bail::abort_with = \code -> code
        defer {
            if len(ref trace) >= 1 {
                trace[0] = 9
            }
        }
        scaled_check(v)
    }
    let tr = if len(ref trace) >= 1 { trace[0] } else { 0 }
    (res, tr)
}

fn main() @io -> () {
    let mut log: []str = []
    per 0..20 as i {
        let (r, t) = run_nogc_effects(i)
        if i < 10 {
            assert(r == i * 7 && t == 9)
        } else {
            assert(r == 42 && t == 9)
        }
        Array::push(mut log, "eff-{i}-{r}")
    }
    assert(len(ref log) == 20)
    with Io::output_host()
    Io::println("mixed-nogc-eff-ok")
}
"#;
    compile_and_run_gc_stress("mixed_nogc_eff", source, "mixed-nogc-eff-ok\n")
}

#[test]
fn gc_managed_root_layout_interleaves_manual_buf_stack_array_and_gc_strings() -> Result<(), String>
{
    let source = r#"
use std/io
use std/bits
use std/sys
use std/test::assert

ref fn hash_slice(ref arr: [16]U32, seed |> U32) @no(gc) -> U32 {
    loop 0..16 as i, seed as acc
    where 0 <= acc && acc <= 0xFFFFFFFF {
        recur(i + 1, Bits::wrapping_add_u32(Bits::rotate_left_u32(acc, 3), arr[i]))
    } else {
        acc
    }
}

fn main() @io -> () {
    let Ok(mut buf) = Sys::Buffer::alloc<U8>(16, 5) else { Sys::exit_immediate(12) }
    defer Sys::Buffer::free(buf)
    let mut fixed: [16]U32 = [per 0..16 as i -> i + 1]
    let mut strs: []str = []

    per 0..32 as i {
        let idx = i % 16
        buf[idx] = (i * 3) % 256
        fixed[idx] = i + 100
        let h = hash_slice(ref fixed, i)
        Array::push(mut strs, "iter-{i}-{h}")
    }
    assert(len(ref strs) == 32)
    assert(buf[0] == 48 && buf[15] == 93)
    assert(fixed[0] == 116 && fixed[15] == 131)
    assert(String::starts_with(strs[0], "iter-0-"))
    assert(String::starts_with(strs[31], "iter-31-"))
    with Io::output_host()
    Io::println("root-layout-mixed-ok")
}
"#;
    compile_and_run_gc_stress("root_layout_mixed", source, "root-layout-mixed-ok\n")
}

#[test]
fn stored_callbacks_cross_both_memory_boundaries_in_a_single_program() -> Result<(), String> {
    let source = r#"
use std/io
use std/parallel
use std/test::assert

type Point = .{ x: U32, y: U32 }
type Job = fn() @no(alloc, ctl, block) &detach -> Point
fn left() @no(alloc, ctl, block) -> Point { .{ x: 1, y: 2 } }
fn right() @no(alloc, ctl, block) -> Point { .{ x: 3, y: 4 } }
fn choose(flag: bool) @no(alloc) -> Job { if flag { left } else { right } }
fn pair(jobs: (Job, Job)) @no(alloc) -> U32 {
    let (a, b) = Parallel::join(jobs)
    if a.x != 1 { panic("bad first slot") }
    b.y
}
fn named(jobs: .{ a: Job, z: Job }) @no(alloc) -> U32 { Parallel::join(jobs).z.x }
fn dynamic(jobs: []Job) -> new []Point |> SameLen<jobs> { Parallel::join(jobs) }

fn main() @io -> () {
    let n: U32 = 9
    assert(pair((left, right)) == 4)
    assert(pair((left, \-> .{ x: 2, y: n })) == 9)
    assert(named(.{ z: right, a: left }) == 3)
    let (a, b, c) = Parallel::join((choose(true), left, choose(false)))
    assert(a.x == 1 && b.y == 2 && c.x == 3)
    let work: []Job = [left, right, \@no(alloc, ctl, block) -> .{ x: n, y: 7 }]
    let xs = dynamic(work)
    assert(xs[1].x == 3 && xs[2].x == 9 && work[2]().y == 7)
    with Io::output_host()
    Io::println("stored-ok")
}
"#;
    compile_and_run_gc_stress("stored_callbacks_mixed", source, "stored-ok\n")
}
