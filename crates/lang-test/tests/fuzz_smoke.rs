#![forbid(unsafe_code)]
#![allow(clippy::expect_used, clippy::panic)]

//! Deterministic fuzz smoke suite (`just fuzz-smoke`) running on stable Rust without libFuzzer:
//! 1. `fuzz_smoke_solver`: 300 PRNG models across DBM + Simplex + Tnum + Float + join/widen/scope.
//! 2. `fuzz_smoke_typed_diff`: 150 generated well-typed programs diffing CTFE vs JIT -O0 vs JIT -O2
//!    (+ 10-seed AOT binary spot-check).
//! 3. `fuzz_smoke_fix_convergence`: 50 deterministic fixable packages verifying `fix_virtual_package`
//!    convergence without oscillation or new errors.
//! 4. `fuzz_smoke_rt_graph`: 250 `GcRuntime` + `RtMap` + `Array` graph-clone/hash/collect cycles.
//! 5. `fuzz_smoke_parse_and_check`: 150 mutated & regression Ril inputs verifying parser + checker never panic.

use lang_driver::{
    CompileOptions, Compiler, Driver, OptLevel,
    fix::{FixOptions, fix_virtual_package},
};
use lang_rt::{GcRuntime, Object, RtMap, Value};
use lang_session::TestDriver as _;
use lang_solver::{Atom, Dbm, DualSimplex, FloatConstraint, Place, ProofPred, SatResult, Tnum};
use lang_test::{Stage, Unit, VirtualPackage};

struct Prng(u64);

impl Prng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_byte(&mut self) -> u8 {
        (self.next_u64() & 0xFF) as u8
    }

    fn fill(&mut self, buf: &mut [u8]) {
        for slot in buf {
            *slot = self.next_byte();
        }
    }
}

#[test]
fn fuzz_smoke_solver() {
    let mut rng = Prng(0x5017_0001_FEED_BEEFu64);
    let atoms = [
        Atom::Val(Place::local(0u32)),
        Atom::Val(Place::local(1u32)),
        Atom::Val(Place::local(2u32)),
        Atom::Val(Place::local(3u32)),
    ];
    let mut buf = [0u8; 64];
    for iter in 0..300usize {
        rng.fill(&mut buf);
        let model = [
            i128::from(buf[0] as i8),
            i128::from(buf[1] as i8),
            i128::from(buf[2] as i8),
            i128::from(buf[3] as i8),
        ];
        let mut dbm: Dbm<u32> = Dbm::new();
        let mut sx = DualSimplex::new(4);
        for chunk in buf[4..].chunks_exact(4) {
            let op = chunk[0] % 7;
            let i = usize::from(chunk[1] & 3);
            let j = usize::from(chunk[2] & 3);
            let slack = i128::from(chunk[3] & 15);
            let (Some(ai), Some(aj)) = (atoms.get(i), atoms.get(j)) else {
                continue;
            };
            let (Some(&vi), Some(&vj)) = (model.get(i), model.get(j)) else {
                continue;
            };
            match op {
                0 => dbm.add_le(ai.clone(), aj.clone(), (vi - vj) + slack),
                1 => {
                    dbm.add_le(Atom::Zero, ai.clone(), -(vi - slack));
                    dbm.add_le(ai.clone(), Atom::Zero, vi + slack);
                }
                2 => {
                    let c = i128::from((chunk[3] as i8) % 5);
                    if vi - vj != c {
                        dbm.add_ne(ai.clone(), aj.clone(), c);
                    }
                }
                3 => {
                    let c1 = i128::from(((chunk[3] & 3) as i8) - 1);
                    let c2 = i128::from((((chunk[3] >> 2) & 3) as i8) - 1);
                    let rhs = c1 * vi + c2 * vj + i128::from((chunk[3] >> 4) & 7);
                    dbm.add_lin_le(&[(ai.clone(), c1), (aj.clone(), c2)], rhs);
                    sx.add_le(&[(i, c1), (j, c2)], rhs);
                }
                4 => dbm.add_tnum(
                    ai.clone(),
                    Tnum::from_range(Some(vi - slack), Some(vi + slack)),
                ),
                5 => dbm.assume(&ProofPred::or(vec![
                    ProofPred::diff_le(Some(ai.clone()), None, vi + slack),
                    ProofPred::diff_le(Some(aj.clone()), None, vj - 1),
                ])),
                _ => {
                    let f = Atom::Val(Place::local(10 + (i as u32)));
                    dbm.add_float_bound(f, FloatConstraint::Finite, None, false);
                }
            }
        }
        assert!(
            !dbm.unsat,
            "iter {iter}: solver falsely UNSAT on model {model:?}"
        );
        assert_ne!(sx.check_sat(), SatResult::Unsat);
        for (i, a) in atoms.iter().enumerate() {
            let v = model.get(i).copied().unwrap_or(0);
            if let Some(lb) = dbm.lb(a) {
                assert!(v >= lb, "iter {iter}: lb {lb} > {v}");
            }
            if let Some(ub) = dbm.ub(a) {
                assert!(v <= ub, "iter {iter}: ub {ub} < {v}");
            }
        }
        let widened = Dbm::widen(&dbm, &dbm);
        assert!(!widened.unsat);
    }
}

fn gen_typed_expr(bytes: &[u8], pos: &mut usize, depth: usize) -> String {
    if depth == 0 || *pos >= bytes.len() {
        let v = i64::from(bytes.get(*pos).copied().unwrap_or(1) as i8);
        *pos = pos.saturating_add(1);
        return v.to_string();
    }
    let tag = bytes.get(*pos).copied().unwrap_or(0) % 7;
    *pos += 1;
    match tag {
        0..=2 => {
            let lhs = gen_typed_expr(bytes, pos, depth - 1);
            let rhs = gen_typed_expr(bytes, pos, depth - 1);
            let op = match tag {
                0 => "+",
                1 => "-",
                _ => "*",
            };
            format!("({lhs} {op} {rhs})")
        }
        3 => {
            let a = gen_typed_expr(bytes, pos, depth - 1);
            let b = gen_typed_expr(bytes, pos, depth - 1);
            let t = gen_typed_expr(bytes, pos, depth - 1);
            let f = gen_typed_expr(bytes, pos, depth - 1);
            format!("(if ({a}) < ({b}) {{ {t} }} else {{ {f} }})")
        }
        4 => {
            let x = gen_typed_expr(bytes, pos, depth - 1);
            let y = gen_typed_expr(bytes, pos, depth - 1);
            format!("(.{{ a: {x}, b: {y} }}.a + 1)")
        }
        5 => {
            let x = gen_typed_expr(bytes, pos, depth - 1);
            let y = gen_typed_expr(bytes, pos, depth - 1);
            format!("(({x}, {y}).1 - ({x}, {y}).0)")
        }
        _ => {
            let x = gen_typed_expr(bytes, pos, depth - 1);
            format!("match {x} {{ 0 -> 1; v -> v + 2 }}")
        }
    }
}

#[test]
fn fuzz_smoke_typed_diff_ctfe_jit_and_aot() {
    let mut rng = Prng(0xD1FF_5EED_0000_0042u64);
    let c0 = Compiler::incremental(CompileOptions {
        opt_stack_promote: false,
        opt_level: OptLevel::None,
    });
    let c2 = Compiler::incremental(CompileOptions {
        opt_stack_promote: true,
        opt_level: OptLevel::Speed,
    });
    let tmp = tempfile::tempdir().expect("tempdir");
    let mut buf = [0u8; 48];

    for seed in 0..150usize {
        rng.fill(&mut buf);
        let mut pos = 0usize;
        let body = gen_typed_expr(&buf, &mut pos, 3);
        let src = format!(
            "use std/io\nuse std/os\nfn compute() -> int {{\n    {body}\n}}\nmeta let EXPECTED: int = compute()\nfn main() @io -> () {{\n    with Os::host()\n    let got = compute()\n    if got != EXPECTED {{ panic(\"ctfe/jit mismatch\") }}\n    Io::println(\"{{got}}\")\n}}\n"
        );
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert("pkg/main.ril".into(), src.clone().into_bytes());

        let m0 = c0.lower(&pkg).expect("lower -O0");
        let m2 = c2.lower(&pkg).expect("lower -O2");
        let r0 =
            lang_cgen_native::jit_captured_with_opt(&m0, lang_cgen_native::OptLevel::None, false)
                .expect("jit -O0");
        let r2 =
            lang_cgen_native::jit_captured_with_opt(&m2, lang_cgen_native::OptLevel::Speed, false)
                .expect("jit -O2");
        assert_eq!(r0, r2, "seed {seed}: JIT -O0 vs -O2 mismatch for:\n{src}");

        // 10-seed AOT binary spot-check verifying identical stdout against JIT/CTFE.
        if seed < 10 {
            let bin = tmp.path().join(format!("spot_{seed}"));
            c2.build_aot(&pkg, &bin)
                .expect("build native AOT spot-check");
            let out = std::process::Command::new(&bin)
                .output()
                .expect("run AOT binary");
            assert!(out.status.success(), "seed {seed}: AOT binary failed");
            assert_eq!(r2.0, 0, "seed {seed}: JIT exit code non-zero");
            assert_eq!(
                out.stdout, r2.1,
                "seed {seed}: AOT stdout diverged from JIT/CTFE"
            );
        }
    }
}

#[test]
fn fuzz_smoke_fix_convergence() {
    let templates = [
        "use std/core\nfn f(x: int) -> int { return x + 1 }\nfn main() -> () { let _ = f(1) }\n",
        "type fn Small<x: int> -> bool { x >= 0 && x <= 10 }\nfn main() -> () { let a: int |> Small = 5; let _ = a }\n",
        "fn f(x: ?int) -> ?int { match x { Some(v) -> Some(v + 1); None -> None } }\nfn main() -> () { let _ = f(Some(1)) }\n",
        "fn f(r: !<int, str>) -> ?int { match r { Ok(v) -> Some(v); Err(_) -> None } }\nfn main() -> () { let _ = f(Ok(2)) }\n",
        "fn f(xs: []int) -> []int { let mut out: []int = []; per xs as x { Array::push(mut out, x) }; out }\nfn main() -> () { let _ = f([1, 2]) }\n",
    ];
    let compiler = Compiler::incremental(CompileOptions::default());
    let opts = FixOptions {
        max_passes: 4,
        ..FixOptions::default()
    };
    let lint_cfg = lang_lint::LintConfig::default();

    for i in 0..50usize {
        let base = templates[i % templates.len()];
        let src = format!("-- seed {i}\n{base}");
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert("pkg/main.ril".into(), src.into_bytes());
        let r1 = fix_virtual_package(&compiler, &mut pkg, &opts, &lint_cfg);
        assert!(!r1.oscillated, "seed {i}: oscillated on pass 1");
        assert!(r1.syntax_errors.is_empty(), "seed {i}: syntax error");
        let r2 = fix_virtual_package(&compiler, &mut pkg, &opts, &lint_cfg);
        assert!(!r2.oscillated, "seed {i}: oscillated on pass 2");
        assert!(
            r2.applied.is_empty(),
            "seed {i}: fix_virtual_package did not reach fixpoint on pass 1"
        );
    }
}

#[test]
fn fuzz_smoke_rt_graph() {
    let mut rng = Prng(0x6C6F_6F70_CAFE_0001u64);
    let mut buf = [0u8; 64];
    for iter in 0..250usize {
        rng.fill(&mut buf);
        let mut gc = GcRuntime::new(true);
        let mut map = RtMap::new();
        let mut items = Vec::new();
        for chunk in buf.chunks_exact(2) {
            let Some(k) = Value::from_small_int(i64::from(chunk[0])) else {
                continue;
            };
            let Some(v) = Value::from_small_int(i64::from(chunk[1])) else {
                continue;
            };
            let hash = gc.bisim_hash(k);
            if let Some(idx) = map.find_index(hash, |existing| existing == k) {
                if let Some(slot) = map.value_mut(idx) {
                    *slot = v;
                }
            } else {
                map.push_new(hash, k, v);
            }
            items.push(v);
        }
        let map_val = gc.alloc(Object::Map(map));
        items.push(map_val);
        let arr = gc.alloc(Object::Array(items));
        gc.collect(vec![arr]);
        let cloned = gc.clone_graph(arr).expect("clone_graph");
        assert_eq!(gc.equal(arr, cloned).ok(), Some(true), "iter {iter}: equal");
        assert_eq!(
            gc.bisim_hash(arr),
            gc.bisim_hash(cloned),
            "iter {iter}: bisim_hash"
        );
        gc.collect(vec![arr, cloned]);
        gc.collect(Vec::new());
        assert_eq!(gc.live_objects(), 0, "iter {iter}: GC leak");
    }
}

#[test]
fn fuzz_smoke_parse_and_check_stability() {
    let seeds = [
        "fn main() -> () { let x = 1; let _ = x }",
        "type sum Opt<T> { No; Yes(T) }\nfn main() -> () { match Opt::Yes(1) { Opt::Yes(v) -> { let _ = v }; Opt::No -> () } }",
        "fn f(a: int) -> int { per 0..10 as i, a as acc { acc + i } }\nfn main() -> () { let _ = f(0) }",
        "type nom Boxed(.{ x: int })\nfn main() -> () { let b = Boxed::(.{ x: 3 }); let _ = b._.x }",
    ];
    let mut rng = Prng(0xABCD_1234_5678_9EF0u64);
    for i in 0..150usize {
        let mut bytes = seeds[i % seeds.len()].as_bytes().to_vec();
        // Apply 1..4 random byte mutations/truncations/insertions.
        let muts = 1 + ((rng.next_u64() as usize) % 4);
        for _ in 0..muts {
            if bytes.is_empty() {
                break;
            }
            let pos = (rng.next_u64() as usize) % bytes.len();
            match rng.next_u64() % 3 {
                0 => {
                    if let Some(slot) = bytes.get_mut(pos) {
                        *slot = rng.next_byte();
                    }
                }
                1 => {
                    bytes.remove(pos);
                }
                _ => {
                    bytes.insert(pos, rng.next_byte());
                }
            }
        }
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.budget = Some(128);
        pkg.insert("pkg/main.ril".into(), bytes);
        let _ = Driver.check(&pkg, Stage::Access);
    }
}
