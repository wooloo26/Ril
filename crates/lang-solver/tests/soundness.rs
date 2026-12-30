#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]
#![allow(clippy::expect_used, clippy::panic)]

//! Model-based, exhaustive, and optional SMT soundness tests for `lang-solver`.
//!
//! 1. Exhaustive 4-bit signed & unsigned `Tnum` soundness across all 162 states / 26,244 pairs.
//! 2. Exhaustive 22-value IEEE-754 `FloatFacts` soundness for both `FloatWidth::F64` and `F32`.
//! 3. 2,000-model deterministic concrete-model soundness over `Dbm<u32>` + `DualSimplex` +
//!    `EufTable` + `Tnum` + `FloatFacts` + `join`/`widen` + `scope`.
//! 4. Optional `#[ignore]` Z3 SMT-LIB2 cross-check.

use lang_solver::{
    Atom, Dbm, DualSimplex, FloatConstraint, FloatFacts, FloatWidth, KeyConst, Place, ProofPred,
    SatResult, TailBits, Tnum,
};

// ---------------------------------------------------------------------------
// 1. Exhaustive 4-bit signed & unsigned Tnum soundness (162 states, 26,244 pairs)
// ---------------------------------------------------------------------------

fn tnum_contains(t: Tnum, x: i128) -> bool {
    let bits = x as u128;
    let tail_ok = match t.tail {
        TailBits::AllZero => x >= 0,
        TailBits::AllOne => x < 0,
        TailBits::NonNegUnknown => x >= 0,
        TailBits::NegUnknown => x < 0,
        TailBits::Any => true,
    };
    if !tail_ok {
        return false;
    }
    let known = !t.mask;
    if (bits & known) != (t.val & known) {
        return false;
    }
    if t.known_pow2 && !(x > 0 && bits.is_power_of_two()) {
        return false;
    }
    true
}

fn generate_4bit_tnums() -> Vec<Tnum> {
    // Each of the 4 low bits can be: 0 (val=0,mask=0), 1 (val=1,mask=0), or ? (val=0,mask=1) => 3^4 = 81.
    // Paired with two finite 4-bit sign extensions: non-negative (`AllZero`, upper bits 0) and
    // negative (`AllOne`, upper bits 1) => 162 exact 4-bit abstract states.
    let mut out = Vec::with_capacity(162);
    for &is_neg in &[false, true] {
        let hi_val = if is_neg { !0xFu128 } else { 0u128 };
        let tail = if is_neg {
            TailBits::AllOne
        } else {
            TailBits::AllZero
        };
        for code in 0u32..81 {
            let mut val = hi_val;
            let mut mask = 0u128;
            let mut c = code;
            for bit in 0..4 {
                match c % 3 {
                    0 => {}
                    1 => val |= 1u128 << bit,
                    _ => mask |= 1u128 << bit,
                }
                c /= 3;
            }
            let known_pow2 = !is_neg && mask == 0 && val.is_power_of_two();
            out.push(Tnum {
                val: val & !mask,
                mask,
                tail,
                known_pow2,
            });
        }
    }
    assert_eq!(out.len(), 162);
    out
}

fn concretize_4bit(t: Tnum) -> Vec<i128> {
    let range = if matches!(t.tail, TailBits::AllOne) {
        -16i128..=-1
    } else {
        0i128..=15
    };
    range.filter(|&x| tnum_contains(t, x)).collect()
}

#[test]
fn tnum_exhaustive_4bit_signed_and_unsigned_soundness() {
    let states = generate_4bit_tnums();
    let concretizations: Vec<Vec<i128>> = states.iter().map(|&t| concretize_4bit(t)).collect();

    // Unary & bound soundness over all 162 states.
    for (idx, &a) in states.iter().enumerate() {
        let Some(ca) = concretizations.get(idx) else {
            continue;
        };
        assert!(!ca.is_empty(), "4-bit state {a:?} must be non-empty");
        assert_eq!(a.val & a.mask, 0, "invariant val & mask == 0");

        let not_a = a.bitnot();
        for &x in ca {
            assert!(
                tnum_contains(not_a, !x),
                "bitnot unsound: {a:?} on {x} -> {not_a:?}"
            );
            if let Some(lb) = a.lb_i128() {
                assert!(x >= lb, "lb_i128 unsound: {a:?} claimed >= {lb} for {x}");
            }
            if let Some(ub) = a.ub_i128() {
                assert!(x <= ub, "ub_i128 unsound: {a:?} claimed <= {ub} for {x}");
            }
            if let Some(ex) = a.exact_i128() {
                assert_eq!(x, ex, "exact_i128 unsound: {a:?} claimed == {ex} for {x}");
            }
            if a.is_nonzero() {
                assert_ne!(x, 0, "is_nonzero unsound for {a:?}");
            }
            if a.is_even() {
                assert_eq!(x & 1, 0, "is_even unsound for {a:?}");
            }
            if a.is_odd() {
                assert_eq!(x & 1, 1, "is_odd unsound for {a:?}");
            }
        }
        for shift in [0u32, 1, 2, 3, 4, 63, 127, 128] {
            let shl = a.shl(shift);
            let shr = a.shr(shift);
            for &x in ca {
                if shift < 120 {
                    assert!(
                        tnum_contains(shl, x << shift),
                        "shl({shift}) unsound: {a:?} on {x} -> {shl:?}"
                    );
                }
                let shifted_r = if shift >= 128 {
                    if x < 0 { -1 } else { 0 }
                } else {
                    x >> shift
                };
                assert!(
                    tnum_contains(shr, shifted_r),
                    "shr({shift}) unsound: {a:?} on {x} -> {shr:?}"
                );
            }
        }
    }

    // `from_range` soundness across all 4-bit intervals `[-16..=15] x [-16..=15]`.
    for lo in -16i128..=15 {
        for hi in lo..=15 {
            let tr = Tnum::from_range(Some(lo), Some(hi));
            for x in lo..=hi {
                assert!(
                    tnum_contains(tr, x),
                    "from_range({lo}, {hi}) missed {x}: {tr:?}"
                );
            }
        }
    }

    // Binary transfer soundness across all 162 x 162 = 26,244 state pairs.
    for (i, &a) in states.iter().enumerate() {
        let Some(ca) = concretizations.get(i) else {
            continue;
        };
        for (j, &b) in states.iter().enumerate() {
            let Some(cb) = concretizations.get(j) else {
                continue;
            };
            let t_and = a.bitand(b);
            let t_or = a.bitor(b);
            let t_xor = a.bitxor(b);
            let t_add = a.add(b);
            let t_join = a.join(b);
            let t_meet = a.meet(b);

            if a.subsumes(&b) {
                for &y in cb {
                    assert!(
                        tnum_contains(a, y),
                        "subsumes unsound: {a:?} claimed to subsume {b:?}, missed {y}"
                    );
                }
            }
            for &x in ca {
                assert!(tnum_contains(t_join, x), "join missed left {x}");
                if cb.contains(&x) {
                    let m = t_meet.unwrap_or_else(|| {
                        panic!("meet returned None despite common element {x}: {a:?} ⊓ {b:?}")
                    });
                    assert!(tnum_contains(m, x), "meet missed common element {x}");
                }
            }
            for &y in cb {
                assert!(tnum_contains(t_join, y), "join missed right {y}");
            }
            for &x in ca {
                for &y in cb {
                    assert!(
                        tnum_contains(t_and, x & y),
                        "bitand unsound: {a:?} & {b:?} missed ({x} & {y})"
                    );
                    assert!(
                        tnum_contains(t_or, x | y),
                        "bitor unsound: {a:?} | {b:?} missed ({x} | {y})"
                    );
                    assert!(
                        tnum_contains(t_xor, x ^ y),
                        "bitxor unsound: {a:?} ^ {b:?} missed ({x} ^ {y})"
                    );
                    assert!(
                        tnum_contains(t_add, x + y),
                        "add unsound: {a:?} + {b:?} missed ({x} + {y})"
                    );
                }
            }
        }
    }

    // 128-bit & infinite-prefix boundary edge cases.
    let edges = [
        i128::MIN,
        i128::MIN + 1,
        -1i128,
        0i128,
        1i128,
        1i128 << 62,
        i64::MAX as i128,
        i128::MAX - 1,
        i128::MAX,
    ];
    for &x in &edges {
        let tx = Tnum::from_const(x);
        assert!(tnum_contains(tx, x));
        assert_eq!(tx.exact_i128(), Some(x));
        assert!(tnum_contains(tx.bitnot(), !x));
        assert!(tnum_contains(
            tx.join(Tnum::from_const(-x.saturating_abs())),
            x
        ));
        if let Some(sum) = x.checked_add(1) {
            assert!(tnum_contains(tx.add(Tnum::from_const(1)), sum));
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Exhaustive 22-value IEEE-754 FloatFacts soundness (F64 & F32)
// ---------------------------------------------------------------------------

fn float_facts_contains(f: &FloatFacts, v: f64, width: FloatWidth) -> bool {
    let v = match width {
        FloatWidth::F32 => f64::from(v as f32),
        FloatWidth::F64 => v,
    };
    if v.is_nan() {
        return !f.non_nan && !f.finite && !f.non_zero && f.lo.is_none() && f.hi.is_none();
    }
    if f.is_nan {
        return false;
    }
    if f.finite && !v.is_finite() {
        return false;
    }
    if f.not_finite && v.is_finite() {
        return false;
    }
    if f.non_zero && v == 0.0 {
        return false;
    }
    if let Some((lo, inc)) = f.lo {
        let ok = if inc { v >= lo } else { v > lo };
        if !ok {
            return false;
        }
    }
    if let Some((hi, inc)) = f.hi {
        let ok = if inc { v <= hi } else { v < hi };
        if !ok {
            return false;
        }
    }
    true
}

fn eval_op_at(width: FloatWidth, a: f64, b: f64, op: u8) -> f64 {
    match width {
        FloatWidth::F32 => {
            let fa = a as f32;
            let fb = b as f32;
            let r = match op {
                0 => fa + fb,
                1 => fa - fb,
                2 => fa * fb,
                3 => fa / fb,
                4 => fa.min(fb),
                _ => fa.max(fb),
            };
            f64::from(r)
        }
        FloatWidth::F64 => match op {
            0 => a + b,
            1 => a - b,
            2 => a * b,
            3 => a / b,
            4 => a.min(b),
            _ => a.max(b),
        },
    }
}

fn check_float_width_soundness(width: FloatWidth) {
    let vals_f64: [f64; 22] = match width {
        FloatWidth::F64 => [
            f64::NAN,
            f64::NEG_INFINITY,
            -f64::MAX,
            -1e150,
            -10.0,
            -2.0,
            -1.0,
            -0.5,
            -f64::MIN_POSITIVE,
            -f64::from_bits(1),
            -0.0,
            0.0,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            0.5,
            1.0,
            2.0,
            10.0,
            1e150,
            f64::MAX,
            f64::INFINITY,
            1.5,
        ],
        FloatWidth::F32 => [
            f64::NAN,
            f64::NEG_INFINITY,
            -f64::from(f32::MAX),
            f64::from(-1e20f32),
            -10.0,
            -2.0,
            -1.0,
            -0.5,
            -f64::from(f32::MIN_POSITIVE),
            -f64::from(f32::from_bits(1)),
            -0.0,
            0.0,
            f64::from(f32::from_bits(1)),
            f64::from(f32::MIN_POSITIVE),
            0.5,
            1.0,
            2.0,
            10.0,
            f64::from(1e20f32),
            f64::from(f32::MAX),
            f64::INFINITY,
            1.5,
        ],
    };

    // Build abstract intervals: every singleton + representative multi-value intervals.
    let mut abstracts: Vec<(FloatFacts, Vec<f64>)> = Vec::new();
    for &v in &vals_f64 {
        let f = match width {
            FloatWidth::F32 => FloatFacts::from_const_f32(v as f32),
            FloatWidth::F64 => FloatFacts::from_const(v),
        };
        assert!(
            float_facts_contains(&f, v, width),
            "{width:?} singleton failed for {v:?}: {f:?}"
        );
        abstracts.push((f, vec![v]));
    }

    // Add interval abstractions covering [lo, hi] across finite ordered pairs.
    let finite_sorted: Vec<f64> = vals_f64.iter().copied().filter(|v| v.is_finite()).collect();
    for (i, &lo) in finite_sorted.iter().enumerate() {
        for &hi in finite_sorted.iter().skip(i + 1) {
            if lo <= hi {
                let members: Vec<f64> = finite_sorted
                    .iter()
                    .copied()
                    .filter(|&x| x >= lo && x <= hi)
                    .collect();
                let facts = FloatFacts {
                    non_nan: true,
                    finite: true,
                    non_zero: lo > 0.0 || hi < 0.0,
                    is_nan: false,
                    not_finite: false,
                    lo: Some((lo, true)),
                    hi: Some((hi, true)),
                };
                abstracts.push((facts, members));
            }
        }
    }

    // Unary ops: neg, abs, sqrt_with, narrow_to_f32.
    for (fa, ca) in &abstracts {
        let fneg = fa.neg();
        let fabs = fa.abs();
        let fsqrt = fa.sqrt_with(width);
        let fnarrow = fa.narrow_to_f32();
        for &x in ca {
            assert!(
                float_facts_contains(&fneg, -x, width),
                "{width:?} neg unsound on {x}: {fa:?} -> {fneg:?}"
            );
            assert!(
                float_facts_contains(&fabs, x.abs(), width),
                "{width:?} abs unsound on {x}: {fa:?} -> {fabs:?}"
            );
            let sq = match width {
                FloatWidth::F32 => f64::from((x as f32).sqrt()),
                FloatWidth::F64 => x.sqrt(),
            };
            assert!(
                float_facts_contains(&fsqrt, sq, width),
                "{width:?} sqrt unsound on {x}: {fa:?} -> {fsqrt:?}"
            );
            if width == FloatWidth::F64 {
                assert!(
                    float_facts_contains(&fnarrow, f64::from(x as f32), FloatWidth::F32),
                    "narrow_to_f32 unsound on {x}: {fa:?} -> {fnarrow:?}"
                );
            }
        }
    }

    // `from_int_range_with` soundness across small, exact-boundary, and overflow integers.
    let int_bounds: [i128; 10] = [
        -100_000_000,
        -16_777_217,
        -16_777_216,
        -1,
        0,
        1,
        16_777_216,
        16_777_217,
        100_000_000,
        1i128 << 60,
    ];
    for &lo in &int_bounds {
        for &hi in &int_bounds {
            if lo <= hi {
                let fi = FloatFacts::from_int_range_with(width, Some(lo), Some(hi));
                for &sample in &[lo, hi, lo + (hi - lo) / 2] {
                    let fv = match width {
                        FloatWidth::F32 => f64::from(sample as f32),
                        FloatWidth::F64 => sample as f64,
                    };
                    assert!(
                        float_facts_contains(&fi, fv, width),
                        "{width:?} from_int_range({lo}, {hi}) missed {sample} ({fv}): {fi:?}"
                    );
                }
            }
        }
    }

    // Binary ops across all 22x22 singletons + sampled interval pairs (keep runtime < 0.2s).
    let sample_step = (abstracts.len() / 28).max(1);
    let mut selected_indices: Vec<usize> = (0..vals_f64.len()).collect();
    for idx in (vals_f64.len()..abstracts.len()).step_by(sample_step) {
        selected_indices.push(idx);
    }

    for &i in &selected_indices {
        let Some((fa, ca)) = abstracts.get(i) else {
            continue;
        };
        for &j in &selected_indices {
            let Some((fb, cb)) = abstracts.get(j) else {
                continue;
            };
            let f_add = fa.add_with(width, fb);
            let f_sub = fa.sub_with(width, fb);
            let f_mul = fa.mul_with(width, fb);
            let f_div = fa.div_with(width, fb);
            let f_min = fa.min(fb);
            let f_max = fa.max(fb);
            let mut f_meet = fa.clone();
            f_meet.meet(fb);

            for &x in ca {
                for &y in cb {
                    assert!(
                        float_facts_contains(&f_add, eval_op_at(width, x, y, 0), width),
                        "{width:?} add unsound: {fa:?} + {fb:?} on ({x}, {y}) -> {f_add:?}"
                    );
                    assert!(
                        float_facts_contains(&f_sub, eval_op_at(width, x, y, 1), width),
                        "{width:?} sub unsound: {fa:?} - {fb:?} on ({x}, {y}) -> {f_sub:?}"
                    );
                    assert!(
                        float_facts_contains(&f_mul, eval_op_at(width, x, y, 2), width),
                        "{width:?} mul unsound: {fa:?} * {fb:?} on ({x}, {y}) -> {f_mul:?}"
                    );
                    assert!(
                        float_facts_contains(&f_div, eval_op_at(width, x, y, 3), width),
                        "{width:?} div unsound: {fa:?} / {fb:?} on ({x}, {y}) -> {f_div:?}"
                    );
                    if !x.is_nan() && !y.is_nan() {
                        assert!(
                            float_facts_contains(&f_min, eval_op_at(width, x, y, 4), width),
                            "{width:?} min unsound: {fa:?} min {fb:?} on ({x}, {y}) -> {f_min:?}"
                        );
                        assert!(
                            float_facts_contains(&f_max, eval_op_at(width, x, y, 5), width),
                            "{width:?} max unsound: {fa:?} max {fb:?} on ({x}, {y}) -> {f_max:?}"
                        );
                    }
                    if x.to_bits() == y.to_bits() {
                        assert!(
                            float_facts_contains(&f_meet, x, width),
                            "{width:?} meet missed common {x}: {fa:?} ⊓ {fb:?} -> {f_meet:?}"
                        );
                    }
                }
            }
        }
    }

    // Clamp soundness over representative triples.
    let lo_hi_pairs = [(-10.0, 10.0), (0.0, 1.0), (-2.0, -0.5), (0.5, 2.0)];
    for &(lo, hi) in &lo_hi_pairs {
        let flo = FloatFacts::from_const(lo);
        let fhi = FloatFacts::from_const(hi);
        for (fa, ca) in abstracts.iter().take(vals_f64.len()) {
            let fc = fa.clamp(&flo, &fhi);
            for &x in ca {
                if !x.is_nan() {
                    let clamped = x.max(lo).min(hi);
                    assert!(
                        float_facts_contains(&fc, clamped, width),
                        "{width:?} clamp({lo}, {hi}) unsound on {x}: {fc:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn float_facts_exhaustive_22_value_soundness_f64_and_f32() {
    check_float_width_soundness(FloatWidth::F64);
    check_float_width_soundness(FloatWidth::F32);
}

// ---------------------------------------------------------------------------
// 3. 2,000-model deterministic concrete-model soundness over Dbm + Simplex + EUF + Tnum + Float
// ---------------------------------------------------------------------------

struct Rng64(u64);

impl Rng64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range_i128(&mut self, lo: i128, hi: i128) -> i128 {
        let span = (hi - lo + 1) as u64;
        lo + i128::from(self.next_u64() % span)
    }

    fn range_usize(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn eval_atom(model: &[i128], atom: &Atom<u32>) -> Option<i128> {
    match atom {
        Atom::Zero => Some(0),
        Atom::Val(p) if p.path.is_empty() => model.get(p.root as usize).copied(),
        Atom::KeyConst(KeyConst::Int(n)) => Some(*n),
        _ => None,
    }
}

fn verify_dbm_sound_for_model(
    dbm: &Dbm<u32>,
    atoms: &[Atom<u32>],
    model: &[i128],
    f_atoms: &[Atom<u32>],
    f_model: &[f64],
    seed: usize,
) {
    assert!(
        !dbm.unsat,
        "seed {seed}: solver falsely claimed UNSAT despite satisfying model {model:?}"
    );
    // Check all unary lower/upper/exact bounds and pairwise difference bounds.
    for (i, a) in atoms.iter().enumerate() {
        let Some(&va) = model.get(i) else { continue };
        if let Some(lb) = dbm.lb(a) {
            assert!(
                va >= lb,
                "seed {seed}: unsound lb({a:?}) = {lb} vs model {va}"
            );
        }
        if let Some(ub) = dbm.ub(a) {
            assert!(
                va <= ub,
                "seed {seed}: unsound ub({a:?}) = {ub} vs model {va}"
            );
        }
        if let Some(ex) = dbm.exact(a) {
            assert_eq!(
                va, ex,
                "seed {seed}: unsound exact({a:?}) = {ex} vs model {va}"
            );
        }
        if dbm.is_nonzero(a) {
            assert_ne!(va, 0, "seed {seed}: unsound is_nonzero({a:?})");
        }
        for (j, b) in atoms.iter().enumerate() {
            let Some(&vb) = model.get(j) else { continue };
            let diff = va - vb;
            // If solver claims `a - b <= diff - 1`, that contradicts model!
            assert!(
                !dbm.entails_le(a, b, diff - 1),
                "seed {seed}: unsound entails_le({a:?}, {b:?}, {}) when {va} - {vb} = {diff}",
                diff - 1
            );
            // If `va == vb`, solver must NOT claim `a != b`.
            if va == vb {
                assert!(
                    !dbm.entails_ne(a, b, 0),
                    "seed {seed}: unsound entails_ne({a:?}, {b:?}, 0) when {va} == {vb}"
                );
            }
        }
    }
    // Check float relations against `f_model`.
    for (i, fa) in f_atoms.iter().enumerate() {
        let Some(&va) = f_model.get(i) else { continue };
        if !va.is_finite() {
            assert!(
                !dbm.entails_float_bound(fa, FloatConstraint::Finite, None, false),
                "seed {seed}: unsound Finite on non-finite {va}"
            );
        }
        for (j, fb) in f_atoms.iter().enumerate() {
            let Some(&vb) = f_model.get(j) else { continue };
            if dbm.entails_float_bound(fa, FloatConstraint::Lt, Some(fb), false) {
                assert!(
                    va < vb,
                    "seed {seed}: unsound float Lt({fa:?}, {fb:?}) for ({va}, {vb})"
                );
            }
            if dbm.entails_float_bound(fa, FloatConstraint::Le, Some(fb), false) {
                assert!(
                    va <= vb,
                    "seed {seed}: unsound float Le({fa:?}, {fb:?}) for ({va}, {vb})"
                );
            }
        }
    }
}

#[test]
fn solver_concrete_model_soundness_2000_models() {
    let mut rng = Rng64(0x5EED_F00D_CAFE_BABEu64);
    let atoms: Vec<Atom<u32>> = (0..6u32).map(|i| Atom::Val(Place::local(i))).collect();
    let f_atoms: Vec<Atom<u32>> = (10..13u32).map(|i| Atom::Val(Place::local(i))).collect();
    let f_pool = [-10.0, -1.5, -0.0, 0.0, 0.5, 2.0, 8.5, f64::INFINITY];

    for seed in 0..2_000usize {
        // Generate two concrete integer models `m1`, `m2` and a float model `fm1`.
        let m1: Vec<i128> = (0..6).map(|_| rng.range_i128(-30, 30)).collect();
        let m2: Vec<i128> = (0..6).map(|_| rng.range_i128(-30, 30)).collect();
        let fm1: Vec<f64> = (0..3)
            .map(|_| {
                f_pool
                    .get(rng.range_usize(f_pool.len()))
                    .copied()
                    .unwrap_or(0.0)
            })
            .collect();

        let build_dbm_for = |rng: &mut Rng64, m: &[i128], fm: &[f64]| -> Dbm<u32> {
            let mut dbm: Dbm<u32> = Dbm::new();
            let mut sx = DualSimplex::new(6);
            for (i, &v) in m.iter().enumerate() {
                sx.set_lower(i, v - rng.range_i128(0, 10));
                sx.set_upper(i, v + rng.range_i128(0, 10));
            }
            for _ in 0..14 {
                let kind = rng.range_usize(8);
                let i = rng.range_usize(6);
                let j = rng.range_usize(6);
                let k = rng.range_usize(6);
                let (Some(&vi), Some(&vj), Some(&vk)) = (m.get(i), m.get(j), m.get(k)) else {
                    continue;
                };
                let (Some(ai), Some(aj), Some(ak)) = (atoms.get(i), atoms.get(j), atoms.get(k))
                else {
                    continue;
                };
                match kind {
                    0 => {
                        // Difference constraint `ai - aj <= (vi - vj) + slack`
                        let slack = rng.range_i128(0, 6);
                        dbm.add_le(ai.clone(), aj.clone(), (vi - vj) + slack);
                    }
                    1 => {
                        // Unary bound `ai >= vi - slack` and `ai <= vi + slack`
                        let slack = rng.range_i128(0, 6);
                        dbm.add_le(Atom::Zero, ai.clone(), -(vi - slack));
                        dbm.add_le(ai.clone(), Atom::Zero, vi + slack);
                    }
                    2 => {
                        // Disequality if true in model
                        let c = rng.range_i128(-3, 3);
                        if vi - vj != c {
                            dbm.add_ne(ai.clone(), aj.clone(), c);
                        }
                    }
                    3 => {
                        // Linear inequality `c1*ai + c2*aj + c3*ak <= rhs`
                        let c1 = rng.range_i128(-3, 3);
                        let c2 = rng.range_i128(-3, 3);
                        let c3 = rng.range_i128(-2, 2);
                        let lhs = c1 * vi + c2 * vj + c3 * vk;
                        let rhs = lhs + rng.range_i128(0, 5);
                        let terms = vec![(ai.clone(), c1), (aj.clone(), c2), (ak.clone(), c3)];
                        dbm.add_lin_le(&terms, rhs);
                        sx.add_le(&[(i, c1), (j, c2), (k, c3)], rhs);
                    }
                    4 => {
                        // Tnum range abstraction satisfied by `vi`
                        let lo = vi - rng.range_i128(0, 5);
                        let hi = vi + rng.range_i128(0, 5);
                        dbm.add_tnum(ai.clone(), Tnum::from_range(Some(lo), Some(hi)));
                    }
                    5 => {
                        // Disjunctive clause where at least one disjunct holds in `m`
                        let d1 =
                            ProofPred::diff_le(Some(ai.clone()), None, vi + rng.range_i128(0, 3));
                        let d2 =
                            ProofPred::diff_le(Some(aj.clone()), None, vj - rng.range_i128(1, 5));
                        dbm.assume(&ProofPred::or(vec![d1, d2]));
                    }
                    6 => {
                        // EUF pure function congruence: `f(x) = f(y)` when `vx == vy`
                        if vi == vj {
                            let r1 = Atom::Val(Place::local(20));
                            let r2 = Atom::Val(Place::local(21));
                            dbm.add_pure_app(7, vec![ai.clone()], r1.clone());
                            dbm.add_pure_app(7, vec![aj.clone()], r2.clone());
                            dbm.add_eq(ai.clone(), aj.clone(), 0);
                            assert!(
                                dbm.entails_le(&r1, &r2, 0) && dbm.entails_le(&r2, &r1, 0),
                                "seed {seed}: EUF congruence missed equal inputs"
                            );
                        }
                    }
                    _ => {
                        // Float bounds satisfied by `fm`
                        let fi_idx = rng.range_usize(3);
                        let fj_idx = rng.range_usize(3);
                        if let (Some(&fva), Some(&fvb), Some(fa), Some(fb)) = (
                            fm.get(fi_idx),
                            fm.get(fj_idx),
                            f_atoms.get(fi_idx),
                            f_atoms.get(fj_idx),
                        ) {
                            if fva.is_finite() {
                                dbm.add_float_bound(
                                    fa.clone(),
                                    FloatConstraint::Finite,
                                    None,
                                    false,
                                );
                            }
                            if fva < fvb {
                                dbm.add_float_bound(
                                    fa.clone(),
                                    FloatConstraint::Lt,
                                    Some(fb),
                                    false,
                                );
                            } else if fva <= fvb {
                                dbm.add_float_bound(
                                    fa.clone(),
                                    FloatConstraint::Le,
                                    Some(fb),
                                    false,
                                );
                            }
                        }
                    }
                }
            }
            // DualSimplex must never falsely report Unsat on a model-satisfied LIA system.
            assert_ne!(
                sx.check_sat(),
                SatResult::Unsat,
                "seed {seed}: DualSimplex falsely returned Unsat on model {m:?}"
            );
            dbm
        };

        let mut d1 = build_dbm_for(&mut rng, &m1, &fm1);
        verify_dbm_sound_for_model(&d1, &atoms, &m1, &f_atoms, &fm1, seed);

        // Verify a random linear entailment query against `m1`.
        let c0 = rng.range_i128(-2, 2);
        let c1 = rng.range_i128(-2, 2);
        if let (Some(a0), Some(a1), Some(&v0), Some(&v1)) =
            (atoms.first(), atoms.get(1), m1.first(), m1.get(1))
        {
            let actual = c0 * v0 + c1 * v1;
            let false_goal =
                ProofPred::lin_le(vec![(a0.clone(), c0), (a1.clone(), c1)], actual - 1);
            assert!(
                !d1.entails_mut(&false_goal),
                "seed {seed}: unsound lin_le entailment {c0}*x0 + {c1}*x1 <= {} vs actual {actual}",
                actual - 1
            );
            assert_eq!(eval_atom(&m1, a0), Some(v0));
        }

        // Verify `scope` rollback preserves exact satisfiability & bounds.
        let lb0_before = atoms.first().and_then(|a| d1.lb(a));
        d1.scope(|sc| {
            if let Some(a0) = atoms.first() {
                sc.add_le(a0.clone(), Atom::Zero, -1000);
                sc.add_le(Atom::Zero, a0.clone(), -1000);
                assert!(sc.unsat);
            }
        });
        assert!(!d1.unsat, "seed {seed}: scope failed to rollback unsat");
        assert_eq!(atoms.first().and_then(|a| d1.lb(a)), lb0_before);

        // Verify `join` and `widen` remain sound for BOTH `m1` and `m2`.
        let d2 = build_dbm_for(&mut rng, &m2, &fm1);
        let joined = Dbm::join(&d1, &d2);
        verify_dbm_sound_for_model(&joined, &atoms, &m1, &f_atoms, &fm1, seed);
        verify_dbm_sound_for_model(&joined, &atoms, &m2, &f_atoms, &fm1, seed);

        let widened = Dbm::widen(&d1, &d2);
        verify_dbm_sound_for_model(&widened, &atoms, &m1, &f_atoms, &fm1, seed);
        verify_dbm_sound_for_model(&widened, &atoms, &m2, &f_atoms, &fm1, seed);
    }
}

// ---------------------------------------------------------------------------
// 4. Optional Z3 SMT-LIB2 cross-check (`#[ignore]`)
// ---------------------------------------------------------------------------

#[test]
#[ignore = "requires z3 binary in PATH"]
fn optional_z3_smtlib2_crosscheck_unsat_agreements() {
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    let mut rng = Rng64(0x23_53_4D_54u64);
    let atoms: Vec<Atom<u32>> = (0..4u32).map(|i| Atom::Val(Place::local(i))).collect();

    for case in 0..100usize {
        let mut dbm: Dbm<u32> = Dbm::new();
        let mut smt = String::from(
            "(set-logic QF_LIA)\n(declare-const x0 Int)\n(declare-const x1 Int)\n(declare-const x2 Int)\n(declare-const x3 Int)\n",
        );
        for _ in 0..8 {
            let i = rng.range_usize(4);
            let j = rng.range_usize(4);
            let c1 = rng.range_i128(-3, 3);
            let c2 = rng.range_i128(-3, 3);
            let rhs = rng.range_i128(-10, 10);
            let (Some(ai), Some(aj)) = (atoms.get(i), atoms.get(j)) else {
                continue;
            };
            dbm.add_lin_le(&[(ai.clone(), c1), (aj.clone(), c2)], rhs);
            smt.push_str(&format!(
                "(assert (<= (+ (* {c1} x{i}) (* {c2} x{j})) {rhs}))\n"
            ));
        }
        smt.push_str("(check-sat)\n");
        if dbm.unsat {
            let mut child = Command::new("z3")
                .arg("-in")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .expect("spawn z3");
            if let Some(mut stdin) = child.stdin.take() {
                stdin.write_all(smt.as_bytes()).expect("write smt");
            }
            let out = child.wait_with_output().expect("wait z3");
            let verdict = String::from_utf8_lossy(&out.stdout);
            assert!(
                verdict.trim() == "unsat",
                "case {case}: Ril solver claimed UNSAT but Z3 returned `{}` for:\n{smt}",
                verdict.trim()
            );
        }
    }
}
