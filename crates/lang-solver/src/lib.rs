#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

//! Standalone layered proof solver for Ril:
//! - Layer 0: EUF pure function congruence & equality closure
//! - Layer 1: Sparse potential-maintained Difference-Bound Matrix (DBM) + disequalities
//! - Layer 2: Lazy Dual Simplex for general Linear Integer Arithmetic (LIA)
//! - Layer 3: Targeted 2D stride / rectangle product bounds & isolated IEEE-754 `f64` domain

pub mod euf;
pub mod float_domain;
pub mod graph;
pub mod linexpr;
pub mod model;
pub mod path;
pub mod pred;
pub mod simplex;
pub mod theories;
pub mod tnum;

pub const MAX_DBM_ATOMS: usize = 2048;
pub(crate) const MAX_FM_PAIRS: usize = 256;
pub(crate) const MAX_CLAUSES: usize = 24;
pub(crate) const MAX_CLAUSE_WIDTH: usize = 4;
pub(crate) const MAX_FLOAT_RELS: usize = 128;
pub const MAX_FORALLS: usize = 32;

/// Identifier type for root variables tracked inside [`Place`] and [`Dbm`].
pub trait RootId: Copy + Eq + std::hash::Hash + Ord + std::fmt::Debug {}
impl<T: Copy + Eq + std::hash::Hash + Ord + std::fmt::Debug> RootId for T {}

pub use euf::{EufId, EufTable, EufTerm};
pub use float_domain::{FloatFacts, FloatWidth};
pub use graph::{Dbm, ForallFact, PostLenBounds, extract_post_len_bounds, preds_entail};
pub use linexpr::LinExpr;
pub use path::{PathStep, Place, ProofPlace};
pub use pred::{Atom, FloatConstraint, KeyConst, ProofAtom, ProofPred};
pub use simplex::{DualSimplex, SatResult, canonicalize_lin_le};
pub use tnum::{TailBits, Tnum};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn map_key_named_inner_does_not_collide_with_wrapper_inner_step() {
        let m_root: u32 = 1;
        let m_place = Place::local(m_root);
        let m_inner_key = Place {
            root: m_root,
            path: vec![PathStep::key("#inner")],
        };
        let m_wrapper_inner = Place {
            root: m_root,
            path: vec![PathStep::Inner],
        };

        let mut dbm: Dbm<u32> = Dbm::new();
        dbm.add_eq(Atom::Len(m_place.clone()), Atom::Zero, 5);
        dbm.ensure_atom(Atom::Len(m_inner_key.clone()));
        dbm.ensure_atom(Atom::Len(m_wrapper_inner.clone()));

        // Real nominal wrapper `m._` inherits `len(m._) == len(m)`.
        assert_eq!(dbm.exact(&Atom::Len(m_wrapper_inner)), Some(5));
        // Map entry `m["#inner"]` MUST NOT inherit `len(m)`!
        assert_eq!(dbm.exact(&Atom::Len(m_inner_key.clone())), None);

        // Nor may `k in m["#inner"]` collide with `k not in m`.
        let key = Atom::KeyConst(KeyConst::str("k"));
        dbm.add_not_contains(Atom::Val(m_place.clone()), key.clone());
        dbm.add_contains(Atom::Val(m_inner_key), key.clone());
        assert!(!dbm.unsat);
        assert!(!dbm.entails_contains(&Atom::Val(m_place), &key));
    }

    #[test]
    fn path_step_variants_are_distinct_for_zero_index_tuple_and_key() {
        let p_tuple = Place {
            root: 1u32,
            path: vec![PathStep::Tuple(0)],
        };
        let p_index = Place {
            root: 1u32,
            path: vec![PathStep::Index(0)],
        };
        let p_key = Place {
            root: 1u32,
            path: vec![PathStep::key("0")],
        };
        let p_field = Place {
            root: 1u32,
            path: vec![PathStep::field("0")],
        };
        assert_ne!(p_tuple, p_index);
        assert_ne!(p_tuple, p_key);
        assert_ne!(p_index, p_key);
        assert_ne!(p_field, p_tuple);
    }

    #[test]
    fn forget_clears_float_rel_clauses_and_wrapper_contains() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        let y = Atom::Val(Place::local(2));
        dbm.add_float_bound(x.clone(), FloatConstraint::Lt, Some(&y), false);
        assert!(dbm.entails_float_bound(&x, FloatConstraint::Lt, Some(&y), false));
        dbm.assume(&ProofPred::or(vec![
            ProofPred::diff_le(Some(x.clone()), None, 0),
            ProofPred::diff_le(Some(y.clone()), None, 0),
        ]));
        dbm.forget(&x);
        // After forgetting `x`, stale `x < y` float_rel and clauses mentioning `x` must be gone.
        assert!(!dbm.entails_float_bound(&x, FloatConstraint::Lt, Some(&y), false));
        dbm.add_le(Atom::Zero, x.clone(), -1); // x >= 1
        dbm.add_le(Atom::Zero, y.clone(), -1); // y >= 1
        assert!(!dbm.unsat);

        // Wrapper `m._` membership must also be cleared on `forget(&Val(m))`.
        let m = Place::local(3);
        let m_inner = Place {
            root: 3,
            path: vec![PathStep::Inner],
        };
        let k = Atom::KeyConst(KeyConst::str("a"));
        dbm.add_contains(Atom::Val(m_inner.clone()), k.clone());
        assert!(dbm.entails_contains(&Atom::Val(m.clone()), &k));
        dbm.forget(&Atom::Val(m.clone()));
        assert!(!dbm.entails_contains(&Atom::Val(m), &k));
        assert!(!dbm.entails_contains(&Atom::Val(m_inner), &k));
    }

    #[test]
    fn negate_overflow_does_not_cause_false_unsat_in_clauses() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        let y = Atom::Val(Place::local(2));
        // `x <= i128::MIN` cannot be negated without overflow; `propagate_clauses` must keep it.
        dbm.assume(&ProofPred::or(vec![
            ProofPred::diff_le(Some(x.clone()), None, i128::MIN),
            ProofPred::diff_le(Some(y.clone()), None, -1),
        ]));
        dbm.add_le(Atom::Zero, y, 0); // y >= 0 eliminates second disjunct
        assert!(!dbm.unsat);
        assert!(
            ProofPred::diff_le(Some(x), None, i128::MIN)
                .try_negate()
                .is_none()
        );
    }

    #[test]
    fn simplex_overflow_never_returns_false_unsat() {
        let mut sx = DualSimplex::new(2);
        sx.set_lower(0, i128::MIN + 1);
        sx.set_upper(0, i128::MAX - 1);
        sx.set_lower(1, i128::MIN + 1);
        sx.set_upper(1, i128::MAX - 1);
        sx.add_le(&[(0, 1), (1, -1)], i128::MAX);
        assert_ne!(sx.check_sat(), SatResult::Unsat);
    }

    #[test]
    fn join_is_symmetric_and_widens_lin_le_rhs() {
        let x = Atom::Val(Place::local(1));
        let y = Atom::Val(Place::local(2));
        let mut a: Dbm<u32> = Dbm::new();
        let mut b: Dbm<u32> = Dbm::new();
        // a: 2x + y <= 4, b: 2x + y <= 6 => join should entail 2x + y <= 6
        a.add_lin_le(&[(x.clone(), 2), (y.clone(), 1)], 4);
        b.add_lin_le(&[(x.clone(), 2), (y.clone(), 1)], 6);
        let j1 = Dbm::join(&a, &b);
        let j2 = Dbm::join(&b, &a);
        let goal = ProofPred::lin_le(vec![(x, 2), (y, 1)], 6);
        assert!(j1.entails(&goal));
        assert!(j2.entails(&goal));
    }

    #[test]
    fn proof_f64_const_entails_and_signed_zero_not_distinct() {
        let a = ProofAtom::Const(KeyConst::F64(1.5f64.to_bits()));
        let goal = ProofPred::FloatBound {
            atom: a,
            constraint: FloatConstraint::Finite,
            rhs: None,
            negated: false,
        };
        assert!(preds_entail(&[], &goal));

        // +0.0 and -0.0 must NOT be treated as distinct keys.
        let dbm: Dbm<u32> = Dbm::new();
        let pz = Atom::KeyConst(KeyConst::F64(0.0f64.to_bits()));
        let nz = Atom::KeyConst(KeyConst::F64((-0.0f64).to_bits()));
        assert!(!dbm.atom_distinct_key(&pz, &nz));
        assert!(dbm.atom_same_key(&pz, &nz));

        let pz32 = Atom::KeyConst(KeyConst::F32(0.0f32.to_bits()));
        let nz32 = Atom::KeyConst(KeyConst::F32((-0.0f32).to_bits()));
        assert!(!dbm.atom_distinct_key(&pz32, &nz32));
        assert!(dbm.atom_same_key(&pz32, &nz32));
    }

    #[test]
    fn f32_float_width_exact_int_overflow_and_narrow() {
        // 2^24 is exact in f32; 2^24 + 1 rounds outward and stays finite.
        let exact =
            FloatFacts::from_int_range_with(FloatWidth::F32, Some(16_777_216), Some(16_777_216));
        assert!(exact.finite);
        assert_eq!(exact.lo, Some((16_777_216.0, true)));
        assert_eq!(exact.hi, Some((16_777_216.0, true)));

        // 2.0e38 + 2.0e38 overflows f32::MAX (~3.4e38) so F32 loses finiteness, while F64 keeps it.
        let big = FloatFacts::from_const_f32(2.0e38f32);
        let sum_f32 = big.add_with(FloatWidth::F32, &big);
        let sum_f64 = big.add_with(FloatWidth::F64, &big);
        assert!(!sum_f32.finite);
        assert!(sum_f64.finite);

        // Narrowing an f64 outside f32::MAX loses finiteness.
        let huge_f64 = FloatFacts::from_const(1.0e39);
        assert!(huge_f64.finite);
        let narrowed = huge_f64.narrow_to_f32();
        assert!(!narrowed.finite);
    }

    #[test]
    fn float_clause_unit_propagates_on_add_float_bound() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        let r = Atom::Val(Place::local(2));
        // Finite(x) => NonNegativeFloat(r)  ===  !Finite(x) || r >= 0.0
        dbm.assume(&ProofPred::or(vec![
            ProofPred::FloatBound {
                atom: x.clone(),
                constraint: FloatConstraint::Finite,
                rhs: None,
                negated: true,
            },
            ProofPred::FloatBound {
                atom: r.clone(),
                constraint: FloatConstraint::Ge,
                rhs: Some(Atom::KeyConst(KeyConst::F64(0.0f64.to_bits()))),
                negated: false,
            },
        ]));
        dbm.add_float_bound(x, FloatConstraint::Finite, None, false);
        assert!(dbm.entails_float_bound(
            &r,
            FloatConstraint::Ge,
            Some(&Atom::KeyConst(KeyConst::F64(0.0f64.to_bits()))),
            false,
        ));
    }

    #[test]
    fn is_tag_entailment_contradiction_join_and_forget() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        dbm.add_is_tag(x.clone(), "Some".to_owned());
        assert!(dbm.entails_is_tag(&x, "Some"));
        assert!(dbm.entails_not_tag(&x, "None"));
        assert!(!dbm.entails_is_tag(&x, "None"));

        let mut bad = dbm.clone();
        bad.add_is_tag(x.clone(), "None".to_owned());
        assert!(bad.unsat);

        let mut bad2 = dbm.clone();
        bad2.add_not_tag(x.clone(), "Some".to_owned());
        assert!(bad2.unsat);

        let mut b: Dbm<u32> = Dbm::new();
        b.add_is_tag(x.clone(), "Ok".to_owned());
        b.add_not_tag(x.clone(), "None".to_owned());
        let joined = Dbm::join(&dbm, &b);
        assert!(!joined.entails_is_tag(&x, "Some"));
        assert!(joined.entails_not_tag(&x, "None"));

        let mut cleared = dbm.clone();
        cleared.forget(&x);
        assert!(!cleared.entails_is_tag(&x, "Some"));
        assert!(!cleared.entails_not_tag(&x, "None"));
    }

    #[test]
    fn tnum_signed_infinite_prefix_and_dbm_boundary_snap() {
        // Infinite-prefix negative bit ops: `~0 == -1`, `-1 & 7 == 7`.
        let neg1 = Tnum::from_const(0).bitnot();
        assert_eq!(neg1.exact_i128(), Some(-1));
        assert_eq!(neg1.bitand(Tnum::from_const(7)).exact_i128(), Some(7));

        // Even bitmask + `n >= 1` snaps DBM lower bound to `n >= 2`.
        let mut dbm: Dbm<u32> = Dbm::new();
        let n = Atom::Val(Place::local(1));
        dbm.add_le(Atom::Zero, n.clone(), -1); // n >= 1
        dbm.add_tnum(
            n.clone(),
            Tnum {
                val: 0,
                mask: !1u128,
                tail: TailBits::Any,
                known_pow2: false,
            },
        );
        assert_eq!(dbm.lb(&n), Some(2));
        assert!(!dbm.unsat);
    }

    #[test]
    fn true_lia_gomory_and_branch_and_bound_refutes_parity_gap() {
        // `2x == 1` is LP-satisfiable (`x = 0.5`) but LIA-UNSAT over Z.
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        dbm.add_lin_le(&[(x.clone(), 2)], 1);
        dbm.add_lin_le(&[(x, -2)], -1);
        assert!(dbm.unsat);

        // `2x + 2y == 3` is LP-satisfiable but LIA-UNSAT over Z.
        let mut dbm2: Dbm<u32> = Dbm::new();
        let a = Atom::Val(Place::local(2));
        let b = Atom::Val(Place::local(3));
        dbm2.add_lin_le(&[(a.clone(), 2), (b.clone(), 2)], 3);
        dbm2.add_lin_le(&[(a, -2), (b, -2)], -3);
        assert!(dbm2.unsat);

        // Single-variable negative-coefficient `c * v <= rhs` bounds (`-v <= 7 => v >= -7`, `-2v <= -5 => v >= 3`).
        let mut sx = DualSimplex::new(3);
        sx.add_le(&[(1, 1)], -7);
        sx.add_le(&[(1, -1)], 7); // v == -7 must be SAT!
        sx.add_le(&[(2, -2)], -5); // -2*v2 <= -5 => v2 >= 3
        assert_eq!(sx.check_sat(), SatResult::Sat);
        assert_eq!(sx.lower_int(1), Some(-7));
        assert_eq!(sx.upper_int(1), Some(-7));
        assert_eq!(sx.lower_int(2), Some(3));
    }

    #[test]
    fn ieee754_overflow_underflow_int_to_f64_and_transitive_rel() {
        // Overflow guard: `1e308 + 1e308` overflows to `+inf`, MUST NOT claim `Finite`.
        let huge = FloatFacts::from_const(1e308);
        let sum = huge.add(&huge);
        assert!(!sum.is_finite_known());

        // Underflow guard: `1e-300 * 1e-300` underflows to `0.0`, MUST NOT claim `NonZero`.
        let tiny = FloatFacts::from_const(1e-300);
        let prod = tiny.mul(&tiny);
        assert!(!prod.non_zero);

        // `int -> f64` only proves `Finite` when BOTH bounds are finite `i128`s.
        assert!(!FloatFacts::from_int_range(Some(0), None).is_finite_known());
        let bounded = FloatFacts::from_int_range(Some(-10), Some(10));
        assert!(bounded.is_finite_known());
        assert!(bounded.lo.is_some_and(|(l, _)| l <= -10.0));
        assert!(bounded.hi.is_some_and(|(h, _)| h >= 10.0));

        // Transitive `float_rel`: `a <= b && b < c => a < c`.
        let mut dbm: Dbm<u32> = Dbm::new();
        let a = Atom::Val(Place::local(1));
        let b = Atom::Val(Place::local(2));
        let c = Atom::Val(Place::local(3));
        dbm.add_float_bound(a.clone(), FloatConstraint::Le, Some(&b), false);
        dbm.add_float_bound(b, FloatConstraint::Lt, Some(&c), false);
        assert!(dbm.entails_float_bound(&a, FloatConstraint::Lt, Some(&c), false));
    }

    #[test]
    fn euf_mccarthy_row_swap_and_map_cardinality_clique() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let arr = Place::local(1);
        let i = Atom::Val(Place::local(2));
        let j = Atom::Val(Place::local(3));
        let v = Atom::Val(Place::local(4));
        let r1 = Atom::Val(Place::local(5));
        let r2 = Atom::Val(Place::local(6));
        dbm.add_ne(i.clone(), j.clone(), 0); // i != j
        dbm.add_store(&arr, i.clone(), v.clone()); // arr' = store(arr, i, v)
        dbm.add_store(&arr, j.clone(), Atom::KeyConst(KeyConst::Int(99))); // arr'' = store(arr', j, 99)
        dbm.add_select(&arr, i.clone(), r1.clone()); // r1 == arr''[i] == v
        dbm.add_select(&arr, j.clone(), r2.clone()); // r2 == arr''[j] == 99
        assert!(dbm.entails_le(&r1, &v, 0) && dbm.entails_le(&v, &r1, 0));
        assert_eq!(dbm.exact(&r2), Some(99));

        // Distinct-key Map cardinality clique: 3 distinct string keys => `len(m) >= 3`.
        let m = Place::local(10);
        dbm.add_contains(Atom::Val(m.clone()), Atom::KeyConst(KeyConst::str("a")));
        dbm.add_contains(Atom::Val(m.clone()), Atom::KeyConst(KeyConst::str("b")));
        dbm.add_contains(Atom::Val(m.clone()), Atom::KeyConst(KeyConst::str("c")));
        assert!(dbm.lb(&Atom::Len(m)).is_some_and(|l| l >= 3));
    }

    #[test]
    fn dbm_widen_and_subsumes_preserves_stabilized_loop_invariant() {
        let i = Atom::Val(Place::local(1));
        let n = Atom::Val(Place::local(2));
        let out_len = Atom::Len(Place::local(3));
        let mut s1: Dbm<u32> = Dbm::new();
        s1.add_le(Atom::Zero, i.clone(), 0);
        s1.add_le(i.clone(), Atom::Zero, 1); // drifting: 1 -> 2
        s1.add_le(i.clone(), n.clone(), 0); // stable: i <= n
        s1.add_eq(out_len.clone(), i.clone(), 0); // stable: len(out) == i

        let mut s2: Dbm<u32> = Dbm::new();
        s2.add_le(Atom::Zero, i.clone(), 0);
        s2.add_le(i.clone(), Atom::Zero, 2); // drifted!
        s2.add_le(i.clone(), n.clone(), 0);
        s2.add_eq(out_len.clone(), i.clone(), 0);

        let w = Dbm::widen(&s1, &s2);
        assert!(w.entails_le(&Atom::Zero, &i, 0));
        assert_eq!(w.ub(&i), None); // drifting upper bound widened to +∞
        assert!(w.entails_le(&i, &n, 0));
        assert!(w.entails_le(&out_len, &i, 0) && w.entails_le(&i, &out_len, 0));
        assert!(Dbm::subsumes(&w, &s1));
        assert!(Dbm::subsumes(&w, &s2));
    }

    fn assert_dbm_eq(a: &Dbm<u32>, b: &Dbm<u32>) {
        assert_eq!(a.unsat, b.unsat, "unsat mismatch");
        assert_eq!(a.next_temp, b.next_temp, "next_temp mismatch");
        assert_eq!(a.atoms, b.atoms, "atoms mismatch");
        assert_eq!(a.index, b.index, "index mismatch");
        assert_eq!(a.pot, b.pot, "pot mismatch");
        assert_eq!(
            a.out_edges.len(),
            b.out_edges.len(),
            "out_edges len mismatch"
        );
        for (i, (oa, ob)) in a.out_edges.iter().zip(b.out_edges.iter()).enumerate() {
            let mut sa = oa.clone();
            let mut sb = ob.clone();
            sa.sort_unstable();
            sb.sort_unstable();
            assert_eq!(sa, sb, "out_edges[{i}] mismatch");
        }
        assert_eq!(a.in_edges.len(), b.in_edges.len(), "in_edges len mismatch");
        for (i, (ia, ib)) in a.in_edges.iter().zip(b.in_edges.iter()).enumerate() {
            let mut sa = ia.clone();
            let mut sb = ib.clone();
            sa.sort_unstable();
            sb.sort_unstable();
            assert_eq!(sa, sb, "in_edges[{i}] mismatch");
        }
        assert_eq!(a.non_equal, b.non_equal, "non_equal mismatch");
        assert_eq!(a.sum_le, b.sum_le, "sum_le mismatch");
        assert_eq!(a.diff_eq, b.diff_eq, "diff_eq mismatch");
        assert_eq!(a.contains, b.contains, "contains mismatch");
        assert_eq!(a.not_contains, b.not_contains, "not_contains mismatch");
        assert_eq!(a.bool_facts, b.bool_facts, "bool_facts mismatch");
        assert_eq!(a.tag_eq, b.tag_eq, "tag_eq mismatch");
        assert_eq!(a.tag_ne, b.tag_ne, "tag_ne mismatch");
        assert_eq!(a.lin_le, b.lin_le, "lin_le mismatch");
        assert_eq!(a.mul_le, b.mul_le, "mul_le mismatch");
        assert_eq!(a.prod_eq, b.prod_eq, "prod_eq mismatch");
        assert_eq!(a.float_facts, b.float_facts, "float_facts mismatch");
        assert_eq!(a.float_rel, b.float_rel, "float_rel mismatch");
        assert_eq!(a.tnum, b.tnum, "tnum mismatch");
        assert_eq!(a.foralls, b.foralls, "foralls mismatch");
        assert_eq!(a.clauses, b.clauses, "clauses mismatch");
    }

    #[test]
    fn dbm_scope_rollback_matches_clone_across_all_layers() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        let y = Atom::Val(Place::local(2));
        let z = Atom::Val(Place::local(3));
        let w = Atom::Val(Place::local(4));
        let m = Place::local(5);
        let f = Atom::Val(Place::local(6));
        let g = Atom::Val(Place::local(7));

        // Seed baseline facts across all solver layers.
        dbm.add_le(Atom::Zero, x.clone(), 0); // x >= 0
        dbm.add_le(x.clone(), y.clone(), 5); // x - y <= 5
        dbm.add_ne(x.clone(), Atom::Zero, 0); // x != 0
        dbm.add_sum_le(x.clone(), y.clone(), z.clone(), 10);
        dbm.add_contains(Atom::Val(m.clone()), Atom::KeyConst(KeyConst::str("k1")));
        dbm.add_bool_atom(w.clone(), true);
        dbm.add_is_tag(Atom::Val(Place::local(8)), "Some");
        dbm.add_tnum(x.clone(), Tnum::from_range(Some(0), Some(255)));
        dbm.add_float_bound(f.clone(), FloatConstraint::Finite, None, false);
        dbm.add_forall(
            m.clone(),
            Atom::Zero,
            Atom::Len(m.clone()),
            ProofPred::diff_le(None, Some(Atom::QuantElem), 0),
        );
        dbm.assume(&ProofPred::or(vec![
            ProofPred::diff_le(Some(x.clone()), None, 10),
            ProofPred::diff_le(Some(y.clone()), None, 10),
        ]));

        let baseline = dbm.clone();

        // Scope 1: Fine-grained Layer 0-3 mutations + nested scope + unsat contradiction.
        let inner_unsat = dbm.scope(|d| {
            let t = d.fresh_temp();
            d.add_le(x.clone(), y.clone(), 1); // tighten existing edge + shift potentials
            d.add_le(y.clone(), t.clone(), 3); // new atom + new edge
            d.add_ne(y.clone(), z.clone(), 2);
            d.add_diff_eq(t.clone(), z.clone(), x.clone(), 1);
            d.add_contains(Atom::Val(m.clone()), Atom::KeyConst(KeyConst::str("k2")));
            d.add_not_contains(Atom::Val(m.clone()), Atom::KeyConst(KeyConst::str("k3")));
            d.add_bool_atom(Atom::Val(Place::local(9)), false);
            d.add_not_tag(Atom::Val(Place::local(10)), "None");
            d.add_lin_le(&[(x.clone(), 2), (y.clone(), 3)], 100);
            d.add_mul_le(x.clone(), y.clone(), z.clone());
            d.add_prod_eq(t.clone(), x.clone(), y.clone());
            d.add_float_bound(f.clone(), FloatConstraint::Lt, Some(&g), false);
            d.add_tnum(y.clone(), Tnum::from_const(7));
            d.add_store(&m, x.clone(), y.clone());

            let mid = d.clone();
            let nested_unsat = d.scope(|inner| {
                // Force negative cycle + unsat inside nested scope.
                inner.add_le(x.clone(), Atom::Zero, -1);
                assert!(inner.unsat);
                inner.unsat
            });
            assert_dbm_eq(d, &mid);
            nested_unsat
        });
        assert!(inner_unsat);
        assert_dbm_eq(&dbm, &baseline);

        // Scope 2: Bulk destructive operations (`forget`, `project_out`, `Or` join, `on_array_permutation_foralls`).
        dbm.scope(|d| {
            d.add_le(x.clone(), Atom::Zero, 4);
            d.on_array_permutation_foralls(&m);
            d.forget(&y);
            d.project_out(|a| a == &z);
            d.assume(&ProofPred::or(vec![
                ProofPred::diff_le(Some(x.clone()), None, 2),
                ProofPred::diff_le(Some(x.clone()), None, 3),
            ]));
            assert!(d.ub(&x).is_some_and(|u| u <= 3));
        });
        assert_dbm_eq(&dbm, &baseline);

        // Scope 3: `entails_mut` & `entails_under_mut` with clauses + sign splits must leave `dbm` unchanged.
        let mut sign_dbm: Dbm<u32> = Dbm::new();
        sign_dbm.add_ne(x.clone(), Atom::Zero, 0);
        sign_dbm.assume(&ProofPred::or(vec![
            ProofPred::diff_le(Some(x.clone()), None, -1),
            ProofPred::diff_le(None, Some(y.clone()), -5),
        ]));
        let sign_baseline = sign_dbm.clone();
        let goal = ProofPred::or(vec![
            ProofPred::diff_le(Some(x.clone()), None, -1),
            ProofPred::diff_le(None, Some(y.clone()), -1),
        ]);
        assert_eq!(sign_dbm.entails(&goal), sign_dbm.entails_mut(&goal));
        assert!(sign_dbm.entails_mut(&goal));
        assert_dbm_eq(&sign_dbm, &sign_baseline);
    }

    #[test]
    fn phase4_solver_upgrades_tnum_ne_clauses_euf_bridge_slack_tighten_and_project_assign() {
        let x = Atom::Val(Place::local(1));
        let y = Atom::Val(Place::local(2));
        let z = Atom::Val(Place::local(3));
        let r1 = Atom::Val(Place::local(4));
        let r2 = Atom::Val(Place::local(5));

        // 1. Tnum disjointness in `entails_ne` / `is_nonzero`
        let mut tdbm: Dbm<u32> = Dbm::new();
        tdbm.add_tnum(x.clone(), Tnum::any().bitor(Tnum::from_const(1))); // odd => != 0
        assert!(tdbm.is_nonzero(&x));
        tdbm.add_tnum(y.clone(), Tnum::from_const(0).bitor(Tnum::any().shl(1))); // even
        assert!(tdbm.entails_ne(&x, &y, 0));

        // 2. 1-hop DBM adjacency + unrelated clause preservation in `entails_via_clauses`
        let mut cdbm: Dbm<u32> = Dbm::new();
        cdbm.add_eq(x.clone(), y.clone(), 0); // x == y (1-hop non-Zero link)
        // Clause 1 mentions `y` (not `x`): `y >= 10 || z >= 10`
        cdbm.assume(&ProofPred::or(vec![
            ProofPred::diff_le(None, Some(y.clone()), -10),
            ProofPred::diff_le(None, Some(z.clone()), -10),
        ]));
        // Clause 2: `z < 10 || y >= 5`
        cdbm.assume(&ProofPred::or(vec![
            ProofPred::diff_le(Some(z.clone()), None, 9),
            ProofPred::diff_le(None, Some(y.clone()), -5),
        ]));
        // Splitting Clause 1 with Clause 2 preserved proves `x >= 5`!
        assert!(cdbm.entails_mut(&ProofPred::diff_le(None, Some(x.clone()), -5)));

        // 3. `add_le_idx` DBM -> EUF equality merge triggers congruence closure
        let mut edbm: Dbm<u32> = Dbm::new();
        edbm.add_pure_app(99, vec![x.clone()], r1.clone());
        edbm.add_pure_app(99, vec![y.clone()], r2.clone());
        edbm.add_le(x.clone(), y.clone(), 0);
        edbm.add_le(y.clone(), x.clone(), 0);
        assert!(edbm.entails_le(&r1, &r2, 0) && edbm.entails_le(&r2, &r1, 0));

        // 4. `assign_via_temp` preserves exact linear relation via `project_out`
        let mut adbm: Dbm<u32> = Dbm::new();
        adbm.add_lin_le(&[(x.clone(), 2), (y.clone(), -1)], 0); // 2*x <= y
        adbm.assign_via_temp(x.clone(), |d, tmp| {
            d.add_eq(tmp.clone(), x.clone(), 1); // x := x + 1 => x_old == tmp - 1
        });
        // Expect `2*(x - 1) <= y`, i.e., `2*x - y <= 2`.
        assert!(adbm.entails(&ProofPred::lin_le(vec![(x.clone(), 2), (y.clone(), -1)], 2)));

        // 5. Slack-row `tighten_bounds_pass` derives tight upper bound from `2*x <= 10`
        let mut sdbm: Dbm<u32> = Dbm::new();
        sdbm.add_le(Atom::Zero, x.clone(), 0);
        sdbm.add_le(Atom::Zero, y.clone(), 0);
        sdbm.add_lin_le(&[(x.clone(), 2), (y.clone(), 1)], 10);
        // Since y >= 0 and 2*x + y <= 10, slack-row tightening deduces `x <= 5` directly in DBM!
        assert_eq!(sdbm.ub(&x), Some(5));

        // 6. `Dbm::subsumes` checks EUF equalities
        let mut e_sup: Dbm<u32> = Dbm::new();
        e_sup.add_pure_app(99, vec![x.clone()], r1.clone());
        e_sup.add_pure_app(99, vec![x.clone()], r2.clone());
        let e_sub: Dbm<u32> = Dbm::new();
        assert!(!Dbm::subsumes(&e_sup, &e_sub));
    }
}
