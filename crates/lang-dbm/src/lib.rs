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
pub use float_domain::FloatFacts;
pub use graph::{Dbm, ForallFact, preds_entail};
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
            path: vec![PathStep::Key("#inner".to_owned())],
        };
        let m_wrapper_inner = Place {
            root: m_root,
            path: vec![PathStep::Inner],
        };

        let mut dbm: Dbm<u32> = Dbm::new();
        dbm.add_eq(Atom::Len(m_place.clone()), Atom::Zero, 5);
        dbm.ensure_atom(Atom::Len(m_inner_key.clone()));
        dbm.ensure_atom(Atom::Len(m_wrapper_inner.clone()));

        // Real nominal wrapper `m::_` inherits `len(m::_) == len(m)`.
        assert_eq!(dbm.exact(&Atom::Len(m_wrapper_inner)), Some(5));
        // Map entry `m["#inner"]` MUST NOT inherit `len(m)`!
        assert_eq!(dbm.exact(&Atom::Len(m_inner_key.clone())), None);

        // Nor may `k in m["#inner"]` collide with `k not in m`.
        let key = Atom::KeyConst(KeyConst::Str("k".to_owned()));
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
            path: vec![PathStep::Key("0".to_owned())],
        };
        let p_field = Place {
            root: 1u32,
            path: vec![PathStep::Field("0".to_owned())],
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

        // Wrapper `m::_` membership must also be cleared on `forget(&Val(m))`.
        let m = Place::local(3);
        let m_inner = Place {
            root: 3,
            path: vec![PathStep::Inner],
        };
        let k = Atom::KeyConst(KeyConst::Str("a".to_owned()));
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
    }

    #[test]
    fn float_clause_unit_propagates_on_add_float_bound() {
        let mut dbm: Dbm<u32> = Dbm::new();
        let x = Atom::Val(Place::local(1));
        let r = Atom::Val(Place::local(2));
        // Finite(x) => NonNegF(r)  ===  !Finite(x) || r >= 0.0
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
        dbm.add_contains(
            Atom::Val(m.clone()),
            Atom::KeyConst(KeyConst::Str("a".to_owned())),
        );
        dbm.add_contains(
            Atom::Val(m.clone()),
            Atom::KeyConst(KeyConst::Str("b".to_owned())),
        );
        dbm.add_contains(
            Atom::Val(m.clone()),
            Atom::KeyConst(KeyConst::Str("c".to_owned())),
        );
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
}
