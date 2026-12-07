#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

//! Standalone layered proof solver for Ril:
//! - Layer 0: EUF pure function congruence & equality closure
//! - Layer 1: Sparse potential-maintained Difference-Bound Matrix (DBM) + disequalities
//! - Layer 2: Lazy Dual Simplex for general Linear Integer Arithmetic (LIA)
//! - Layer 3: Targeted 2D stride / rectangle product bounds & isolated IEEE-754 `f64` domain

pub mod float_domain;
pub mod graph;
pub mod linexpr;
pub mod model;
pub mod path;
pub mod pred;
pub mod simplex;
pub mod theories;

pub const MAX_DBM_ATOMS: usize = 2048;
pub(crate) const MAX_FM_PAIRS: usize = 256;
pub(crate) const MAX_CLAUSES: usize = 24;
pub(crate) const MAX_CLAUSE_WIDTH: usize = 4;
pub(crate) const MAX_FLOAT_RELS: usize = 128;

/// Identifier type for root variables tracked inside [`Place`] and [`Dbm`].
pub trait RootId: Copy + Eq + std::hash::Hash + Ord + std::fmt::Debug {}
impl<T: Copy + Eq + std::hash::Hash + Ord + std::fmt::Debug> RootId for T {}

pub use float_domain::FloatFacts;
pub use graph::{Dbm, preds_entail};
pub use linexpr::LinExpr;
pub use path::{PathStep, Place, ProofPlace};
pub use pred::{Atom, FloatConstraint, KeyConst, ProofAtom, ProofPred};
pub use simplex::{DualSimplex, SatResult, canonicalize_lin_le};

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
}
