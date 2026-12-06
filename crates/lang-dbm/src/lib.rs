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
}
