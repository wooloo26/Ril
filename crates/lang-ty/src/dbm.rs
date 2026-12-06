use lang_hir::DefinitionId;

pub use lang_dbm::{
    FloatConstraint, KeyConst, MAX_DBM_ATOMS, PathStep, ProofAtom, ProofPlace, ProofPred,
    preds_entail,
};

pub type Place = lang_dbm::Place<DefinitionId>;
pub type Atom = lang_dbm::Atom<DefinitionId>;
pub type Dbm = lang_dbm::Dbm<DefinitionId>;
