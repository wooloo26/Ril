use lang_hir::DefinitionId;

pub use lang_solver::{
    FloatConstraint, KeyConst, MAX_DBM_ATOMS, PathStep, ProofAtom, ProofPlace, ProofPred,
    preds_entail,
};

pub type Place = lang_solver::Place<DefinitionId>;
pub type Atom = lang_solver::Atom<DefinitionId>;
pub type Dbm = lang_solver::Dbm<DefinitionId>;
