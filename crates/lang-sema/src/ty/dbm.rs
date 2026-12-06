use lang_hir::DefinitionId;

pub(crate) use lang_dbm::{
    FloatConstraint, KeyConst, MAX_DBM_ATOMS, PathStep, ProofAtom, ProofPlace, ProofPred,
    preds_entail,
};

pub(crate) type Place = lang_dbm::Place<DefinitionId>;
pub(crate) type Atom = lang_dbm::Atom<DefinitionId>;
pub(crate) type Dbm = lang_dbm::Dbm<DefinitionId>;
