//! POD lowering plan computed once by `lang-access` and consumed by `lang-mir`
//! (keeping `lang-mir` strictly decoupled from `lang-access` in the crate DAG).

use std::collections::{BTreeMap, BTreeSet};

use lang_hir::DefinitionId;

use crate::StackArrays;

/// Memory-policy hint computed per function during access/behavior analysis.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MemPolicyHint {
    /// Explicitly constrained by `@no(gc)` (or package/target `no = ["gc"]`).
    StrictFlat,
    /// Explicitly constrained by `@no(gc)` with an active `Sys::RegionToken` / arena parameter.
    StrictArena,
    /// Not annotated `@no(gc)`, but proven zero-GC by interprocedural behavior analysis.
    InferredUnmanaged,
    /// May allocate on the GC heap or invoke GC-allocating effects/callbacks.
    Managed,
}

/// Single-pass lowering metadata built once during `lang-access` and forwarded by `lang-driver`.
#[derive(Clone, Debug, Default)]
pub struct LoweringPlan {
    /// Non-escaping compile-time fixed-size scalar arrays eligible for `Instruction::StackArrayInit`.
    pub stack_arrays: StackArrays,
    /// Per-function memory policy hints derived from `@no(gc)` annotations and `BehaviorAnalysis`.
    pub fn_policies: BTreeMap<DefinitionId, MemPolicyHint>,
    /// Functions proven to perform zero GC allocations across their own body and callees.
    pub inferred_unmanaged_fns: BTreeSet<DefinitionId>,
}
