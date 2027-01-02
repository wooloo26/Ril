#![forbid(unsafe_code)]

pub mod bit_layout;
mod expansion;
mod library;
pub use expansion::prepare_expansions;
pub use library::{
    lower, lower_for_target, lower_partial, lower_partial_for_target, lower_partial_with_packages,
    lower_with_packages, prepare_full_stdlib, prepare_stdlib_files,
};
mod captures;
mod check;
mod coverage;
mod cow_table;
mod display;
mod domain_plan;
pub mod effects;
mod env;
mod eval;
pub mod execution;
mod expr;
mod forms;
mod hole;
mod inspect;
mod layout;
mod lowering_plan;
mod macro_tokens;
mod model;
mod narrowing;
mod pattern;
mod program;
pub mod proofs;
pub mod reception;
mod sct;
pub mod solver;
mod static_array;
pub use static_array::StaticArray;
mod stack_arrays;
mod staging;
mod subst;
pub mod tir;
mod value;

use lang_hir::Program;
use lang_source::diag::Diagnostic;

pub use check::check_static_dependency;
pub use display::Display;
pub(crate) use display::mode_name;
pub use hole::HoleTypeInfo;
pub use layout::{MAX_FLAT_SRET_BYTES, TypeLayout};
pub use lowering_plan::{LoweringPlan, MemPolicyHint};
pub use model::{
    Adt, AdtKind, BoolSingletonPred, BoundExpr, Callable, CompositeKind, EffectRow, FlatLayoutMeta,
    FloatBound, GenericValue, ImportedTypeMeta, InherentLiveKind, Member, MemberMode, Parameter,
    ProofAstArg, RefinementAtom, StateBinding, StateClause, Ty, TypeRefinement, ValueUnionMember,
    WritableKind, is_active_adt_cycle, nested_type_argument,
};
pub use pattern::text_slice_fragment;
pub use program::{
    AdtTables, EffectTables, ImportedTables, JoinCall, JoinShape, LayoutAttrs, NarrowDrop,
    NarrowDropCause, PortabilityAttrs, ProofTables, SliceViewKind, StagingTables, TypedProgram,
};
pub use stack_arrays::{MAX_STACK_ARRAY_LEN, StackArraySummaryHints, StackArrays};
pub use staging::{MappedIterationOverlay, SpecializedMatchArm};
pub use tir::TirProgram;
pub use value::{LiteralError, Value, arithmetic, literal, render, render_preview, render_shape};

pub fn check(hir: Program, budget: Option<u64>) -> Result<TypedProgram, Vec<Diagnostic>> {
    check::check_with_imports(hir, budget, ImportedTables::default())
}

pub fn check_with_imports(
    hir: Program,
    budget: Option<u64>,
    imported: ImportedTables,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    check::check_with_imports(hir, budget, imported)
}

pub fn check_full_stdlib(
    hir: Program,
    budget: Option<u64>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    check::check_full_stdlib(hir, budget)
}

pub fn check_stdlib_subset(
    hir: Program,
    reachable: std::collections::HashSet<lang_hir::DefinitionId>,
    budget: Option<u64>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    check::check_stdlib_subset(hir, reachable, budget)
}

/// Partial typecheck for IDE/LSP use: returns the best-effort `TypedProgram`
/// alongside any type diagnostics.
pub fn check_partial(hir: Program, budget: Option<u64>) -> (TypedProgram, Vec<Diagnostic>) {
    check::check_partial_with_imports(hir, budget, ImportedTables::default())
}

pub fn check_partial_with_imports(
    hir: Program,
    budget: Option<u64>,
    imported: ImportedTables,
) -> (TypedProgram, Vec<Diagnostic>) {
    check::check_partial_with_imports(hir, budget, imported)
}
