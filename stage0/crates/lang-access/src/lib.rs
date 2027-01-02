#![forbid(unsafe_code)]

pub mod behavior;
mod check;
mod flow;
mod guard;
pub mod horn;
pub mod iface;
mod modes;
pub mod oracle_wire;
mod snapshot_contracts;
mod summary;
pub mod tests;
mod via;

use std::collections::BTreeMap;

use lang_hir::DefinitionId;
use lang_source::diag::Diagnostic;
use lang_syntax::syntax::Mode;
use lang_ty::TypedProgram;

pub use flow::{Access, AllocRegion, Coordinate};
pub use guard::{Condition, EffectCondition, EffectInput, EffectPhase, EffectSubject};
pub use modes::{CallbackModeCall, ModeAxis, ModeExpression, ModeStep};
pub use summary::{
    ArrayExtent, CallbackArgument, CallbackReturn, EffectUse, Input, Instance, Invocation,
    InvocationMode, ReturnAllocation, ReturnSource, SnapshotArgument, SnapshotCall,
    SnapshotFactoryStep, SnapshotGraph, SnapshotInput, SnapshotOrigin, SnapshotProjection,
    SnapshotProvider, StorageObservation, StorageStep, StorageTransfer, StorageUpdate, Summary,
};
pub use via::{ViaDomain, ViaRow, ViaRows};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ViaCallSite {
    pub span: lang_source::span::Span,
    pub callee: DefinitionId,
    pub choices: Vec<(usize, Input)>,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum AnalysisMode {
    #[default]
    Check,
    Fix,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InferredReturnMode {
    New,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InferredUpCapture {
    pub binding_span: lang_source::span::Span,
    pub name: String,
    pub variable: bool,
    pub mode: Mode,
}

#[derive(Clone, Debug)]
pub struct InferredSignature {
    pub def_id: DefinitionId,
    pub owner_span: lang_source::span::Span,
    pub visibility: lang_syntax::syntax::Visibility,
    pub is_local_where: bool,
    pub is_main: bool,
    pub is_meta: bool,
    pub has_holes: bool,
    pub has_pruned_meta: bool,
    pub has_via: bool,
    pub effects: Vec<String>,
    pub effect_causes: BTreeMap<String, Vec<String>>,
    pub needs_mut: bool,
    pub needs_shared_mut: bool,
    pub needs_capture: bool,
    pub required_write_mode: Mode,
    pub up_captures: Vec<InferredUpCapture>,
    pub return_mode: Option<InferredReturnMode>,
    pub return_contained: Vec<(Access, String)>,
}

#[derive(Clone, Debug, Default)]
pub struct FixMetadata {
    pub inferred_sigs: BTreeMap<DefinitionId, InferredSignature>,
}

/// Cross-package `.rili` imported function and behavior summaries consumed by access analysis.
#[derive(Clone, Default)]
pub struct ImportedAccess {
    pub functions: BTreeMap<DefinitionId, crate::iface::Export>,
    pub behaviors: BTreeMap<DefinitionId, crate::behavior::BehaviorSummary>,
}

/// Access, linearity, and effect obligation context captured at an unfinished `...` hole.
#[derive(Clone, Debug, Default)]
pub struct HoleAccessInfo {
    pub return_mode: Option<String>,
    pub pending_linear: Vec<String>,
    pub uninspected_results: Vec<String>,
    pub handled_effects: Vec<String>,
    pub in_defer: bool,
    pub active_region: Option<String>,
    pub no_profile: Vec<&'static str>,
}

impl HoleAccessInfo {
    /// Renders structured access/obligation notes for `E0360` diagnostics.
    pub fn diagnostic_notes(&self) -> Vec<String> {
        let mut notes = Vec::new();
        if let Some(mode) = &self.return_mode {
            notes.push(format!("expected return access: `{mode}`"));
        }
        if !self.pending_linear.is_empty() {
            notes.push(format!(
                "pending linear obligation(s): {}",
                self.pending_linear.join(", ")
            ));
        }
        if !self.uninspected_results.is_empty() {
            notes.push(format!(
                "uninspected fallible result(s): {}",
                self.uninspected_results.join(", ")
            ));
        }
        let mut ctx_parts = Vec::new();
        for eff in &self.handled_effects {
            ctx_parts.push(format!("with {eff}"));
        }
        if self.in_defer {
            ctx_parts.push("in defer (@no(ctl, panic))".to_owned());
        }
        if let Some(region) = &self.active_region {
            ctx_parts.push(region.clone());
        }
        if !self.no_profile.is_empty() {
            ctx_parts.push(format!("package @no({})", self.no_profile.join(", ")));
        }
        if !ctx_parts.is_empty() {
            notes.push(format!("active context: {}", ctx_parts.join("; ")));
        }
        notes
    }
}

#[derive(Default)]
pub struct Analysis {
    pub(crate) returned_effects:
        BTreeMap<(lang_source::span::Span, behavior::Projection), Vec<behavior::ReturnedEffect>>,
    pub(crate) inferred_io: std::collections::BTreeSet<lang_source::span::Span>,
    pub(crate) effect_conditions: BTreeMap<lang_source::span::Span, Vec<EffectCondition>>,
    pub(crate) handled_conditions:
        BTreeMap<lang_source::span::Span, BTreeMap<check::Operation, guard::Guard>>,
    pub(crate) outward_control: BTreeMap<lang_source::span::Span, guard::Guard>,
    pub summaries: BTreeMap<DefinitionId, Summary>,
    pub via: BTreeMap<DefinitionId, ViaDomain>,
    pub horn_rules: Vec<horn::Rule<usize>>,
    pub behavior: crate::behavior::BehaviorAnalysis,
    pub lowering_plan: lang_ty::LoweringPlan,
    pub via_calls: Vec<ViaCallSite>,
    pub closure_captures: BTreeMap<lang_source::span::Span, Vec<(lang_source::span::Span, Mode)>>,
    pub hole_contexts: BTreeMap<lang_source::span::Span, HoleAccessInfo>,
    pub fix_meta: FixMetadata,
    pub imported_functions: std::collections::BTreeSet<DefinitionId>,
    pub tainted_defs: std::collections::BTreeSet<DefinitionId>,
    pub no: lang_source::target::NoProfile,
}

pub fn check(program: &TypedProgram) -> Result<Analysis, Vec<Diagnostic>> {
    check_with_imports(program, &ImportedAccess::default())
}

pub fn check_with_imports(
    program: &TypedProgram,
    imports: &ImportedAccess,
) -> Result<Analysis, Vec<Diagnostic>> {
    check_with_imports_and_no(program, imports, lang_source::target::NoProfile::NONE)
}

pub fn check_with_imports_and_no(
    program: &TypedProgram,
    imports: &ImportedAccess,
    no: lang_source::target::NoProfile,
) -> Result<Analysis, Vec<Diagnostic>> {
    let (mut analysis, mut diagnostics) =
        check::analyze_with_mode_and_no(program, imports, AnalysisMode::Check, no);
    analysis.no = no;
    program.hir.project_diagnostics(&mut diagnostics);
    if diagnostics.is_empty() {
        Ok(analysis)
    } else {
        Err(diagnostics)
    }
}

pub fn check_partial(program: &TypedProgram) -> (Analysis, Vec<Diagnostic>) {
    check_with_mode_and_imports(program, &ImportedAccess::default(), AnalysisMode::Check)
}

pub fn check_with_mode(program: &TypedProgram, mode: AnalysisMode) -> (Analysis, Vec<Diagnostic>) {
    check_with_mode_and_imports(program, &ImportedAccess::default(), mode)
}

pub fn check_with_mode_and_imports(
    program: &TypedProgram,
    imports: &ImportedAccess,
    mode: AnalysisMode,
) -> (Analysis, Vec<Diagnostic>) {
    check_with_mode_and_imports_and_no(program, imports, mode, lang_source::target::NoProfile::NONE)
}

pub fn check_with_mode_and_imports_and_no(
    program: &TypedProgram,
    imports: &ImportedAccess,
    mode: AnalysisMode,
    no: lang_source::target::NoProfile,
) -> (Analysis, Vec<Diagnostic>) {
    let (mut analysis, mut diagnostics) =
        check::analyze_with_mode_and_no(program, imports, mode, no);
    analysis.no = no;
    program.hir.project_diagnostics(&mut diagnostics);
    (analysis, diagnostics)
}

/// Runs access and behavior analysis on healthy functions while skipping definitions tainted by
/// prior HIR or type errors (and their transitive callers/nested items).
pub fn check_partial_isolated(
    program: &TypedProgram,
    imports: &ImportedAccess,
    mode: AnalysisMode,
    no: lang_source::target::NoProfile,
    prior_error_spans: &[lang_source::span::Span],
) -> (Analysis, Vec<Diagnostic>) {
    let (mut analysis, mut diagnostics) =
        check::analyze_partial_isolated(program, imports, mode, no, prior_error_spans);
    analysis.no = no;
    program.hir.project_diagnostics(&mut diagnostics);
    (analysis, diagnostics)
}

pub fn check_stdlib_full(program: &TypedProgram) -> (Analysis, Vec<Diagnostic>) {
    check::analyze_stdlib_full(program, &ImportedAccess::default())
}

pub fn check_stdlib_subset(
    program: &TypedProgram,
    reachable_stdlib: &std::collections::HashSet<lang_hir::DefinitionId>,
) -> (Analysis, Vec<Diagnostic>) {
    check::analyze_stdlib_subset(program, &ImportedAccess::default(), reachable_stdlib)
}

pub fn horn_rules(program: &TypedProgram) -> Vec<horn::Rule<usize>> {
    horn_rules_with_imports(program, &ImportedAccess::default())
}

pub fn horn_rules_with_imports(
    program: &TypedProgram,
    imports: &ImportedAccess,
) -> Vec<horn::Rule<usize>> {
    check::analyze_with_mode(program, imports, AnalysisMode::Check)
        .0
        .horn_rules
}
