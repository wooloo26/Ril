mod check;
mod flow;
pub mod horn;
mod modes;
mod snapshot_contracts;
mod via;

pub use flow::{Access, Coordinate};
pub use modes::{CallbackModeCall, ModeAxis, ModeExpression, ModeStep};
pub use via::{ViaDomain, ViaRow, ViaRows};

use std::collections::BTreeMap;

use lang_hir::DefinitionId;
use lang_source::diag::Diagnostic;
use lang_syntax::syntax::Mode;
use serde::{Deserialize, Serialize};

use lang_ty::TypedProgram;

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Summary {
    pub writes: Vec<usize>,
    pub retained: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub snapshot_inputs: Vec<SnapshotInput>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub snapshot_calls: Vec<SnapshotCall>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub snapshot_providers: Vec<SnapshotProvider>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub snapshot_returns: Vec<SnapshotProjection>,
    pub independent_retention: Vec<usize>,
    pub return_sources: Vec<ReturnSource>,
    pub return_allocations: Vec<ReturnAllocation>,
    pub effects: Vec<String>,
    pub effect_uses: Vec<EffectUse>,
    pub invocations: Vec<Invocation>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mode_calls: Vec<CallbackModeCall>,
    pub invoked: Vec<usize>,
    pub callback_returns: Vec<CallbackReturn>,
    pub storage_updates: Vec<StorageUpdate>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage_flow: Option<StorageTransfer>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub forbids_linear_drop: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub forbids_linear_dup: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub forbids_linear_suspend: Vec<usize>,
    pub captures: bool,
    pub constructs: bool,
    pub nonreturning: bool,
}

impl Summary {
    pub fn offered_mode_calls(&self) -> &[CallbackModeCall] {
        &self.mode_calls
    }

    fn normalize_invocations(&mut self) {
        let mut inputs = BTreeMap::new();
        for invocation in &self.invocations {
            let key = (invocation.receiver, invocation.parameter, invocation.mode);
            *inputs.entry(key).or_insert(false) |= invocation.preserves_input
                && !matches!(invocation.mode, InvocationMode::Input(input) if input != Input::New);
        }
        self.invocations = inputs
            .into_iter()
            .map(
                |((receiver, parameter, mode), preserves_input)| Invocation {
                    receiver,
                    parameter,
                    mode,
                    preserves_input,
                },
            )
            .collect();
    }

    pub fn subsumes(&self, revised: &Self) -> bool {
        revised
            .writes
            .iter()
            .all(|formal| self.writes.contains(formal) || self.retained.contains(formal))
            && revised
                .retained
                .iter()
                .all(|formal| self.retained.contains(formal))
            && revised
                .independent_retention
                .iter()
                .all(|formal| self.independent_retention.contains(formal))
            && snapshot_contracts::subsumes(self, revised)
            && revised
                .effects
                .iter()
                .all(|effect| self.effects.contains(effect))
            && revised.effect_uses.iter().all(|effect| {
                self.effect_uses.iter().any(|old| {
                    old.effect == effect.effect
                        && (old.operation.is_none() || old.operation == effect.operation)
                })
            })
            && (!revised.captures || self.captures)
            && (!self.constructs || revised.constructs)
            && (!self.nonreturning || revised.nonreturning)
            && revised
                .invocations
                .iter()
                .all(|invoke| self.invocations.iter().any(|old| old.permits(invoke)))
            && {
                let baseline = self.offered_mode_calls();
                revised
                    .offered_mode_calls()
                    .iter()
                    .all(|call| baseline.iter().any(|old| old.permits(call)))
            }
            && revised
                .invoked
                .iter()
                .all(|position| self.invoked.contains(position))
            && revised
                .forbids_linear_drop
                .iter()
                .all(|param| self.forbids_linear_drop.contains(param))
            && revised
                .forbids_linear_dup
                .iter()
                .all(|param| self.forbids_linear_dup.contains(param))
            && revised
                .forbids_linear_suspend
                .iter()
                .all(|param| self.forbids_linear_suspend.contains(param))
            && revised
                .return_sources
                .iter()
                .all(|source| self.return_sources.contains(source))
            && self.return_allocations == revised.return_allocations
    }
}

/// Entry graph region that must be freezable, excluding edges that the
/// callee definitely replaces before freezing.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotInput {
    pub formal: usize,
    pub path: Vec<Coordinate>,
    pub replaced: Vec<Vec<Coordinate>>,
}

/// Invocation of a callable obtained through a formal's call-entry graph.
/// Its argument graphs are needed to discharge the chosen callback's
/// snapshot input requirements even if its return value is discarded.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotCall {
    pub receiver: ModeAxis,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub factory_steps: Vec<SnapshotFactoryStep>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recursive_path: Option<Vec<Coordinate>>,
    pub arguments: Vec<SnapshotArgument>,
}

/// A call and projection that produce the receiver for the next step.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotFactoryStep {
    pub path: Vec<Coordinate>,
    pub cap: Option<Access>,
    pub arguments: Vec<SnapshotArgument>,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotArgument {
    pub position: usize,
    /// A forwarded `via` argument has no fixed input mode.
    pub mode: Option<Input>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub whole_graph: bool,
    pub graph: SnapshotGraph,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotGraph {
    pub new_root: bool,
    pub environment: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub replaced: Vec<Vec<Coordinate>>,
    pub roots: Vec<SnapshotOrigin>,
    pub members: Vec<(Coordinate, SnapshotGraph)>,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotOrigin {
    pub source: Option<ModeAxis>,
    pub access: Access,
    pub new: bool,
    pub call_scoped: bool,
    pub forwarded: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub detached: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provider: Option<usize>,
}

/// The snapshot contract of a callable supplied by this export. Provider
/// indices refer to the enclosing summary, independently of name visibility.
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct SnapshotProvider {
    pub via_parameters: Vec<bool>,
    pub inputs: Vec<SnapshotInput>,
    pub calls: Vec<SnapshotCall>,
    /// Environment positions follow the declared parameters in storage
    /// updates. A true entry denotes a replaceable captured slot.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub captured_slots: Vec<bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub storage_updates: Vec<StorageUpdate>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage_flow: Option<StorageTransfer>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub returns: Vec<SnapshotProjection>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_returns: Vec<CallbackReturn>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub returns_new: bool,
}

/// Transfers on normal paths through a callable, including calls whose
/// storage effects depend on the actual receiver supplied by the caller.
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum StorageTransfer {
    Paths(Vec<Vec<StorageStep>>),
    Interleaved(Vec<StorageStep>),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum StorageStep {
    Write(StorageUpdate),
    WriteObserved {
        parent: StorageObservation,
        member: Coordinate,
        value: CallbackArgument,
        definite: bool,
    },
    Invoke {
        receiver: CallbackArgument,
        arguments: Vec<CallbackArgument>,
    },
    Read {
        index: usize,
        base: CallbackArgument,
        coordinate: Coordinate,
        mode: Option<Input>,
    },
    Derive {
        index: usize,
        base: CallbackArgument,
        updater: CallbackArgument,
    },
    Clone {
        index: usize,
        base: CallbackArgument,
    },
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct StorageObservation {
    pub index: usize,
    pub path: Vec<Coordinate>,
}

/// A source of callable provenance carried by a result or a stored value.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotProjection {
    pub path: Vec<Coordinate>,
    pub origin: SnapshotOrigin,
    pub qualified: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub live_callable_state: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allocation: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub observation: Option<StorageObservation>,
}

impl SnapshotInput {
    fn permits(&self, required: &Self) -> bool {
        if self.formal != required.formal {
            return false;
        }
        let Some(tail) = required.path.strip_prefix(&self.path[..]) else {
            return false;
        };
        self.replaced.iter().all(|old| {
            !tail.starts_with(old)
                && old.strip_prefix(tail).is_none_or(|relative| {
                    required
                        .replaced
                        .iter()
                        .any(|replacement| relative.starts_with(replacement))
                })
        })
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct EffectUse {
    pub declaration: usize,
    pub effect: String,
    pub operation: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum InvocationMode {
    Input(Input),
    Formal(usize),
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Invocation {
    pub receiver: usize,
    pub parameter: usize,
    pub mode: InvocationMode,
    pub preserves_input: bool,
}

impl Invocation {
    fn permits(&self, revised: &Self) -> bool {
        self.receiver == revised.receiver
            && self.parameter == revised.parameter
            && self.mode == revised.mode
            && (!revised.preserves_input || self.preserves_input)
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct CallbackReturn {
    pub invocation: usize,
    pub receiver: usize,
    pub receiver_path: Vec<Coordinate>,
    pub source_path: Vec<Coordinate>,
    pub result_path: Vec<Coordinate>,
    pub cap: Option<Access>,
    pub arguments: Vec<CallbackArgument>,
}

impl CallbackReturn {
    fn specialize(&mut self, input: &impl Fn(usize) -> Option<Input>) {
        for argument in &mut self.arguments {
            for mode in &mut argument.modes {
                if let InvocationMode::Formal(formal) = *mode
                    && let Some(input) = input(formal)
                {
                    for source in &mut argument.sources {
                        if source.formal == formal
                            && source.source_path.is_empty()
                            && source.result_path.is_empty()
                        {
                            source.access = input.access();
                        }
                    }
                    *mode = InvocationMode::Input(input);
                }
            }
            argument.modes.sort_unstable();
            argument.modes.dedup();
            argument.sources.sort_unstable();
            argument.sources.dedup();
            argument.constructs |= argument.modes == [InvocationMode::Input(Input::New)];
            for result in &mut argument.callback_returns {
                result.specialize(input);
            }
            argument.callback_returns.sort_unstable();
            argument.callback_returns.dedup();
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct CallbackArgument {
    pub position: usize,
    pub modes: Vec<InvocationMode>,
    pub sources: Vec<ReturnSource>,
    pub callback_returns: Vec<CallbackReturn>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub snapshot_projections: Vec<SnapshotProjection>,
    pub allocations: Vec<ReturnAllocation>,
    pub constructs: bool,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct ReturnSource {
    pub formal: usize,
    pub source_path: Vec<Coordinate>,
    pub result_path: Vec<Coordinate>,
    pub access: Access,
}

/// An occurrence of an allocation in a returned object graph. Occurrences
/// with the same index denote the same abstract object, even at different paths.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct ReturnAllocation {
    pub path: Vec<Coordinate>,
    pub index: usize,
    pub access: Access,
    pub new: bool,
    pub qualified: bool,
    pub summarized: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub clone_member: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub array_len: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub array_extent: Option<ArrayExtent>,
}

/// Length evidence for a newly constructed array object.
#[derive(
    Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize,
)]
pub struct ArrayExtent {
    pub minimum: usize,
    pub exact: bool,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct StorageUpdate {
    pub formal: usize,
    pub path: Vec<Coordinate>,
    pub sources: Vec<ReturnSource>,
    pub callback_returns: Vec<CallbackReturn>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub snapshot_projections: Vec<SnapshotProjection>,
    pub allocations: Vec<ReturnAllocation>,
    pub definite: bool,
    pub constructs: bool,
}

impl StorageUpdate {
    fn same_target(&self, revised: &Self) -> bool {
        self.formal == revised.formal && self.path == revised.path
    }

    fn permits(&self, revised: &Self) -> bool {
        self.same_target(revised)
            && (!self.constructs || revised.constructs)
            && revised
                .sources
                .iter()
                .all(|source| self.sources.contains(source))
            && self.allocations == revised.allocations
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum Input {
    Plain,
    Ref,
    Mut,
    Shared,
    New,
}

impl Input {
    const ALL: [Self; 5] = [Self::Plain, Self::Ref, Self::Mut, Self::Shared, Self::New];

    const fn from_mode(mode: Mode) -> Option<Self> {
        Some(match mode {
            Mode::Plain => Self::Plain,
            Mode::Ref => Self::Ref,
            Mode::Mut => Self::Mut,
            Mode::Shared => Self::Shared,
            Mode::New => Self::New,
            Mode::Via | Mode::Infer => return None,
        })
    }

    const fn access(self) -> Access {
        match self {
            Self::Plain => Access::Immutable,
            Self::Ref => Access::Ref,
            Self::Mut | Self::New => Access::Mut,
            Self::Shared => Access::Shared,
        }
    }

    const fn mode(self) -> Mode {
        match self {
            Self::Plain => Mode::Plain,
            Self::Ref => Mode::Ref,
            Self::Mut => Mode::Mut,
            Self::Shared => Mode::Shared,
            Self::New => Mode::New,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Instance {
    pub modes: Vec<Input>,
    pub summary: Summary,
}

impl Instance {
    pub fn domain_subsumes(baseline: &[Self], revision: &[Self]) -> bool {
        baseline.iter().all(|old| {
            revision
                .iter()
                .find(|new| old.modes == new.modes)
                .is_some_and(|new| old.summary.subsumes(&new.summary))
        })
    }
}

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

#[derive(Default)]
pub struct Analysis {
    pub summaries: BTreeMap<DefinitionId, Summary>,
    pub via: BTreeMap<DefinitionId, ViaDomain>,
    pub horn_rules: Vec<horn::Rule<usize>>,
    pub behavior: crate::behavior::BehaviorAnalysis,
    pub via_calls: Vec<ViaCallSite>,
    pub closure_captures: BTreeMap<lang_source::span::Span, Vec<(lang_source::span::Span, Mode)>>,
    pub fix_meta: FixMetadata,
    pub imported_functions: std::collections::BTreeSet<DefinitionId>,
}

pub fn check(program: &TypedProgram) -> Result<Analysis, Vec<Diagnostic>> {
    check_with_imports(program, &ImportedAccess::default())
}

pub fn check_with_imports(
    program: &TypedProgram,
    imports: &ImportedAccess,
) -> Result<Analysis, Vec<Diagnostic>> {
    let (analysis, diagnostics) = check::analyze_with_mode(program, imports, AnalysisMode::Check);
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
    check::analyze_with_mode(program, imports, mode)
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
