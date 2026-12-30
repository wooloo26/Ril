//! Interprocedural failure (`may_panic`, `may_abort`), termination (`may_diverge`),
//! purity/totality (`pure`/`total`), shortest BFS provenance witnesses, and IDE/inspect
//! site facts (closures, `with` handlers, effect call dispatch, `defer` double-panic warnings).

mod calls;
mod propagate;
mod walk;
mod witness;

use std::collections::{BTreeMap, BTreeSet};

use lang_hir::DefinitionId;
use lang_source::{
    span::{FileId, Span},
    target::NoProfile,
};
use lang_syntax::syntax::{ForbiddenBehavior, Handler, Mode};
use lang_ty::{Callable, TypedProgram};
use serde::{Deserialize, Serialize};

use crate::{Analysis, Summary, horn};

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct FieldBehavior {
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_gc: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_alloc: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_ctl: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_block: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_panic: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_abort: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_diverge: bool,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct BehaviorSummary {
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_gc: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_alloc: bool,
    /// Own-body / direct-callee GC allocation, excluding polymorphic indirect callback invocations.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub own_may_gc: bool,
    /// Own-body / direct-callee OS/GC allocation, excluding polymorphic indirect callback invocations.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub own_may_alloc: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_ctl: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_block: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_panic: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_abort: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_diverge: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub defer_invoked: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub defer_effects: Vec<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub returned_fields: BTreeMap<String, FieldBehavior>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub installed_ops: BTreeMap<String, FieldBehavior>,
}

impl BehaviorSummary {
    pub fn is_empty(&self) -> bool {
        !self.may_gc
            && !self.may_alloc
            && !self.may_ctl
            && !self.may_block
            && !self.may_panic
            && !self.may_abort
            && !self.may_diverge
            && self.defer_invoked.is_empty()
            && self.defer_effects.is_empty()
            && self.returned_fields.is_empty()
            && self.installed_ops.is_empty()
    }
}

/// Static cause classification for shortest provenance witness steps.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum WitnessCause {
    GcAlloc,
    OsAlloc,
    BigIntOverflow,
    DynamicClosure,
    CtlStack,
    CtlEffect,
    BlockingCall,
    GcBuiltin,
    StackEscape,
    Panic,
    Assert,
    IndexOob,
    DivZero,
    ShiftBounds,
    IoTrap,
    DeferDoublePanic,
    StackOverflow,
    Loop,
    Recursion,
    IndirectCall,
    Ffi,
    External,
    Truncated,
}

impl WitnessCause {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::GcAlloc => "gc_alloc",
            Self::OsAlloc => "os_alloc",
            Self::BigIntOverflow => "bigint_overflow",
            Self::DynamicClosure => "dynamic_closure",
            Self::CtlStack => "ctl_stack",
            Self::CtlEffect => "ctl_effect",
            Self::BlockingCall => "blocking_call",
            Self::GcBuiltin => "gc_builtin",
            Self::StackEscape => "stack_escape",
            Self::Panic => "panic",
            Self::Assert => "assert",
            Self::IndexOob => "index_oob",
            Self::DivZero => "div_zero",
            Self::ShiftBounds => "shift_bounds",
            Self::IoTrap => "io_trap",
            Self::DeferDoublePanic => "defer_double_panic",
            Self::StackOverflow => "stack_overflow",
            Self::Loop => "loop",
            Self::Recursion => "recursion",
            Self::IndirectCall => "indirect_call",
            Self::Ffi => "ffi",
            Self::External => "external",
            Self::Truncated => "truncated",
        }
    }
}

/// Single step in a shortest BFS provenance witness chain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessStep {
    pub at: Option<Span>,
    pub call: Option<String>,
    pub cause: Option<WitnessCause>,
    pub detail: Option<String>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BehaviorWitnesses {
    pub may_gc: Vec<WitnessStep>,
    pub may_alloc: Vec<WitnessStep>,
    pub may_ctl: Vec<WitnessStep>,
    pub may_block: Vec<WitnessStep>,
    pub may_panic: Vec<WitnessStep>,
    pub may_abort: Vec<WitnessStep>,
    pub may_diverge: Vec<WitnessStep>,
}

/// Violation of an `@no(...)` contract or package `no = [...]` requirement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForbidViolation {
    pub span: Span,
    pub behavior: ForbiddenBehavior,
    pub message: String,
    pub witness: Vec<WitnessStep>,
    /// `true` when passing a callable into a `@no(...)` target (`E0534`); `false` for `E0628`.
    pub is_coercion: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeferPanicSite {
    pub defer_span: Span,
    pub enclosing_fn: Option<DefinitionId>,
    pub witness: Vec<WitnessStep>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeferDoublePanicWarning {
    pub defer_span: Span,
    pub enclosing_fn: Option<DefinitionId>,
    pub defer_panic: Vec<WitnessStep>,
    pub scope_panic_span: Option<Span>,
    pub scope_panic_detail: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClosureSiteFact {
    pub span: Span,
    pub enclosing: Option<DefinitionId>,
    pub captures: Vec<String>,
    pub effect_ops: Vec<String>,
    pub behavior: BehaviorSummary,
    pub witnesses: BehaviorWitnesses,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WithSiteFact {
    pub span: Span,
    pub enclosing: Option<DefinitionId>,
    pub op: String,
    pub scope: Span,
    pub handler_span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EffectCallSiteFact {
    pub span: Span,
    pub enclosing: Option<DefinitionId>,
    pub op: String,
    pub bound_by: Option<Span>,
}

/// Direct source-level origin where a function introduces `@abort` or `@diverge`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DirectBehaviorSite {
    pub span: Span,
    pub enclosing_fn: Option<DefinitionId>,
    pub cause: WitnessCause,
    pub detail: Option<String>,
    pub explicit: bool,
}

#[derive(Clone, Debug, Default)]
pub struct BehaviorAnalysis {
    pub summaries: BTreeMap<DefinitionId, BehaviorSummary>,
    pub witnesses: BTreeMap<DefinitionId, BehaviorWitnesses>,
    pub direct_gcs: Vec<DirectBehaviorSite>,
    pub direct_aborts: Vec<DirectBehaviorSite>,
    pub direct_diverges: Vec<DirectBehaviorSite>,
    pub defer_panics: Vec<DeferPanicSite>,
    pub defer_warnings: Vec<DeferDoublePanicWarning>,
    pub forbid_violations: Vec<ForbidViolation>,
    pub closures: Vec<ClosureSiteFact>,
    pub with_sites: Vec<WithSiteFact>,
    pub effect_calls: Vec<EffectCallSiteFact>,
}

/// Observational purity predicate matching `doc/SPEC.md#failure-model-and-purity`.
pub fn is_pure(callable: &Callable, summary: &Summary) -> bool {
    let has_writable_param = callable.parameters.iter().any(|p| {
        matches!(p.mode, Mode::Mut | Mode::Shared) || p.ty.contains_writable_member_schema()
    });
    let has_live_up = callable.has_live_up();
    !has_writable_param
        && !callable.open_effects
        && !callable.has_open_effect_or_state_param()
        && callable.effect_vars.is_empty()
        && !callable.open_state
        && callable.effects.is_empty()
        && summary.effects.is_empty()
        && summary.writes.is_empty()
        && summary.retained.is_empty()
        && !summary.captures
        && !callable.has_env()
        && !has_live_up
}

/// Totality predicate: observationally pure + no panic + no process abort + terminating.
pub fn is_total(callable: &Callable, summary: &Summary, behavior: &BehaviorSummary) -> bool {
    is_pure(callable, summary)
        && !behavior.may_panic
        && !behavior.may_abort
        && !behavior.may_diverge
        && !summary.nonreturning
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Owner {
    Fn(DefinitionId),
    WithOp(DefinitionId, DefinitionId),
    Closure(Span),
    Defer(Span),
    PostDefer(Span),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum BKind {
    Gc,
    GcAlloc,
    Alloc,
    Ctl,
    Block,
    Panic,
    Abort,
    Diverge,
}

impl BKind {
    fn from_forbidden(b: ForbiddenBehavior) -> Self {
        match b {
            ForbiddenBehavior::Gc => Self::Gc,
            ForbiddenBehavior::Alloc => Self::Alloc,
            ForbiddenBehavior::Ctl => Self::Ctl,
            ForbiddenBehavior::Block => Self::Block,
            ForbiddenBehavior::Panic => Self::Panic,
            ForbiddenBehavior::Abort => Self::Abort,
            ForbiddenBehavior::Diverge => Self::Diverge,
        }
    }
}

#[derive(Clone, Debug)]
enum ForbidTarget {
    Owner(Owner),
    OpaqueMissing,
}

#[derive(Clone, Debug)]
struct ForbidCheck {
    span: Span,
    behavior: ForbiddenBehavior,
    target: ForbidTarget,
    message: String,
    is_coercion: bool,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct BFact {
    owner: Owner,
    kind: BKind,
}

#[derive(Clone, Debug)]
struct RuleOrigin {
    at: Option<Span>,
    call: Option<String>,
    cause: Option<WitnessCause>,
    detail: Option<String>,
    /// For binary premises (`[defer_panic, post_defer_panic] -> abort`), follow premise 0.
    follow_premise: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct HandlerKey {
    is_ctl: bool,
    op: String,
}

impl HandlerKey {
    fn from_handler(handler: &Handler) -> Self {
        let op = handler
            .operation
            .segments
            .iter()
            .map(|s| s.name.value.as_str())
            .collect::<Vec<_>>()
            .join("::");
        Self {
            is_ctl: handler.is_ctl,
            op,
        }
    }

    fn matches_op(&self, op: &str) -> bool {
        self.op == op || self.op.split("::").next() == Some(op)
    }

    fn effect_head(&self) -> &str {
        let eff = self
            .op
            .rsplit_once("::")
            .map_or(self.op.as_str(), |(prefix, _)| {
                prefix.rsplit("::").next().unwrap_or(prefix)
            });
        eff.split('<').next().unwrap_or(eff)
    }

    fn label(&self) -> String {
        if self.is_ctl {
            format!("@ctl {}", self.op)
        } else {
            self.op.clone()
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum FactoryFieldTarget {
    Fn(DefinitionId),
    Closure(Span),
}

#[derive(Clone, Debug)]
enum KnownFieldTarget {
    Fn(DefinitionId),
    Closure(Span),
    Imported(FieldBehavior),
}

struct WalkCtx {
    owner: Owner,
    enclosing_fn: Option<DefinitionId>,
    file: FileId,
    in_defer: bool,
    arena_depth: usize,
    region_tokens: BTreeMap<DefinitionId, usize>,
    formal_indices: BTreeMap<DefinitionId, usize>,
    /// Formal callback parameters of this callable or any enclosing callable (parametric).
    parametric_formals: BTreeSet<DefinitionId>,
    local_closures: BTreeMap<DefinitionId, Span>,
    local_record_fields: BTreeMap<DefinitionId, BTreeMap<String, KnownFieldTarget>>,
    non_zero_locals: BTreeSet<DefinitionId>,
    active_post_defers: Vec<Owner>,
    handlers: Vec<HandlerBinding>,
    /// True if walking this body encountered any composite construction or sret-returning call
    /// that could materialize a stack-backed composite in `@no(gc)` (`StrictFlat`) mode.
    may_produce_stack_composite: bool,
    /// Closures found in user files for site reporting.
    user_file: bool,
}

struct ClosureMeta {
    span: Span,
    enclosing: Option<DefinitionId>,
    captures: Vec<String>,
    effect_ops: Vec<String>,
}

type HandlerBinding = (HandlerKey, Span, Option<Owner>);
type CallSiteHandlers = (
    Option<DefinitionId>,
    DefinitionId,
    Span,
    Vec<HandlerBinding>,
);

type WrapperCbSite = (
    Owner,
    Vec<Owner>,
    DefinitionId,
    usize,
    Span,
    Option<Vec<String>>,
);

struct Collector<'a> {
    program: &'a TypedProgram,
    stack_arrays: lang_ty::StackArrays,
    analysis: &'a Analysis,
    imports: &'a crate::ImportedAccess,
    rules: Vec<horn::Rule<BFact>>,
    origins: Vec<RuleOrigin>,
    call_edges: BTreeMap<DefinitionId, BTreeSet<(DefinitionId, Span, bool)>>,
    defer_invoked: BTreeMap<DefinitionId, BTreeSet<usize>>,
    defer_effects: BTreeMap<DefinitionId, BTreeSet<String>>,
    call_site_handlers: Vec<CallSiteHandlers>,
    param_installed_handlers: BTreeMap<(DefinitionId, usize), Vec<(HandlerKey, Owner)>>,
    wrapper_cb_sites: Vec<WrapperCbSite>,
    defer_records: Vec<(Span, Option<DefinitionId>, Owner, Owner, bool)>,
    defer_callback_records: Vec<(Span, Option<DefinitionId>, Owner)>,
    direct_gcs: Vec<DirectBehaviorSite>,
    direct_aborts: Vec<DirectBehaviorSite>,
    direct_diverges: Vec<DirectBehaviorSite>,
    forbid_checks: Vec<ForbidCheck>,
    closures_meta: Vec<ClosureMeta>,
    with_sites: Vec<WithSiteFact>,
    effect_calls: Vec<EffectCallSiteFact>,
    factory_record_fields: BTreeMap<DefinitionId, BTreeMap<String, FactoryFieldTarget>>,
    with_fn_ops: BTreeMap<DefinitionId, Vec<(String, DefinitionId)>>,
    ctl_handler_k_params: BTreeSet<DefinitionId>,
}

pub fn analyze(
    program: &TypedProgram,
    analysis: &Analysis,
    imports: &crate::ImportedAccess,
) -> BehaviorAnalysis {
    analyze_with_no(program, analysis, imports, NoProfile::NONE)
}

pub fn analyze_with_no(
    program: &TypedProgram,
    analysis: &Analysis,
    imports: &crate::ImportedAccess,
    no: NoProfile,
) -> BehaviorAnalysis {
    analyze_with_no_and_pruning(program, analysis, imports, no, true)
}

pub fn analyze_with_no_and_pruning(
    program: &TypedProgram,
    analysis: &Analysis,
    imports: &crate::ImportedAccess,
    no: NoProfile,
    prune_unreachable_stdlib: bool,
) -> BehaviorAnalysis {
    analyze_with_plan(program, analysis, imports, no, prune_unreachable_stdlib).0
}

pub(crate) fn analyze_with_plan(
    program: &TypedProgram,
    analysis: &Analysis,
    imports: &crate::ImportedAccess,
    no: NoProfile,
    prune_unreachable_stdlib: bool,
) -> (BehaviorAnalysis, lang_ty::LoweringPlan) {
    let mut collector = Collector {
        program,
        stack_arrays: program.compute_stack_arrays(),
        analysis,
        imports,
        rules: Vec::new(),
        origins: Vec::new(),
        call_edges: BTreeMap::new(),
        defer_invoked: BTreeMap::new(),
        defer_effects: BTreeMap::new(),
        call_site_handlers: Vec::new(),
        param_installed_handlers: BTreeMap::new(),
        wrapper_cb_sites: Vec::new(),
        defer_records: Vec::new(),
        defer_callback_records: Vec::new(),
        direct_gcs: Vec::new(),
        direct_aborts: Vec::new(),
        direct_diverges: Vec::new(),
        forbid_checks: Vec::new(),
        closures_meta: Vec::new(),
        with_sites: Vec::new(),
        effect_calls: Vec::new(),
        factory_record_fields: BTreeMap::new(),
        with_fn_ops: BTreeMap::new(),
        ctl_handler_k_params: BTreeSet::new(),
    };

    // 1. Seed imported functions from `.rili` `Interface.behavior`.
    collector.seed_imported_behaviors();

    // 2. Walk every non-embedded file & reachable embedded stdlib body so stdlib combinators have exact facts.
    let reachable_stdlib = prune_unreachable_stdlib.then(|| program.hir.reachable_stdlib_defs());
    let mut all_fns = Vec::new();
    for file in program.hir.files() {
        let user_file = !program.hir.is_embedded_stdlib_file(file.id);
        let filter = if user_file {
            None
        } else {
            reachable_stdlib.as_ref()
        };
        collector.walk_items(file.id, &file.ast.items, user_file, filter, &mut all_fns);
    }

    // 2b. Package-level `no = [...]` enforcement on entrypoints (Bin) or public exports (Lib).
    if no.gc || no.alloc || no.ctl || no.block || no.panic || no.abort || no.diverge {
        collector.record_package_no_checks(no);
    }
    // 2c. Interrupt handlers (`meta[Sys::Interrupt::("SYM")]`) must satisfy `@no(Effect::Unbounded)`.
    if !program.interrupt_fns.is_empty() {
        collector.record_interrupt_no_checks();
    }

    // 3. Tarjan SCC recursion + `defer_effects` & cross-function `with` handler fixpoint.
    collector.seed_recursion();
    collector.propagate_defer_effects();

    // 4. Solve Horn system via BFS and assemble shortest witness trees.
    let stack_arrays = std::mem::take(&mut collector.stack_arrays);
    let behavior = collector.solve_and_extract(all_fns);
    let plan = build_lowering_plan(program, &behavior, stack_arrays, no);
    (behavior, plan)
}

fn is_arena_region_param(program: &TypedProgram, ty: &lang_ty::Ty) -> bool {
    match ty.base_ty() {
        lang_ty::Ty::Adt(adt) => {
            program.hir.is_sys_region_token(adt.definition)
                || (program
                    .hir
                    .is_stdlib_file(program.hir.definition(adt.definition).name.span.file)
                    && program.hir.definition(adt.definition).name.value == "Region")
        }
        _ => false,
    }
}

fn build_lowering_plan(
    program: &TypedProgram,
    behavior: &BehaviorAnalysis,
    stack_arrays: lang_ty::StackArrays,
    no: NoProfile,
) -> lang_ty::LoweringPlan {
    let mut fn_policies = BTreeMap::new();
    let mut inferred_unmanaged_fns = BTreeSet::new();
    let global_strict_flat = no.is_nogc() || program.hir.target.is_c();
    for (&def_id, callable) in &program.callables {
        let is_strict = global_strict_flat
            || callable.forbids_behavior(ForbiddenBehavior::Gc)
            || program.interrupt_fns.contains_key(&def_id);
        let policy = if is_strict {
            if callable
                .parameters
                .iter()
                .any(|p| is_arena_region_param(program, &p.ty))
            {
                lang_ty::MemPolicyHint::StrictArena
            } else {
                lang_ty::MemPolicyHint::StrictFlat
            }
        } else if behavior
            .summaries
            .get(&def_id)
            .is_some_and(|summary| !summary.may_gc)
        {
            inferred_unmanaged_fns.insert(def_id);
            lang_ty::MemPolicyHint::InferredUnmanaged
        } else {
            lang_ty::MemPolicyHint::Managed
        };
        fn_policies.insert(def_id, policy);
    }
    lang_ty::LoweringPlan {
        stack_arrays,
        fn_policies,
        inferred_unmanaged_fns,
    }
}
