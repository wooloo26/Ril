use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Resolution};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Function, LiteralKind, MatchArm, Member, Mode, Path, Pattern,
    PatternId, Signature, StateKind, StmtId, StmtKind, Storage, Transfer,
};

use super::{
    Access, Analysis, CallbackModeCall, EffectUse, Input, Invocation, InvocationMode, ReturnSource,
    StorageUpdate, Summary, ViaDomain,
    flow::{
        AccessConflict, AllocRegion, ConflictKind, Coordinate, Datum, HoldKind, Ledger,
        LinearOccurrence, Origin, Reception, Region, Replacement, ResultOccurrence, Slot,
        StorageFlow, conflicts,
    },
    horn::{self, Rule},
};
use lang_ty::{self as ty, AdtKind, Callable, Ty, TypedProgram, Value};

mod calls;
mod domains;
mod higher_order;
pub(crate) use higher_order::carries_callable;
mod results;
mod snapshots;
mod storage;

mod conditional;
mod control;
mod effects;
mod expr;
mod functions;
mod patterns;
mod places;
mod reception;
mod recur;
mod via_summary;
use via_summary::{collect_axes, member_axes};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Obligation {
    Write(Span),
    WriteExisting(Span),
    AllocIntoMut(Span),
    Schema(Region, SchemaRequirement),
    Replace(Span),
    SharedReception(Span),
    Retain(Span),
    Share(Span),
    StoreShare(Span),
    NeedsSharing(Span),
    ReadUp(Span),
    Invoke(Span),
    Capture,
    StatefulHandler,
    CtlHandler,
    Effect(String),
    DirectEffect(String),
    EffectVar(DefinitionId),
    DirectEffectVar(DefinitionId),
    OpenEffect,
    DirectOpenEffect,
    Operation(Operation),
    Handled(Span, Operation),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum SchemaRequirement {
    Writable,
    Exclusive,
    Shared,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum BindingSite {
    Declaration,
    ScopedPattern,
}

impl SchemaRequirement {
    fn accepts(self, access: Access) -> bool {
        match self {
            Self::Writable => access.writes(),
            Self::Exclusive => access == Access::Mut,
            Self::Shared => access == Access::Shared,
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Operation {
    pub(crate) id: DefinitionId,
    pub(crate) effect: String,
}

impl Operation {
    pub(crate) fn at(program: &TypedProgram, id: DefinitionId, occurrence: Span) -> Option<Self> {
        let parent = program.hir.operation_effect(id)?;
        let effect = program
            .effects
            .operation_effects
            .get(&occurrence)
            .cloned()
            .unwrap_or_else(|| program.hir.effect_label(parent));
        Some(Self { id, effect })
    }

    pub(crate) fn label(&self, program: &TypedProgram) -> String {
        let prefix = if program.hir.is_ctl_operation(self.id) {
            "@ctl "
        } else {
            ""
        };
        let name = program.display_effect(&self.effect);
        format!(
            "{prefix}{name}::{}",
            program.hir.definition(self.id).name.value
        )
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Fact {
    owner: Span,
    obligation: Obligation,
}

#[derive(Clone)]
struct DeferredAction {
    expr: ExprId,
    span: Span,
    file: FileId,
    handlers: BTreeMap<Operation, Datum>,
    handled_effects: BTreeSet<String>,
    holds_len: usize,
    ctl_boundary: Option<Span>,
    guard_decl: Option<Span>,
    auto_disarm: Vec<LinearOccurrence>,
    arm_ledger: Option<Ledger>,
}

#[derive(Clone)]
struct RecurCollectionTraversal {
    slot_index: usize,
    single_cursor: bool,
    coll_decl: Span,
    lo_decl: Span,
    hi_decl: Option<Span>,
    lo_name: String,
    guard_if_span: Option<Span>,
    covered: Vec<ResultOccurrence>,
    collections: BTreeSet<ResultOccurrence>,
}

#[derive(Clone)]
struct RecurSlotAccess {
    is_range: bool,
    mode: Mode,
    name: Option<String>,
    lo_name: Option<String>,
    hi_name: Option<String>,
    decl: Option<Span>,
    is_must_consume: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ArenaFrame {
    scope: Span,
    depth: u32,
    is_fixed: bool,
}

#[derive(Clone)]
struct ContextInner {
    owner: Span,
    /// The invocation has its own argument facts. A specialized function
    /// value supplies the generic substitution at its creation site.
    alias_instance: Option<AliasInstance>,
    file: FileId,
    scope: Span,
    hir_scope: Option<lang_hir::ScopeId>,
    formals: Vec<Option<Span>>,
    caller_slots: BTreeSet<Span>,
    caller_sources: BTreeSet<Span>,
    capture_modes: Option<BTreeMap<Span, Mode>>,
    new_formals: BTreeSet<Span>,
    via: BTreeSet<Span>,
    via_callback_formals: BTreeSet<Span>,
    member_via: bool,
    handlers: BTreeMap<Operation, Datum>,
    handled_effects: BTreeSet<String>,
    handled_effect_vars: BTreeSet<DefinitionId>,
    outer_ctl_handlers: BTreeSet<Operation>,
    local_effects: BTreeSet<String>,
    defers: Vec<DeferredAction>,
    // A by-value input is reserved during evaluation of later arguments.
    // It is still owned by the caller until the handoff succeeds.
    reserved_inputs: Vec<LinearOccurrence>,
    strict_bindings: BTreeMap<Span, (PatternId, Datum, usize)>,
    no_ctl: Option<Span>,
    ctl_boundary: Option<Span>,
    recur_defer_depth: Option<usize>,
    expected: Mode,
    returns: Vec<Span>,
    declared_contained: Vec<(Access, Span)>,
    return_values: Vec<Datum>,
    return_ty: Option<lang_syntax::syntax::TypeId>,
    recur_owner: Option<Span>,
    recur_slots: Vec<RecurSlotAccess>,
    recur_entry_slots: BTreeSet<Span>,
    recur_prior_holds: usize,
    recur_traversal: Option<RecurCollectionTraversal>,
    reachable: bool,
    probing_defer: bool,
    in_function: bool,
    is_with_fn: bool,
    runtime: bool,
    arena_stack: Vec<ArenaFrame>,
    active_region: AllocRegion,
    parent_token_region: Option<AllocRegion>,
    split_slice_region: Option<AllocRegion>,
}

#[derive(Clone, Copy)]
struct AliasInstance {
    invocation: Span,
    value: Span,
    receiver: Span,
}

type Context = Box<ContextInner>;

impl ContextInner {
    fn application(&self, site: Span) -> Span {
        self.alias_instance
            .filter(|alias| alias.invocation == site)
            .map_or(site, |alias| alias.value)
    }

    fn new(owner: Span) -> Context {
        Box::new(Self {
            owner,
            alias_instance: None,
            file: owner.file,
            scope: owner,
            hir_scope: None,
            formals: Vec::new(),
            caller_slots: BTreeSet::new(),
            caller_sources: BTreeSet::new(),
            capture_modes: None,
            new_formals: BTreeSet::new(),
            via: BTreeSet::new(),
            via_callback_formals: BTreeSet::new(),
            member_via: false,
            handlers: BTreeMap::new(),
            handled_effects: BTreeSet::new(),
            handled_effect_vars: BTreeSet::new(),
            outer_ctl_handlers: BTreeSet::new(),
            local_effects: BTreeSet::new(),
            defers: Vec::new(),
            reserved_inputs: Vec::new(),
            strict_bindings: BTreeMap::new(),
            no_ctl: None,
            ctl_boundary: None,
            recur_defer_depth: None,
            expected: Mode::Plain,
            returns: Vec::new(),
            declared_contained: Vec::new(),
            return_values: Vec::new(),
            return_ty: None,
            recur_owner: None,
            recur_slots: Vec::new(),
            recur_entry_slots: BTreeSet::new(),
            recur_prior_holds: 0,
            recur_traversal: None,
            reachable: true,
            probing_defer: false,
            in_function: false,
            is_with_fn: false,
            runtime: true,
            arena_stack: Vec::new(),
            active_region: AllocRegion::CallerAlloc,
            parent_token_region: None,
            split_slice_region: None,
        })
    }

    fn span_encloses(outer: Span, inner: Span) -> bool {
        outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
    }

    fn region_dominates(&self, val: AllocRegion, target: AllocRegion) -> bool {
        match (val, target) {
            (AllocRegion::StaticOrGc | AllocRegion::OwnedHeap, _) => true,
            (AllocRegion::CallerAlloc, AllocRegion::CallerAlloc | AllocRegion::Local { .. }) => {
                true
            }
            (AllocRegion::CallerAlloc, AllocRegion::StaticOrGc | AllocRegion::OwnedHeap) => true,
            (
                AllocRegion::Local {
                    scope: s1,
                    depth: d1,
                },
                AllocRegion::Local {
                    scope: s2,
                    depth: d2,
                },
            ) => {
                if s1 == s2 {
                    true
                } else if d1 < d2 {
                    self.arena_stack
                        .get((d1 as usize).saturating_sub(1))
                        .is_some_and(|f| f.scope == s1)
                        && self
                            .arena_stack
                            .get((d2 as usize).saturating_sub(1))
                            .is_some_and(|f| f.scope == s2)
                } else {
                    false
                }
            }
            (AllocRegion::Local { .. }, _) => false,
        }
    }

    fn region_dominates_decl(&self, val: AllocRegion, decl: Span) -> bool {
        match val {
            AllocRegion::StaticOrGc | AllocRegion::OwnedHeap | AllocRegion::CallerAlloc => true,
            AllocRegion::Local { scope, .. } => Self::span_encloses(scope, decl),
        }
    }

    fn set_caller_storage(&mut self, outer: &Ledger) {
        self.caller_slots.extend(outer.slots.keys().copied());
        for slot in outer.slots.values() {
            self.caller_sources.extend(
                outer
                    .loop_snapshot(&slot.value)
                    .origins()
                    .map(|origin| origin.region.source),
            );
        }
    }

    fn mark_capture(&self, slot: &Slot, value: &mut Datum) {
        if !self.caller_slots.contains(&slot.decl) {
            return;
        }
        let mode = match &self.capture_modes {
            Some(modes) => modes.get(&slot.decl).copied(),
            None => Some(slot.mode),
        };
        if let Some(mode @ (Mode::Mut | Mode::Shared)) = mode {
            value.enter_capture(
                self.owner,
                slot.decl,
                mode,
                self.capture_modes.is_none(),
                &self.caller_sources,
            );
        }
    }
}

struct Requirement {
    fact: Fact,
    span: Span,
    message: &'static str,
}

struct CaptureConflict {
    conditions: Vec<(Fact, bool)>,
    code: Code,
    span: Span,
    message: &'static str,
    secondary: Option<(Span, &'static str)>,
    help: Option<&'static str>,
}

#[derive(Clone, Copy)]
struct OuterSlotInfo {
    mode: Mode,
    live: bool,
    draft_source: Option<Span>,
}

#[derive(Clone, Copy)]
pub(super) struct ExitContext<'a> {
    pub(super) prior_slots: &'a BTreeSet<Span>,
    pub(super) prior_holds: usize,
    pub(super) prior_defers: usize,
    pub(super) exiting_function: bool,
    pub(super) tail_return: bool,
    pub(super) in_tail_branch: bool,
}

struct DefinitionCheck {
    owner: Span,
    id: DefinitionId,
    formals: Vec<Option<Span>>,
    declared: Callable,
    return_sources: Vec<ReturnSource>,
    region_to_return: Vec<usize>,
    returns_caller_alloc: bool,
    returns: Vec<Datum>,
    updates: BTreeMap<Region, Replacement>,
    storage_flow: Option<StorageFlow>,
    normal_exit: bool,
    via: BTreeSet<Span>,
    member_axes: Vec<(usize, Region)>,
    returned_new: bool,
    capture_names: BTreeSet<Span>,
    capture_decls: BTreeMap<Span, (bool, Mode)>,
    invalid_captures: BTreeSet<Span>,
    outer_slots: BTreeMap<Span, OuterSlotInfo>,
    is_meta: bool,
    has_holes: bool,
    has_pruned_meta: bool,
}

#[derive(Clone, Debug)]
struct CallEdge {
    caller_owner: Span,
    callee_owner: Span,
    handled_ops: BTreeSet<Operation>,
}

struct ModeUse {
    span: Span,
    callee: DefinitionId,
    choices: Vec<(usize, Input, Span)>,
}

#[derive(Clone)]
struct ClosureModes {
    local_effects: Option<(Span, BTreeSet<Fact>)>,
    formals: Vec<Option<Span>>,
    via: BTreeSet<Span>,
    implicit_via: bool,
    member_axes: Vec<(usize, Region)>,
    returns: Vec<Datum>,
    updates: BTreeMap<Region, Replacement>,
    storage_flow: Option<StorageFlow>,
    models_publication: bool,
    captures: Vec<(Span, bool)>,
}

struct Analyzer<'a> {
    program: &'a TypedProgram,
    match_instances: Vec<&'a ty::SpecializedMatchArm>,
    imports: &'a super::ImportedAccess,
    no: lang_source::target::NoProfile,
    tainted_defs: &'a BTreeSet<DefinitionId>,
    diagnostics: Vec<Diagnostic>,
    rules: Vec<Rule<Fact>>,
    requirements: Vec<Requirement>,
    deferred_errors: Vec<(Vec<Fact>, Diagnostic)>,
    capture_conflicts: Vec<CaptureConflict>,
    mode_constraints: Vec<domains::ModeConstraint>,
    mode_applications: Vec<domains::Application>,
    via_callable_coercions: Vec<domains::ViaCallableCoercion>,
    mode_uses: Vec<ModeUse>,
    member_schemas: BTreeMap<Span, Vec<Region>>,
    closure_modes: BTreeMap<Span, ClosureModes>,
    closure_captures: BTreeMap<Span, Vec<(Span, Mode)>>,
    higher_order: higher_order::Calls,
    snapshots: snapshots::Checks,
    snapshot_invocations: Vec<calls::SnapshotInvocation>,
    snapshot_call_summaries: BTreeMap<Span, BTreeSet<super::SnapshotCall>>,
    snapshot_providers: calls::SnapshotProviders,
    invocation_summaries: BTreeMap<Span, BTreeSet<Invocation>>,
    mode_call_summaries: BTreeMap<Span, BTreeSet<CallbackModeCall>>,
    callback_results: Vec<calls::CallbackResult>,
    recur_jumps: BTreeMap<Span, Vec<(Ledger, Vec<Datum>)>>,
    loop_breaks: BTreeMap<Span, Vec<(Ledger, Datum)>>,
    recur_traversal_samples: BTreeMap<Span, BTreeSet<ResultOccurrence>>,
    recur_traversal_invalid: BTreeSet<Span>,
    binding_scopes: BTreeMap<Span, Span>,
    storage_exits: BTreeMap<Span, Vec<storage::StorageExit>>,
    recursive_storage: BTreeMap<Span, storage::CallStorage>,
    recursive_calls: BTreeSet<Span>,
    resolving_callback_results: BTreeSet<usize>,
    resolving_interface_results: BTreeSet<Span>,
    replaying_storage: BTreeSet<(Span, storage::ReplaySite)>,
    storage_read_sites: BTreeMap<storage::ReadSite, usize>,
    functions: Vec<DefinitionCheck>,
    call_edges: Vec<CallEdge>,
    done: BTreeSet<DefinitionId>,
    checked_defers: BTreeSet<Span>,
    generic_linear_calls: Vec<GenericLinearCall>,
    effect_sites: BTreeMap<(Span, String), Span>,
    effect_origins: BTreeMap<usize, (Span, conditional::Activation)>,
    effect_plan: crate::behavior::EffectPlan,
    hole_contexts: BTreeMap<Span, super::HoleAccessInfo>,
}

type GenericLinearCall = (Option<DefinitionId>, DefinitionId, Span, Vec<(usize, Mode)>);

struct AnalyzerCheckpoint {
    diagnostics: usize,
    rules: usize,
    requirements: usize,
    deferred_errors: usize,
    capture_conflicts: usize,
    mode_constraints: usize,
    mode_applications: usize,
    via_callable_coercions: usize,
    mode_uses: usize,
    generic_linear_calls: usize,
    snapshot_invocations: usize,
    callback_results: usize,
    call_edges: usize,
    functions: usize,
}

impl Analyzer<'_> {
    pub(super) fn checkpoint(&self) -> AnalyzerCheckpoint {
        AnalyzerCheckpoint {
            diagnostics: self.diagnostics.len(),
            rules: self.rules.len(),
            requirements: self.requirements.len(),
            deferred_errors: self.deferred_errors.len(),
            capture_conflicts: self.capture_conflicts.len(),
            mode_constraints: self.mode_constraints.len(),
            mode_applications: self.mode_applications.len(),
            via_callable_coercions: self.via_callable_coercions.len(),
            mode_uses: self.mode_uses.len(),
            generic_linear_calls: self.generic_linear_calls.len(),
            snapshot_invocations: self.snapshot_invocations.len(),
            callback_results: self.callback_results.len(),
            call_edges: self.call_edges.len(),
            functions: self.functions.len(),
        }
    }

    pub(super) fn rollback(&mut self, cp: AnalyzerCheckpoint) {
        self.diagnostics.truncate(cp.diagnostics);
        if self.rules.len() > cp.rules {
            self.effect_origins.split_off(&cp.rules);
        }
        self.rules.truncate(cp.rules);
        self.requirements.truncate(cp.requirements);
        self.deferred_errors.truncate(cp.deferred_errors);
        self.capture_conflicts.truncate(cp.capture_conflicts);
        self.mode_constraints.truncate(cp.mode_constraints);
        self.mode_applications.truncate(cp.mode_applications);
        self.via_callable_coercions
            .truncate(cp.via_callable_coercions);
        self.mode_uses.truncate(cp.mode_uses);
        self.generic_linear_calls.truncate(cp.generic_linear_calls);
        self.snapshot_invocations.truncate(cp.snapshot_invocations);
        self.callback_results.truncate(cp.callback_results);
        self.call_edges.truncate(cp.call_edges);
        self.functions.truncate(cp.functions);
    }
}

#[allow(clippy::too_many_arguments)]
fn collect<'a>(
    program: &'a TypedProgram,
    imports: &'a super::ImportedAccess,
    no: lang_source::target::NoProfile,
    reachable_stdlib: Option<&std::collections::HashSet<DefinitionId>>,
    tainted_defs: &'a BTreeSet<DefinitionId>,
    tainted_stmt_spans: &BTreeSet<Span>,
    prior_error_spans: &[Span],
    recursive_storage: BTreeMap<Span, storage::CallStorage>,
    storage_read_sites: BTreeMap<storage::ReadSite, usize>,
) -> Analyzer<'a> {
    collect_scoped(
        program,
        imports,
        no,
        reachable_stdlib,
        tainted_defs,
        tainted_stmt_spans,
        prior_error_spans,
        recursive_storage,
        storage_read_sites,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn collect_scoped<'a>(
    program: &'a TypedProgram,
    imports: &'a super::ImportedAccess,
    no: lang_source::target::NoProfile,
    reachable_stdlib: Option<&std::collections::HashSet<DefinitionId>>,
    tainted_defs: &'a BTreeSet<DefinitionId>,
    tainted_stmt_spans: &BTreeSet<Span>,
    prior_error_spans: &[Span],
    recursive_storage: BTreeMap<Span, storage::CallStorage>,
    storage_read_sites: BTreeMap<storage::ReadSite, usize>,
    active_owners: Option<&BTreeSet<Span>>,
) -> Analyzer<'a> {
    let mut analyzer = Analyzer::new(
        program,
        imports,
        no,
        tainted_defs,
        recursive_storage,
        storage_read_sites,
    );
    struct CollectFilter<'s> {
        is_pruned_stdlib: bool,
        reachable_stdlib: Option<&'s std::collections::HashSet<DefinitionId>>,
        active_owners: Option<&'s BTreeSet<Span>>,
        tainted_defs: &'s BTreeSet<DefinitionId>,
        tainted_stmt_spans: &'s BTreeSet<Span>,
        prior_error_spans: &'s [Span],
    }

    fn span_encloses_any(outer: Span, spans: &[Span]) -> bool {
        spans
            .iter()
            .any(|s| s.file == outer.file && outer.start <= s.start && s.end <= outer.end)
    }

    fn collect_module_items(
        analyzer: &mut Analyzer<'_>,
        context: &mut Context,
        ledger: &mut Ledger,
        file: &lang_hir::File,
        items: &[StmtId],
        filter: &CollectFilter<'_>,
        skipped_top_level: &mut bool,
    ) {
        for &item in items {
            let stmt_node = file.ast.stmt(item);
            match &stmt_node.value.kind {
                StmtKind::Function(fun) => {
                    if let Some(fn_id) = analyzer
                        .program
                        .hir
                        .resolve(fun.name.span)
                        .and_then(Resolution::definition)
                    {
                        if filter.tainted_defs.contains(&fn_id) {
                            continue;
                        }
                        if filter.is_pruned_stdlib
                            && fun.body.is_some()
                            && filter
                                .reachable_stdlib
                                .is_some_and(|set| !set.contains(&fn_id))
                        {
                            continue;
                        }
                    } else if span_encloses_any(stmt_node.span, filter.prior_error_spans) {
                        continue;
                    }
                    if let Some(active) = filter.active_owners
                        && !active.iter().any(|owner| {
                            owner.file == stmt_node.span.file
                                && stmt_node.span.start <= owner.start
                                && owner.end <= stmt_node.span.end
                        })
                    {
                        continue;
                    }
                    analyzer.statement(context, ledger, item, false);
                }
                StmtKind::Sub {
                    items: sub_items, ..
                }
                | StmtKind::ForeignUse {
                    items: sub_items, ..
                } => {
                    collect_module_items(
                        analyzer,
                        context,
                        ledger,
                        file,
                        sub_items,
                        filter,
                        skipped_top_level,
                    );
                }
                StmtKind::Expr(expr_id)
                    if matches!(
                        file.ast.expr(*expr_id).value,
                        Expr::Meta(_)
                            | Expr::If { is_meta: true, .. }
                            | Expr::Match { is_meta: true, .. }
                            | Expr::GuardMatch { is_meta: true, .. }
                            | Expr::Per { is_meta: true, .. }
                    ) =>
                {
                    if filter.tainted_stmt_spans.contains(&stmt_node.span)
                        || span_encloses_any(stmt_node.span, filter.prior_error_spans)
                    {
                        *skipped_top_level = true;
                        continue;
                    }
                    let mut meta_ctx = ContextInner::new(stmt_node.span);
                    meta_ctx.file = file.id;
                    meta_ctx.hir_scope = context.hir_scope;
                    meta_ctx.runtime = false;
                    let mut meta_ledger = Box::new(Ledger::default());
                    let _ = analyzer.expr(&mut meta_ctx, &mut meta_ledger, *expr_id);
                    analyzer.check_linear(&meta_ledger, &BTreeSet::new());
                }
                _ => {
                    if filter.tainted_stmt_spans.contains(&stmt_node.span)
                        || span_encloses_any(stmt_node.span, filter.prior_error_spans)
                    {
                        *skipped_top_level = true;
                        continue;
                    }
                    analyzer.statement(context, ledger, item, false);
                }
            }
        }
    }

    analyzer.load_interface_calls();
    for file in program.hir.files() {
        let filter = CollectFilter {
            is_pruned_stdlib: reachable_stdlib.is_some()
                && program.hir.is_embedded_stdlib_file(file.id),
            reachable_stdlib,
            active_owners,
            tainted_defs,
            tainted_stmt_spans,
            prior_error_spans,
        };
        let mut ledger = Ledger::default();
        let mut context = ContextInner::new(Span::new(file.id, 0, 0));
        let mut skipped_top_level = false;
        collect_module_items(
            &mut analyzer,
            &mut context,
            &mut ledger,
            file,
            &file.ast.items,
            &filter,
            &mut skipped_top_level,
        );
        if !skipped_top_level {
            analyzer.check_results(&ledger, &BTreeSet::new());
            analyzer.check_linear(&ledger, &BTreeSet::new());
        }
    }
    analyzer
}

fn ty_has_unresolved(ty: &Ty) -> bool {
    match ty {
        Ty::Unknown | Ty::Infer(_) => true,
        Ty::Projection(base, _) | Ty::Set(base) | Ty::Refined(base, _) => ty_has_unresolved(base),
        Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
            lang_ty::GenericValue::Type(t) => ty_has_unresolved(t),
            _ => false,
        }),
        Ty::Tuple(members) => members.iter().any(|m| ty_has_unresolved(&m.ty)),
        Ty::Record(fields, _) => fields.values().any(|m| ty_has_unresolved(&m.ty)),
        Ty::Array(elem) => ty_has_unresolved(&elem.ty),
        Ty::Map(k, v) => ty_has_unresolved(k) || ty_has_unresolved(&v.ty),
        Ty::Callable(c) => {
            c.parameters.iter().any(|p| ty_has_unresolved(&p.ty)) || ty_has_unresolved(&c.result)
        }
        Ty::TypeFn { params, result } => {
            params.iter().any(ty_has_unresolved) || ty_has_unresolved(result)
        }
        Ty::TypeValue(Some(inner)) => ty_has_unresolved(inner),
        Ty::Fragment(_, arguments) => arguments.iter().any(ty_has_unresolved),
        Ty::SumSpec(variants) => variants
            .values()
            .any(|ms| ms.iter().any(|m| ty_has_unresolved(&m.ty))),
        Ty::Domain(items) => items.iter().any(ty_has_unresolved),
        _ => false,
    }
}

fn compute_tainted_defs(
    program: &TypedProgram,
    prior_error_spans: &[Span],
) -> (BTreeSet<DefinitionId>, BTreeSet<Span>) {
    let mut tainted = BTreeSet::new();
    let mut def_stmt_spans: Vec<(DefinitionId, Span)> = Vec::new();
    let mut stmt_span_by_def: BTreeMap<DefinitionId, Span> = BTreeMap::new();

    for (def_id, def) in program.hir.definitions() {
        let file_id = def.name.span.file;
        if file_id == lang_source::span::FileId::BUILTIN
            || program.hir.is_embedded_stdlib_file(file_id)
        {
            continue;
        }
        let Some(stmt_id) = def.stmt else {
            continue;
        };
        let file = program.hir.file(file_id);
        let stmt = file.ast.stmt(stmt_id);
        if matches!(
            stmt.value.kind,
            StmtKind::Sub { .. } | StmtKind::ForeignUse { .. }
        ) {
            continue;
        }
        let stmt_span = stmt.span;
        def_stmt_spans.push((def_id, stmt_span));
        stmt_span_by_def.insert(def_id, stmt_span);

        // Seed 1: primary diagnostic span lies inside the item's statement span or overlaps its name.
        let hit_error = prior_error_spans.iter().any(|s| {
            (s.file == stmt_span.file && stmt_span.start <= s.start && s.end <= stmt_span.end)
                || (s.file == def.name.span.file
                    && s.start <= def.name.span.end
                    && def.name.span.start <= s.end)
        });
        if hit_error {
            tainted.insert(def_id);
        }

        // Seed 2: bodied functions with missing or unresolved callable signatures.
        if let StmtKind::Function(fun) = &stmt.value.kind
            && fun.body.is_some()
        {
            let sig_broken = match program.callables.get(&def_id) {
                None => true,
                Some(callable) => {
                    callable.parameters.iter().any(|p| ty_has_unresolved(&p.ty))
                        || ty_has_unresolved(&callable.result)
                }
            };
            if sig_broken {
                tainted.insert(def_id);
            }
        }
    }

    // Build reverse-reference adjacency (target_def -> referencing_defs) and parent -> child containment.
    let mut referenced_by: BTreeMap<DefinitionId, Vec<DefinitionId>> = BTreeMap::new();
    for &(def_id, stmt_span) in &def_stmt_spans {
        for (_, target_id) in program.hir.references_within(stmt_span) {
            if target_id != def_id {
                referenced_by.entry(target_id).or_default().push(def_id);
            }
        }
    }

    // Seed 3 + 4: transitive closure over nested child definitions and reverse references.
    let mut queue: std::collections::VecDeque<DefinitionId> = tainted.iter().copied().collect();
    while let Some(bad) = queue.pop_front() {
        if let Some(&bad_span) = stmt_span_by_def.get(&bad) {
            for &(child_id, child_span) in &def_stmt_spans {
                if child_span.file == bad_span.file
                    && bad_span.start <= child_span.start
                    && child_span.end <= bad_span.end
                    && tainted.insert(child_id)
                {
                    queue.push_back(child_id);
                }
            }
        }
        if let Some(callers) = referenced_by.get(&bad) {
            for &caller in callers {
                if tainted.insert(caller) {
                    queue.push_back(caller);
                }
            }
        }
    }

    let tainted_stmt_spans = tainted
        .iter()
        .filter_map(|id| stmt_span_by_def.get(id).copied())
        .collect();
    (tainted, tainted_stmt_spans)
}

pub(super) fn analyze_partial_isolated(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
    mode: super::AnalysisMode,
    no: lang_source::target::NoProfile,
    prior_error_spans: &[Span],
) -> (Analysis, Vec<Diagnostic>) {
    let (tainted_defs, tainted_stmt_spans) = compute_tainted_defs(program, prior_error_spans);
    let reachable = program.hir.reachable_stdlib_defs();
    analyze_with_mode_inner(
        program,
        imports,
        mode,
        no,
        Some(&reachable),
        &tainted_defs,
        &tainted_stmt_spans,
        prior_error_spans,
    )
}

pub(super) fn analyze_with_mode(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
    mode: super::AnalysisMode,
) -> (Analysis, Vec<Diagnostic>) {
    analyze_with_mode_and_no(program, imports, mode, lang_source::target::NoProfile::NONE)
}

pub(super) fn analyze_with_mode_and_no(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
    mode: super::AnalysisMode,
    no: lang_source::target::NoProfile,
) -> (Analysis, Vec<Diagnostic>) {
    let empty_defs = BTreeSet::new();
    let empty_spans = BTreeSet::new();
    let reachable = program.hir.reachable_stdlib_defs();
    analyze_with_mode_inner(
        program,
        imports,
        mode,
        no,
        Some(&reachable),
        &empty_defs,
        &empty_spans,
        &[],
    )
}

pub(super) fn analyze_stdlib_full(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
) -> (Analysis, Vec<Diagnostic>) {
    let empty_defs = BTreeSet::new();
    let empty_spans = BTreeSet::new();
    analyze_with_mode_inner(
        program,
        imports,
        super::AnalysisMode::Check,
        lang_source::target::NoProfile::NONE,
        None,
        &empty_defs,
        &empty_spans,
        &[],
    )
}

pub(super) fn analyze_stdlib_subset(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
    reachable_stdlib: &std::collections::HashSet<DefinitionId>,
) -> (Analysis, Vec<Diagnostic>) {
    let empty_defs = BTreeSet::new();
    let empty_spans = BTreeSet::new();
    analyze_with_mode_inner(
        program,
        imports,
        super::AnalysisMode::Check,
        lang_source::target::NoProfile::NONE,
        Some(reachable_stdlib),
        &empty_defs,
        &empty_spans,
        &[],
    )
}

#[cfg(test)]
fn analyze_with_mode_impl(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
    mode: super::AnalysisMode,
    prune_unreachable_stdlib: bool,
) -> (Analysis, Vec<Diagnostic>) {
    let empty_defs = BTreeSet::new();
    let empty_spans = BTreeSet::new();
    let reachable = prune_unreachable_stdlib.then(|| program.hir.reachable_stdlib_defs());
    analyze_with_mode_inner(
        program,
        imports,
        mode,
        lang_source::target::NoProfile::NONE,
        reachable.as_ref(),
        &empty_defs,
        &empty_spans,
        &[],
    )
}

#[allow(clippy::too_many_arguments)]
fn analyze_with_mode_inner(
    program: &TypedProgram,
    imports: &super::ImportedAccess,
    mode: super::AnalysisMode,
    no: lang_source::target::NoProfile,
    reachable_stdlib: Option<&std::collections::HashSet<DefinitionId>>,
    tainted_defs: &BTreeSet<DefinitionId>,
    tainted_stmt_spans: &BTreeSet<Span>,
    prior_error_spans: &[Span],
) -> (Analysis, Vec<Diagnostic>) {
    let mut analyzer = storage::solve_recursive_storage(
        program,
        imports,
        no,
        reachable_stdlib,
        tainted_defs,
        tainted_stmt_spans,
        prior_error_spans,
    );
    analyzer.link_higher_order_calls();
    analyzer.check_snapshot_calls();
    let mut analysis = Analysis {
        imported_functions: imports.functions.keys().copied().collect(),
        ..Analysis::default()
    };
    analysis.tainted_defs = tainted_defs.clone();
    if analyzer.rules.iter().any(|r| {
        r.conclusion.guarded() && !matches!(r.conclusion.obligation, Obligation::Invoke(_))
    }) {
        analyzer.effect_plan =
            crate::behavior::EffectPlan::collect(program, &analysis, imports, reachable_stdlib);
    }
    let effect_conditions = analyzer.solve_effect_conditions(&mut analysis);
    analyzer.effect_plan = Default::default();
    let facts = horn::solve(&analyzer.rules);
    analyzer.check_effect_contracts(&mut analysis, &effect_conditions, &facts);
    let fix_closure = if mode == super::AnalysisMode::Fix {
        Some(analyzer.solve_fix_effect_closure(&facts))
    } else {
        None
    };
    for conflict in std::mem::take(&mut analyzer.capture_conflicts) {
        if conflict
            .conditions
            .iter()
            .all(|(fact, expected)| facts.contains(fact) == *expected)
        {
            let mut diag = Diagnostic::error(conflict.code, conflict.span, conflict.message);
            if let Some((sec_span, sec_msg)) = conflict.secondary
                && sec_span != conflict.span
            {
                diag = diag.with_label(sec_span, sec_msg);
            }
            if let Some(help) = conflict.help {
                diag = diag.with_help(help);
            }
            analyzer.error_diag(diag);
        }
    }
    for (premises, diagnostic) in std::mem::take(&mut analyzer.deferred_errors) {
        if premises.iter().all(|fact| facts.contains(fact))
            && !analyzer.diagnostics.iter().any(|reported| {
                reported.code == diagnostic.code && reported.primary == diagnostic.primary
            })
        {
            analyzer.diagnostics.push(diagnostic);
        }
    }
    analysis.horn_rules = horn::oracle_input(&analyzer.rules);
    for (&definition, import) in &imports.functions {
        analysis
            .summaries
            .insert(definition, import.summary.clone());
        if !import.domain.is_empty() {
            analysis.via.insert(definition, import.domain.clone());
        }
    }
    let functions = std::mem::take(&mut analyzer.functions);
    let hole_owners: BTreeSet<Span> = functions
        .iter()
        .filter(|f| f.has_holes)
        .map(|f| f.owner)
        .collect();
    for requirement in std::mem::take(&mut analyzer.requirements) {
        if !facts.contains(&requirement.fact) && !hole_owners.contains(&requirement.fact.owner) {
            analyzer.error(Code::E0527, requirement.span, requirement.message);
        }
    }
    let mut sharing_inputs = BTreeMap::new();
    let mut domains = domains::Domains::default();
    let owner_names: BTreeMap<Span, String> = if fix_closure.is_some() {
        functions
            .iter()
            .map(|f| (f.owner, program.hir.definition(f.id).name.value.clone()))
            .collect()
    } else {
        BTreeMap::new()
    };
    for function in functions {
        let summary = analyzer.finish_function(&facts, &function);
        let guards = analyzer.published_conditions(
            function.owner,
            &function.declared,
            &function.formals,
            &effect_conditions,
        );
        if !guards.is_empty() {
            analysis.effect_conditions.insert(function.owner, guards);
        }
        if let Some((fix_rules, fix_facts, derived_by)) = &fix_closure
            && !program.hir.is_embedded_stdlib_file(function.owner.file)
        {
            let inferred = analyzer.build_inferred_signature(
                &function,
                &summary,
                &facts,
                functions::FixClosure {
                    rules: fix_rules,
                    facts: fix_facts,
                    derived_by,
                },
                &owner_names,
            );
            analysis
                .fix_meta
                .inferred_sigs
                .insert(function.id, inferred);
        }
        let instances = analyzer.via_table(&function, &summary, &facts);
        let sharing: BTreeSet<_> = function
            .formals
            .iter()
            .enumerate()
            .filter_map(|(index, formal)| {
                formal
                    .filter(|&span| {
                        facts.contains(&Fact {
                            owner: function.owner,
                            obligation: Obligation::NeedsSharing(span),
                        })
                    })
                    .map(|_| index)
            })
            .collect();
        sharing_inputs.insert(function.id, sharing);
        if !instances.is_empty() {
            domains.register_function(program, &function, &instances);
            analysis.via.insert(function.id, instances);
        }
        analysis.summaries.insert(function.id, summary);
    }
    for use_site in std::mem::take(&mut analyzer.mode_uses) {
        if !program.hir.is_embedded_stdlib_file(use_site.span.file) {
            analysis.via_calls.push(super::ViaCallSite {
                span: use_site.span,
                callee: use_site.callee,
                choices: use_site
                    .choices
                    .iter()
                    .map(|&(idx, mode, _)| (idx, mode))
                    .collect(),
            });
        }
        let Some(summary) = analysis.summaries.get(&use_site.callee) else {
            continue;
        };
        for (index, mode, span) in use_site.choices {
            if mode != Input::Shared
                && (summary.retained.contains(&index)
                    || sharing_inputs
                        .get(&use_site.callee)
                        .is_some_and(|indices| indices.contains(&index)))
            {
                analyzer.error(
                    Code::E0520,
                    span,
                    "via application requires shared writable reception",
                );
            } else if summary.writes.contains(&index)
                && matches!(mode, Input::Plain | Input::Ref)
                && !matches!(
                    analyzer.ty(span).base_ty(),
                    Ty::Callable(cb) if !cb.has_writable_up() && !cb.open_state
                )
            {
                analyzer.error(
                    Code::E0520,
                    span,
                    "via application requires a writable source",
                );
            } else if summary.invoked.contains(&index)
                && matches!(mode, Input::Plain | Input::Ref)
                && matches!(
                    analyzer.ty(span).base_ty(),
                    Ty::Callable(cb) if cb.has_writable_up()
                )
            {
                analyzer.error(
                    Code::E0520,
                    span,
                    "invoking a writable callable requires 'mut' or '^mut' authority",
                );
            }
        }
    }
    let generic_linear_calls = std::mem::take(&mut analyzer.generic_linear_calls);
    fn ty_mentions_param(ty: &Ty, target: DefinitionId) -> bool {
        match ty {
            Ty::Param(id) => *id == target,
            Ty::Refined(inner, _) => ty_mentions_param(inner, target),
            Ty::Array(item) => ty_mentions_param(&item.ty, target),
            Ty::Map(k, v) => ty_mentions_param(k, target) || ty_mentions_param(&v.ty, target),
            Ty::Set(e) => ty_mentions_param(e, target),
            Ty::Tuple(items) => items.iter().any(|i| ty_mentions_param(&i.ty, target)),
            Ty::Record(fields, _) => fields.values().any(|f| ty_mentions_param(&f.ty, target)),
            Ty::Adt(adt) => adt.arguments.iter().any(|a| match a {
                lang_ty::GenericValue::Type(t) => ty_mentions_param(t, target),
                _ => false,
            }),
            Ty::Callable(c) => {
                c.parameters
                    .iter()
                    .any(|p| ty_mentions_param(&p.ty, target))
                    || ty_mentions_param(&c.result, target)
            }
            Ty::Domain(ms) => ms.iter().any(|m| ty_mentions_param(m, target)),
            _ => false,
        }
    }
    let is_borrowed_only =
        |callee_id: DefinitionId, param_id: DefinitionId, arg_modes: &[(usize, Mode)]| -> bool {
            let call_mode_for = |param_idx: usize| -> Option<Mode> {
                arg_modes
                    .iter()
                    .find_map(|&(idx, mode)| (idx == param_idx).then_some(mode))
            };
            program.callables.get(&callee_id).is_some_and(|call| {
                let mut seen_param = false;
                let mut all_borrowed = true;
                for (pidx, cparam) in call.parameters.iter().enumerate() {
                    if cparam.is_meta {
                        continue;
                    }
                    if ty_mentions_param(&cparam.ty, param_id) {
                        seen_param = true;
                        let effective = match cparam.mode {
                            Mode::Via => call_mode_for(pidx).unwrap_or(Mode::Plain),
                            other => other,
                        };
                        let is_direct_param =
                            matches!(cparam.ty.base_ty(), Ty::Param(id) if *id == param_id);
                        let safe_borrow = match effective {
                            Mode::Ref => true,
                            Mode::Mut => is_direct_param,
                            _ => false,
                        };
                        if !safe_borrow {
                            all_borrowed = false;
                            break;
                        }
                    }
                }
                seen_param && all_borrowed && !ty_mentions_param(&call.result, param_id)
            })
        };
    // Transitive propagation across generic -> generic calls: if generic `outer<T>` passes a
    // type mentioning `T` into generic `inner<U>` where `U` forbids drop/dup/suspend (and is not
    // strictly borrowed), propagate those linear restrictions onto `outer`'s `T` summary.
    let mut changed = true;
    while changed {
        changed = false;
        for (caller_opt, callee_id, call_span, arg_modes) in &generic_linear_calls {
            let Some(caller_id) = *caller_opt else {
                continue;
            };
            let Some(callee_summary) = analysis.summaries.get(callee_id).cloned() else {
                continue;
            };
            if callee_summary.forbids_linear_drop.is_empty()
                && callee_summary.forbids_linear_dup.is_empty()
                && callee_summary.forbids_linear_suspend.is_empty()
            {
                continue;
            }
            let Some(type_args) = program.type_arguments.get(call_span) else {
                continue;
            };
            let Some(callee_fun) = analyzer.function_syntax(*callee_id) else {
                continue;
            };
            let Some(caller_fun) = analyzer.function_syntax(caller_id) else {
                continue;
            };
            let caller_generics: BTreeMap<DefinitionId, usize> = caller_fun
                .generics
                .iter()
                .enumerate()
                .filter_map(|(i, g)| analyzer.definition(g.name.span).map(|id| (id, i)))
                .collect();
            if caller_generics.is_empty() {
                continue;
            }
            let mut add_drop = Vec::new();
            let mut add_dup = Vec::new();
            let mut add_suspend = Vec::new();
            for (idx, param) in callee_fun.generics.iter().enumerate() {
                let Some(param_id) = analyzer.definition(param.name.span) else {
                    continue;
                };
                let Some(concrete) = type_args.get(&param_id) else {
                    continue;
                };
                if is_borrowed_only(*callee_id, param_id, arg_modes) {
                    continue;
                }
                let mut mentioned = BTreeSet::new();
                program.collect_type_params(concrete, &mut mentioned);
                for pid in mentioned {
                    if !program.type_param_in_must_consume_position(concrete, pid) {
                        continue;
                    }
                    if let Some(&caller_idx) = caller_generics.get(&pid) {
                        if callee_summary.forbids_linear_drop.contains(&idx) {
                            add_drop.push(caller_idx);
                        }
                        if callee_summary.forbids_linear_dup.contains(&idx) {
                            add_dup.push(caller_idx);
                        }
                        if callee_summary.forbids_linear_suspend.contains(&idx) {
                            add_suspend.push(caller_idx);
                        }
                    }
                }
            }
            if let Some(caller_summary) = analysis.summaries.get_mut(&caller_id) {
                for i in add_drop {
                    if !caller_summary.forbids_linear_drop.contains(&i) {
                        caller_summary.forbids_linear_drop.push(i);
                        changed = true;
                    }
                }
                for i in add_dup {
                    if !caller_summary.forbids_linear_dup.contains(&i) {
                        caller_summary.forbids_linear_dup.push(i);
                        changed = true;
                    }
                }
                for i in add_suspend {
                    if !caller_summary.forbids_linear_suspend.contains(&i) {
                        caller_summary.forbids_linear_suspend.push(i);
                        changed = true;
                    }
                }
            }
        }
    }
    for (_, callee_id, call_span, arg_modes) in generic_linear_calls {
        let Some(summary) = analysis.summaries.get(&callee_id) else {
            continue;
        };
        if summary.forbids_linear_drop.is_empty()
            && summary.forbids_linear_dup.is_empty()
            && summary.forbids_linear_suspend.is_empty()
        {
            continue;
        }
        let Some(type_args) = program.type_arguments.get(&call_span) else {
            continue;
        };
        let Some(fun) = analyzer.function_syntax(callee_id) else {
            continue;
        };
        for (idx, param) in fun.generics.iter().enumerate() {
            let Some(param_id) = analyzer.definition(param.name.span) else {
                continue;
            };
            let Some(concrete) = type_args.get(&param_id) else {
                continue;
            };
            if !program.is_must_consume(concrete) {
                continue;
            }
            if is_borrowed_only(callee_id, param_id, &arg_modes) {
                continue;
            }
            let type_note = format!(
                "must-consume type `{}` instantiated for generic parameter `{}`",
                concrete.display(&program.hir),
                param.name.value
            );
            if summary.forbids_linear_dup.contains(&idx) {
                analyzer.error_diag(
                    Diagnostic::error(
                        Code::E0553,
                        call_span,
                        "cannot instantiate generic parameter with must-consume type where value may be duplicated or projected",
                    )
                    .with_note(type_note),
                );
            } else if summary.forbids_linear_drop.contains(&idx) {
                analyzer.error_diag(
                    Diagnostic::error(
                        Code::E0625,
                        call_span,
                        "cannot instantiate generic parameter with must-consume type where value may go unconsumed",
                    )
                    .with_note(type_note)
                    .with_help(
                        "handle the value with an explicit `match` so every path consumes the linear value",
                    ),
                );
            } else if summary.forbids_linear_suspend.contains(&idx) {
                analyzer.error_diag(
                    Diagnostic::error(
                        Code::E0625,
                        call_span,
                        "cannot instantiate generic parameter with must-consume type held across unhandled ctl",
                    )
                    .with_note(type_note),
                );
            }
        }
    }
    analyzer.restrict_mode_domains(&facts, &mut domains, &mut analysis);
    analysis.closure_captures = std::mem::take(&mut analyzer.closure_captures);
    analysis.hole_contexts = std::mem::take(&mut analyzer.hole_contexts);
    let (behavior, lowering_plan) =
        crate::behavior::analyze_with_plan(program, &analysis, imports, no, reachable_stdlib);
    analysis.returned_effects.clear();
    analysis.behavior = behavior;
    analysis.lowering_plan = lowering_plan;
    if no.io {
        fn collect_io_entries(
            program: &TypedProgram,
            file_id: lang_source::span::FileId,
            items: &[lang_syntax::syntax::StmtId],
            mains: &mut Vec<(DefinitionId, Span)>,
            pubs: &mut Vec<(DefinitionId, Span, String)>,
        ) {
            let ast = &program.hir.file(file_id).ast;
            for &stmt_id in items {
                let stmt = ast.stmt(stmt_id);
                match &stmt.value.kind {
                    lang_syntax::syntax::StmtKind::Function(f) if !f.is_meta => {
                        if let Some(def_id) = program
                            .hir
                            .resolve(f.name.span)
                            .and_then(|r| r.definition())
                        {
                            if f.name.value == "main" {
                                mains.push((def_id, f.name.span));
                            } else if stmt.value.visibility
                                == lang_syntax::syntax::Visibility::Public
                            {
                                pubs.push((def_id, f.name.span, f.name.value.clone()));
                            }
                        }
                    }
                    lang_syntax::syntax::StmtKind::Sub { items, .. } => {
                        collect_io_entries(program, file_id, items, mains, pubs);
                    }
                    _ => {}
                }
            }
        }
        let mut mains = Vec::new();
        let mut pubs = Vec::new();
        for file in program.hir.files() {
            if !program.hir.is_embedded_stdlib_file(file.id) {
                collect_io_entries(program, file.id, &file.ast.items, &mut mains, &mut pubs);
            }
        }
        let uses_io = |def_id: DefinitionId| -> bool {
            let declared = program
                .callables
                .get(&def_id)
                .is_some_and(|c| c.effects.iter().any(|e| e == "io"));
            let exercised = analysis
                .summaries
                .get(&def_id)
                .is_some_and(|s| s.effect_uses.iter().any(|u| u.effect == "io"));
            declared
                || exercised
                || analysis
                    .inferred_io
                    .contains(&program.hir.definition(def_id).name.span)
        };
        if !mains.is_empty() {
            for (def_id, span) in mains {
                if !tainted_defs.contains(&def_id) && uses_io(def_id) {
                    analyzer.error(
                        Code::E0628,
                        span,
                        "entrypoint `main` uses `@io` in a `no = [\"io\"]` package",
                    );
                }
            }
        } else {
            for (def_id, span, name) in pubs {
                if !tainted_defs.contains(&def_id) && uses_io(def_id) {
                    analyzer.error(
                        Code::E0628,
                        span,
                        format!("public function `{name}` uses `@io` in a `no = [\"io\"]` library package"),
                    );
                }
            }
        }
    }
    // Check `E0626` minimality on explicit `@gc`/`@panic`/`@abort`/`@diverge` annotations
    // on bodied named functions after interprocedural behavior analysis completes.
    for (&def_id, callable) in &program.callables {
        if callable.explicit_behaviors.is_empty() || tainted_defs.contains(&def_id) {
            continue;
        }
        let def = program.hir.definition(def_id);
        let file = program.hir.file(def.name.span.file);
        if file.is_interface() || program.hir.is_embedded_stdlib_file(def.name.span.file) {
            continue;
        }
        let has_body = def.stmt.is_some_and(|s| {
            matches!(
                &file.ast.stmt(s).value.kind,
                lang_syntax::syntax::StmtKind::Function(f) if f.body.is_some()
            )
        });
        if !has_body && program.hir.intrinsic(def_id).is_none() {
            continue;
        }
        let beh = analysis.behavior.summaries.get(&def_id);
        for &b in &callable.explicit_behaviors {
            let triggered = beh.is_some_and(|s| match b {
                lang_syntax::syntax::ForbiddenBehavior::Gc => s.may_gc,
                lang_syntax::syntax::ForbiddenBehavior::Alloc => s.may_alloc,
                lang_syntax::syntax::ForbiddenBehavior::Ctl => s.may_ctl,
                lang_syntax::syntax::ForbiddenBehavior::Block => s.may_block,
                lang_syntax::syntax::ForbiddenBehavior::Panic => s.may_panic,
                lang_syntax::syntax::ForbiddenBehavior::Abort => s.may_abort,
                lang_syntax::syntax::ForbiddenBehavior::Diverge => s.may_diverge,
            });
            if !triggered {
                analyzer.error(
                    Code::E0626,
                    def.name.span,
                    format!("declared @{} is never exercised", b.as_str()),
                );
            }
        }
    }
    for site in &analysis.behavior.defer_panics {
        let mut diag = Diagnostic::error(
            Code::E0628,
            site.defer_span,
            "defer body violates implicit '@no(ctl, panic)' (risk of uncatchable double-panic abort)",
        );
        if let Some(step) = site.witness.first()
            && let Some(at) = step.at
        {
            let detail = match (&step.call, step.cause) {
                (Some(call), Some(cause)) => {
                    format!("panic originates via `{call}` ({})", cause.as_str())
                }
                (Some(call), None) => format!("panic originates via `{call}`"),
                (None, Some(cause)) => format!("panic originates here ({})", cause.as_str()),
                (None, None) => "panic originates here".into(),
            };
            diag = diag.with_label(at, detail);
        }
        analyzer.error_diag(diag);
    }
    for violation in &analysis.behavior.forbid_violations {
        let code = if violation.is_coercion {
            Code::E0534
        } else {
            Code::E0628
        };
        let mut diag = Diagnostic::error(code, violation.span, violation.message.clone());
        let label_name = violation.behavior.as_str();
        let format_step = |step: &crate::behavior::WitnessStep, prefix: &str| -> String {
            match (&step.call, step.cause, &step.detail) {
                (Some(call), Some(cause), _) => {
                    format!("`@{label_name}` {prefix} via `{call}` ({})", cause.as_str())
                }
                (Some(call), None, _) => format!("`@{label_name}` {prefix} via `{call}`"),
                (None, Some(cause), Some(d)) => {
                    format!("`@{label_name}` {prefix} here ({}: {d})", cause.as_str())
                }
                (None, Some(cause), None) => {
                    format!("`@{label_name}` {prefix} here ({})", cause.as_str())
                }
                (None, None, Some(d)) => format!("`@{label_name}` {prefix} here ({d})"),
                (None, None, None) => format!("`@{label_name}` {prefix} here"),
            }
        };
        if let Some(step) = violation.witness.first() {
            let detail = format_step(step, "originates");
            if let Some(at) = step.at {
                diag = diag.with_label(at, detail);
            } else {
                diag = diag.with_note(detail);
            }
        }
        if violation.witness.len() > 1
            && let Some(root) = violation.witness.last()
        {
            let detail = format_step(root, "root cause");
            if let Some(at) = root.at {
                diag = diag.with_label(at, detail);
            } else {
                diag = diag.with_note(detail);
            }
        }
        if code == Code::E0628 {
            if violation
                .witness
                .iter()
                .any(|s| s.cause == Some(crate::behavior::WitnessCause::BigIntOverflow))
            {
                diag = diag.with_help(
                    "prove the range from the input type, container length or a `where` condition. Use `Bits` wrapping or saturation only if the API specifies it",
                );
            } else if violation.behavior == lang_syntax::syntax::ForbiddenBehavior::Gc {
                diag = diag.with_help(
                    "keep values in flat scalars/fixed `[N]T`, use `Sys::Buffer<T>` or `Sys::Arena::scoped` for manual buffers, or remove `@no(gc)`",
                );
            } else if violation.behavior == lang_syntax::syntax::ForbiddenBehavior::Alloc {
                diag = diag.with_help(
                    "avoid heap allocations (use fixed `[N]T` or caller-provided `mut` storage), or remove `@no(alloc)`",
                );
            }
        }
        analyzer.error_diag(diag);
    }
    (analysis, analyzer.diagnostics)
}

impl<'a> Analyzer<'a> {
    fn new(
        program: &'a TypedProgram,
        imports: &'a super::ImportedAccess,
        no: lang_source::target::NoProfile,
        tainted_defs: &'a BTreeSet<DefinitionId>,
        recursive_storage: BTreeMap<Span, storage::CallStorage>,
        storage_read_sites: BTreeMap<storage::ReadSite, usize>,
    ) -> Self {
        Self {
            program,
            match_instances: Vec::new(),
            imports,
            no,
            tainted_defs,
            diagnostics: Vec::new(),
            rules: Vec::new(),
            requirements: Vec::new(),
            deferred_errors: Vec::new(),
            capture_conflicts: Vec::new(),
            mode_constraints: Vec::new(),
            mode_applications: Vec::new(),
            via_callable_coercions: Vec::new(),
            mode_uses: Vec::new(),
            member_schemas: BTreeMap::new(),
            closure_modes: BTreeMap::new(),
            closure_captures: BTreeMap::new(),
            higher_order: higher_order::Calls::default(),
            snapshots: snapshots::Checks::default(),
            snapshot_invocations: Vec::new(),
            snapshot_call_summaries: BTreeMap::new(),
            snapshot_providers: calls::SnapshotProviders::default(),
            invocation_summaries: BTreeMap::new(),
            mode_call_summaries: BTreeMap::new(),
            callback_results: Vec::new(),
            recur_jumps: BTreeMap::new(),
            loop_breaks: BTreeMap::new(),
            recur_traversal_samples: BTreeMap::new(),
            recur_traversal_invalid: BTreeSet::new(),
            binding_scopes: BTreeMap::new(),
            storage_exits: BTreeMap::new(),
            recursive_storage,
            recursive_calls: BTreeSet::new(),
            resolving_callback_results: BTreeSet::new(),
            resolving_interface_results: BTreeSet::new(),
            replaying_storage: BTreeSet::new(),
            storage_read_sites,
            functions: Vec::new(),
            call_edges: Vec::new(),
            done: BTreeSet::new(),
            checked_defers: BTreeSet::new(),
            generic_linear_calls: Vec::new(),
            effect_sites: BTreeMap::new(),
            effect_origins: BTreeMap::new(),
            effect_plan: Default::default(),
            hole_contexts: BTreeMap::new(),
        }
    }

    fn ast(&self, file: FileId) -> &'a Ast {
        &self.program.hir.file(file).ast
    }

    fn ty(&self, span: Span) -> &'a Ty {
        self.match_instances
            .iter()
            .rev()
            .find_map(|case| case.types.get(&span))
            .or_else(|| self.program.types.get(&span))
            .unwrap_or(&Ty::Unknown)
    }

    fn binding_type(&self, binding: DefinitionId) -> Option<&'a Ty> {
        self.match_instances
            .iter()
            .rev()
            .find_map(|case| case.bindings.get(&binding))
            .or_else(|| self.program.bindings.get(&binding))
    }

    fn definition(&self, span: Span) -> Option<DefinitionId> {
        self.program
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    fn declaration(&self, span: Span) -> Option<Span> {
        self.definition(span)
            .map(|id| self.program.hir.definition(id).name.span)
    }

    fn error(&mut self, code: Code, span: Span, message: impl Into<String>) {
        self.error_diag(Diagnostic::error(code, span, message));
    }

    fn error_diag(&mut self, diagnostic: Diagnostic) {
        if !self
            .diagnostics
            .iter()
            .any(|diag| diag.code == diagnostic.code && diag.primary == diagnostic.primary)
        {
            self.diagnostics.push(diagnostic);
        }
    }

    fn check_conflict(
        &mut self,
        ctx: &Context,
        conflict: AccessConflict,
        condition: Option<(Fact, bool)>,
        span: Span,
        message: &'static str,
    ) {
        self.check_conflict_with_guidance(ctx, conflict, condition, span, message, None, None);
    }

    #[allow(clippy::too_many_arguments)]
    fn check_conflict_with_guidance(
        &mut self,
        ctx: &Context,
        conflict: AccessConflict,
        condition: Option<(Fact, bool)>,
        span: Span,
        message: &'static str,
        secondary: Option<(Span, &'static str)>,
        help: Option<&'static str>,
    ) {
        let mut conditions: Vec<_> = condition.into_iter().collect();
        if let Some(capture) = conflict.capture.filter(|capture| capture.inferred) {
            conditions.push((
                Fact {
                    owner: capture.callable,
                    obligation: Obligation::Write(capture.binding),
                },
                true,
            ));
        }
        let code = match conflict.kind {
            ConflictKind::Direct { writable } => {
                if writable {
                    Code::E0523
                } else {
                    Code::E0524
                }
            }
            ConflictKind::Via(via) => {
                if !ctx.reachable || ctx.probing_defer {
                    return;
                }
                self.mode_constraints.push(domains::ModeConstraint {
                    owner: via.mode_owner().unwrap_or(ctx.owner),
                    conditions,
                    test: domains::ModeTest::Overlap(via),
                    span,
                    message,
                    secondary,
                    help,
                });
                return;
            }
        };
        if conditions.is_empty() {
            let mut diag = Diagnostic::error(code, span, message);
            if let Some((sec_span, sec_msg)) = secondary
                && sec_span != span
            {
                diag = diag.with_label(sec_span, sec_msg);
            }
            if let Some(help) = help {
                diag = diag.with_help(help);
            }
            self.error_diag(diag);
        } else {
            self.capture_conflicts.push(CaptureConflict {
                conditions,
                code,
                span,
                message,
                secondary,
                help,
            });
        }
    }

    fn seed(&mut self, ctx: &Context, obligation: Obligation) {
        if ctx.reachable && !ctx.probing_defer {
            self.rules.push(Rule {
                premises: Vec::new(),
                conclusion: Fact {
                    owner: ctx.owner,
                    obligation,
                },
            });
        }
    }
}

fn is_assignment(token: &str) -> bool {
    matches!(token, "=" | "+=" | "-=" | "*=" | "/=" | "%=")
}

#[cfg(test)]
mod stdlib_verification_tests {
    use super::*;

    #[test]
    fn all_embedded_stdlib_modules_pass_full_type_and_access_checks() {
        let path = std::path::PathBuf::from("__stdlib_full_check__.ril");
        let id = FileId::from_path(&path);
        let source = lang_source::span::SourceFile::from_bytes(id, path, b"")
            .unwrap_or_else(|e| panic!("source failed: {e}"));
        let tokens = lang_syntax::lexer::lex(&source).unwrap_or_else(|e| panic!("lex failed: {e}"));
        let ast =
            lang_syntax::parser::parse(&source, &tokens, lang_syntax::parser::FileKind::Module)
                .unwrap_or_else(|e| panic!("parse failed: {e}"));
        let file = lang_hir::File::new(source, lang_syntax::parser::FileKind::Module, ast, tokens);
        lang_ty::prepare_full_stdlib(lang_source::target::CompileTarget::Native)
            .unwrap_or_else(|e| panic!("stdlib expansion failed: {e:?}"));
        let hir =
            lang_ty::lower(vec![file], id).unwrap_or_else(|e| panic!("hir lower failed: {e:?}"));
        let typed = lang_ty::check_full_stdlib(hir, None)
            .unwrap_or_else(|e| panic!("stdlib typecheck failed: {e:?}"));
        let (_analysis, diags) = analyze_with_mode_impl(
            &typed,
            &crate::ImportedAccess::default(),
            crate::AnalysisMode::Check,
            false,
        );
        assert!(diags.is_empty(), "stdlib access check failed: {diags:?}");
    }

    #[test]
    fn pruning_never_skips_modified_on_disk_stdlib_file() {
        let path = std::path::PathBuf::from("std/math.ril");
        let id = FileId::from_path(&path);
        let mut broken = lang_hir::stdlib_source("math")
            .expect("embedded std/math")
            .to_owned();
        broken.push_str("\npub fn broken_probe() -> int { \"not_an_int\" }\n");
        let source = lang_source::span::SourceFile::from_bytes(id, path, broken.as_bytes())
            .unwrap_or_else(|e| panic!("source failed: {e}"));
        let tokens = lang_syntax::lexer::lex(&source).unwrap_or_else(|e| panic!("lex failed: {e}"));
        let ast =
            lang_syntax::parser::parse(&source, &tokens, lang_syntax::parser::FileKind::Module)
                .unwrap_or_else(|e| panic!("parse failed: {e}"));
        let file = lang_hir::File::new(source, lang_syntax::parser::FileKind::Module, ast, tokens);
        let hir =
            lang_ty::lower(vec![file], id).unwrap_or_else(|e| panic!("hir lower failed: {e:?}"));
        assert!(
            !hir.is_embedded_stdlib_file(id),
            "on-disk std/math.ril must not be treated as embedded"
        );
        let Err(err) = lang_ty::check(hir, None) else {
            panic!("pruned typecheck must still catch errors in on-disk stdlib files");
        };
        assert!(
            err.iter().any(|d| d.code == Some(Code::E0301)),
            "expected E0301 in modified std/math.ril, got {err:?}"
        );
    }

    fn check_module_access(src: &str) -> Vec<Diagnostic> {
        let path = std::path::PathBuf::from("pkg/step2_test.ril");
        let id = FileId::from_path(&path);
        let source = lang_source::span::SourceFile::from_bytes(id, path, src.as_bytes())
            .unwrap_or_else(|e| panic!("source failed: {e}"));
        let tokens = lang_syntax::lexer::lex(&source).unwrap_or_else(|e| panic!("lex failed: {e}"));
        let ast =
            lang_syntax::parser::parse(&source, &tokens, lang_syntax::parser::FileKind::Module)
                .unwrap_or_else(|e| panic!("parse failed: {e}"));
        let file = lang_hir::File::new(source, lang_syntax::parser::FileKind::Module, ast, tokens);
        let hir =
            lang_ty::lower(vec![file], id).unwrap_or_else(|e| panic!("hir lower failed: {e:?}"));
        let typed = match lang_ty::check(hir, None) {
            Ok(t) => t,
            Err(ds) => return ds,
        };
        analyze_with_mode_impl(
            &typed,
            &crate::ImportedAccess::default(),
            crate::AnalysisMode::Check,
            true,
        )
        .1
    }

    #[test]
    fn e0510_and_e0529_name_exact_up_captures_and_modes() {
        let missing = check_module_access(
            "pub fn f() -> int {\n\
             \x20   let mut state = .{ var n: 0 }\n\
             \x20   var pos = 0\n\
             \x20   step()\n\
             \x20   state.n + pos\n\
             where\n\
             \x20   fn step() -> () {\n\
             \x20       state.n += 1\n\
             \x20       pos += 1\n\
             \x20   }\n\
             }\n",
        );
        assert!(
            missing.iter().any(|d| d.code == Some(Code::E0510)
                && d.message.contains("missing &up(mut state, var pos)")),
            "expected named missing &up diagnostic, got {missing:?}"
        );

        let unused = check_module_access(
            "pub fn f() -> int {\n\
             \x20   let mut state = .{ var n: 0 }\n\
             \x20   noop()\n\
             \x20   state.n\n\
             where\n\
             \x20   mut fn noop() &up(mut state) -> () { () }\n\
             }\n",
        );
        assert!(
            unused
                .iter()
                .any(|d| d.code == Some(Code::E0529)
                    && d.message.contains("unused &up(mut state)")),
            "expected named unused &up diagnostic, got {unused:?}"
        );
    }

    #[test]
    fn exit_promotion_forwards_through_if_match_and_rejects_later_sibling_mutation() {
        let ok_if = check_module_access(
            "pub fn build(flag: bool) -> new !<[]int, str> {\n\
             \x20   let mut out: []int = []\n\
             \x20   Array::push(mut out, 1)\n\
             \x20   if flag {\n\
             \x20       Ok(out)\n\
             \x20   } else {\n\
             \x20       Err(\"nope\")\n\
             \x20   }\n\
             }\n",
        );
        assert!(
            ok_if.is_empty(),
            "exit promotion through if/Ok should succeed, got {ok_if:?}"
        );

        let unsound_sibling = check_module_access(
            "pub type nom NonEmptyArr([]int) |> NonEmpty\n\
             pub fn bad() -> (NonEmptyArr, int) {\n\
             \x20   let mut out: []int = [1]\n\
             \x20   (NonEmptyArr::(out), { let _ = Array::pop(mut out); 0 })\n\
             }\n",
        );
        assert!(
            unsound_sibling.iter().any(|d| d.code == Some(Code::E0510)),
            "expected E0510 on post-promotion sibling mutation, got {unsound_sibling:?}"
        );
    }

    #[test]
    fn syntactic_nonneg_retention_in_recur_and_confined_var() {
        let ok = check_module_access(
            "pub fn sum_indices(xs: []int) -> int |> Nat {\n\
             \x20   var count = 0\n\
             \x20   let n = len(xs)\n\
             \x20   loop 0 as i {\n\
             \x20       if i < n {\n\
             \x20           let _ = xs[i]\n\
             \x20           count += 1\n\
             \x20           recur(i + 1)\n\
             \x20       }\n\
             \x20   }\n\
             \x20   count\n\
             }\n",
        );
        assert!(
            ok.is_empty(),
            "monotonic recur slot and confined var += 1 should retain Nat, got {ok:?}"
        );
    }

    #[test]
    fn handler_hold_overlap_emits_secondary_label_and_help() {
        let diags = check_module_access(
            "eff Ledger {\n\
             \x20   fn record(delta: int) -> ()\n\
             \x20   fn total() -> int\n\
             }\n\
             pub fn bad() -> int {\n\
             \x20   let mut state = .{ var total: 0 }\n\
             \x20   with {\n\
             \x20       Ledger::record = \\d -> { state.total += d }\n\
             \x20       Ledger::total = \\-> state.total\n\
             \x20   }\n\
             \x20   Ledger::record(1)\n\
             \x20   Ledger::total()\n\
             }\n",
        );
        let overlap = diags
            .iter()
            .find(|d| {
                matches!(d.code, Some(Code::E0523 | Code::E0524))
                    && d.message
                        .contains("handler overlaps an active lexical handler hold")
            })
            .unwrap_or_else(|| panic!("expected E0523/E0524 overlap diagnostic, got {diags:?}"));
        assert!(
            overlap
                .labels()
                .iter()
                .any(|l| l.message.contains("earlier handler hold starts here")),
            "expected earlier hold secondary label, got {overlap:?}"
        );
        assert!(
            overlap
                .help()
                .iter()
                .any(|h| h.contains("^mut") && h.contains("with Eff =")),
            "expected actionable ^mut / record-with help text, got {overlap:?}"
        );
    }

    #[test]
    fn known_factory_record_fields_propagate_real_divergence_and_clear_total_methods() {
        let src = "type State = .{ var n: int }\n\
             type Handle = .{\n\
             \x20   ref read: fn() &up(ref) -> int,\n\
             \x20   ^mut bump: fn(int) &up -> (),\n\
             \x20   ^mut spin: fn() &up -> int,\n\
             }\n\
             fn make_handle() &env -> new Handle {\n\
             \x20   let mut st = State.{ var n: 1 }\n\
             \x20   Handle.{ ref read, ^mut bump, ^mut spin }\n\
             where\n\
             \x20   ref fn read() &up(ref st) -> int { st.n }\n\
             \x20   mut fn bump(d: int) &up(mut st) -> () { st.n += d }\n\
             \x20   mut fn spin() &up(mut st) -> int {\n\
             \x20       st.n += 1\n\
             \x20       loop @diverge st.n as k {\n\
             \x20           if k == 0 { 0 } else { recur(k + 1) }\n\
             \x20       }\n\
             \x20   }\n\
             }\n\
             pub fn caller_total() -> int {\n\
             \x20   let mut h = make_handle()\n\
             \x20   h.bump(1)\n\
             \x20   h.read()\n\
             }\n\
             pub fn caller_diverges() -> int {\n\
             \x20   let mut h = make_handle()\n\
             \x20   h.spin()\n\
             }\n";
        let path = std::path::PathBuf::from("__factory_behavior_test__.ril");
        let id = FileId::from_path(&path);
        let source = lang_source::span::SourceFile::from_bytes(id, path, src.as_bytes())
            .unwrap_or_else(|e| panic!("source failed: {e}"));
        let tokens = lang_syntax::lexer::lex(&source).unwrap_or_else(|e| panic!("lex failed: {e}"));
        let ast =
            lang_syntax::parser::parse(&source, &tokens, lang_syntax::parser::FileKind::Module)
                .unwrap_or_else(|e| panic!("parse failed: {e}"));
        let file = lang_hir::File::new(source, lang_syntax::parser::FileKind::Module, ast, tokens);
        let hir =
            lang_ty::lower(vec![file], id).unwrap_or_else(|e| panic!("hir lower failed: {e:?}"));
        let typed = lang_ty::check(hir, None).unwrap_or_else(|e| panic!("typecheck failed: {e:?}"));
        let (analysis, diags) = analyze_with_mode_impl(
            &typed,
            &crate::ImportedAccess::default(),
            crate::AnalysisMode::Check,
            true,
        );
        assert!(
            diags.is_empty(),
            "expected clean access check, got {diags:?}"
        );
        let find_summary = |name: &str| {
            let (def_id, _) = typed
                .hir
                .definitions()
                .find(|(_, d)| d.name.value == name && d.name.span.file == id)
                .unwrap_or_else(|| panic!("missing def {name}"));
            analysis
                .behavior
                .summaries
                .get(&def_id)
                .unwrap_or_else(|| panic!("missing summary for {name}"))
        };
        let total = find_summary("caller_total");
        assert!(
            !total.may_diverge && !total.may_panic && !total.may_abort,
            "total factory method call should be total & pure, got {total:?}"
        );
        let div = find_summary("caller_diverges");
        assert!(
            div.may_diverge,
            "diverging factory method call must still propagate may_diverge, got {div:?}"
        );
        let factory = find_summary("make_handle");
        assert_eq!(
            factory.returned_fields.get("read").map(|f| f.may_diverge),
            Some(false)
        );
        assert_eq!(
            factory.returned_fields.get("spin").map(|f| f.may_diverge),
            Some(true)
        );
    }

    #[test]
    fn inline_closure_factory_fields_track_termination_and_guard_hof_callbacks() {
        let src = "type State = .{ var n: int }\n\
             type Handle = .{\n\
             \x20   ref read: fn() &up(ref) -> int,\n\
             \x20   ^mut bump: fn(d: int) &up -> (),\n\
             \x20   ^mut spin: fn() &up -> int,\n\
             \x20   apply: fn(cb: fn() -> int) -> int,\n\
             }\n\
             fn make_handle() &env -> new Handle {\n\
             \x20   let mut st = State.{ var n: 1 }\n\
             \x20   Handle.{\n\
             \x20       ref read: \\-> st.n,\n\
             \x20       ^mut bump: \\d -> st.n += d,\n\
             \x20       ^mut spin: \\-> {\n\
             \x20           st.n += 1\n\
             \x20           loop @diverge st.n as k {\n\
             \x20               if k == 0 { 0 } else { recur(k + 1) }\n\
             \x20           }\n\
             \x20       },\n\
             \x20       apply: \\cb -> cb(),\n\
             \x20   }\n\
             }\n\
             pub fn caller_total() -> int {\n\
             \x20   let mut h = make_handle()\n\
             \x20   h.bump(1)\n\
             \x20   h.read()\n\
             }\n\
             pub fn caller_diverges() -> int {\n\
             \x20   let mut h = make_handle()\n\
             \x20   h.spin()\n\
             }\n\
             pub fn caller_hof() -> int {\n\
             \x20   let mut h = make_handle()\n\
             \x20   h.bump(0)\n\
             \x20   h.apply(\\-> 7)\n\
             }\n";
        let path = std::path::PathBuf::from("__inline_closure_factory_test__.ril");
        let id = FileId::from_path(&path);
        let source = lang_source::span::SourceFile::from_bytes(id, path, src.as_bytes())
            .unwrap_or_else(|e| panic!("source failed: {e}"));
        let tokens = lang_syntax::lexer::lex(&source).unwrap_or_else(|e| panic!("lex failed: {e}"));
        let ast =
            lang_syntax::parser::parse(&source, &tokens, lang_syntax::parser::FileKind::Module)
                .unwrap_or_else(|e| panic!("parse failed: {e}"));
        let file = lang_hir::File::new(source, lang_syntax::parser::FileKind::Module, ast, tokens);
        let hir =
            lang_ty::lower(vec![file], id).unwrap_or_else(|e| panic!("hir lower failed: {e:?}"));
        let typed = lang_ty::check(hir, None).unwrap_or_else(|e| panic!("typecheck failed: {e:?}"));
        let (analysis, diags) = analyze_with_mode_impl(
            &typed,
            &crate::ImportedAccess::default(),
            crate::AnalysisMode::Check,
            true,
        );
        assert!(
            diags.is_empty(),
            "expected clean access check, got {diags:?}"
        );
        let find_summary = |name: &str| {
            let (def_id, _) = typed
                .hir
                .definitions()
                .find(|(_, d)| d.name.value == name && d.name.span.file == id)
                .unwrap_or_else(|| panic!("missing def {name}"));
            analysis
                .behavior
                .summaries
                .get(&def_id)
                .unwrap_or_else(|| panic!("missing summary for {name}"))
        };
        let total = find_summary("caller_total");
        assert!(
            !total.may_diverge && !total.may_panic && !total.may_abort,
            "total inline closure factory methods should be total & pure, got {total:?}"
        );
        let div = find_summary("caller_diverges");
        assert!(
            div.may_diverge,
            "diverging inline closure factory method must propagate may_diverge, got {div:?}"
        );
        let hof = find_summary("caller_hof");
        assert!(
            hof.may_diverge,
            "callback-taking inline closure field must remain conservative, got {hof:?}"
        );
        let factory = find_summary("make_handle");
        assert_eq!(
            factory.returned_fields.get("read").map(|f| f.may_diverge),
            Some(false)
        );
        assert_eq!(
            factory.returned_fields.get("bump").map(|f| f.may_diverge),
            Some(false)
        );
        assert_eq!(
            factory.returned_fields.get("spin").map(|f| f.may_diverge),
            Some(true)
        );
        assert!(
            !factory.returned_fields.contains_key("apply"),
            "callback-taking inline closure must not be exported in returned_fields"
        );
    }
}
