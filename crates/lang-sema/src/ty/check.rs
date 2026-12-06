mod decls;

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, Program, Resolution, ScopeId};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Ast, Mode, Name, StmtKind, Storage};

use super::narrowing::Refinements;
use super::{
    Adt, AdtKind, Callable, GenericValue, Member, MemberMode, Parameter, Ty, TypedProgram, Value,
};

pub(super) const DEFAULT_BUDGET: u64 = 10_000;

pub(super) fn check(hir: Program, budget: Option<u64>) -> Result<TypedProgram, Vec<Diagnostic>> {
    let (program, diagnostics) = check_impl(hir, budget, false, true);
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

#[cfg(test)]
pub(crate) fn check_full_stdlib(
    hir: Program,
    budget: Option<u64>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    let (program, diagnostics) = check_impl(hir, budget, false, false);
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

pub(super) fn check_partial(hir: Program, budget: Option<u64>) -> (TypedProgram, Vec<Diagnostic>) {
    check_impl(hir, budget, true, true)
}

fn check_impl(
    hir: Program,
    budget: Option<u64>,
    partial: bool,
    prune_unreachable_stdlib: bool,
) -> (TypedProgram, Vec<Diagnostic>) {
    let reachable_stdlib = prune_unreachable_stdlib.then(|| hir.reachable_stdlib_defs());
    let mut ck = Checker::new(&hir, budget);
    for (id, def) in hir.definitions() {
        if def.kind == DefinitionKind::Function && def.stmt.is_some() {
            ck.declare_function(id);
        }
    }
    for file in hir.files() {
        let is_pruned_stdlib = reachable_stdlib.is_some() && hir.is_embedded_stdlib_file(file.id);
        let scope = hir.module_scope(file.id);
        let mut env = Env::new(file.id, scope);
        for &item in &file.ast.items {
            if is_pruned_stdlib
                && let syntax::StmtKind::Function(fun) = &file.ast.stmt(item).value.kind
                && fun.body.is_some()
                && let Some(fn_id) = hir.resolve(fun.name.span).and_then(Resolution::definition)
                && reachable_stdlib
                    .as_ref()
                    .is_some_and(|set| !set.contains(&fn_id))
            {
                ck.collect_export_proofs(file.id, fn_id, fun);
                continue;
            }
            ck.statement(&mut env, item, false);
        }
    }
    for (env, ty, span) in std::mem::take(&mut ck.pending_clone_checks) {
        ck.check_clone(&env, &ty, span, false);
    }
    ck.check_resource_privacy();
    let mut diagnostics = std::mem::take(&mut ck.diagnostics);
    if !partial && !diagnostics.is_empty() {
        return (
            TypedProgram {
                hir,
                types: HashMap::new(),
                type_arguments: HashMap::new(),
                bindings: HashMap::new(),
                callables: BTreeMap::new(),
                imported_functions: BTreeMap::new(),
                imported_behaviors: BTreeMap::new(),
                imported_must_consume: HashSet::new(),
                imported_must_consume_params: HashMap::new(),
                narrow_drops: Vec::new(),
                static_values: HashMap::new(),
                meta_calls: HashMap::new(),
                static_folds: HashMap::new(),
                static_conditions: HashMap::new(),
                static_matches: HashMap::new(),
                static_mapped: HashMap::new(),
                concrete_mapped: HashMap::new(),
                static_dynamic_members: HashMap::new(),
                concrete_dynamic_tags: HashMap::new(),
                concrete_dynamic_targets: HashMap::new(),
                static_generic_wraps: HashMap::new(),
                static_sum_dispatches: HashMap::new(),
                concrete_sum_dispatches: HashMap::new(),
                meta_if_decisions: HashMap::new(),
                meta_match_decisions: HashMap::new(),
                unreachable_match_arms: Vec::new(),
                static_generic_arguments: HashMap::new(),
                static_budget: 0,
                meta_parameters: HashSet::new(),
                inspection_scopes: HashMap::new(),
                narrowings: HashMap::new(),
                proved_ops: HashSet::new(),
                proved_small_shifts: HashSet::new(),
                proved_checked_ops: HashSet::new(),
                proved_conditions: HashMap::new(),
                proved_terminating_loops: HashSet::new(),
                zero_jump_loops: HashSet::new(),
                recur_varying_outer: HashMap::new(),
                drained_containers: HashMap::new(),
                proved_terminating_fns: HashSet::new(),
                navigation_values: HashMap::new(),
                propagation_inputs: HashMap::new(),
                nominal_layouts: HashMap::new(),
                sum_variant_payloads: HashMap::new(),
                sum_must_consume: HashSet::new(),
                record_adts: HashSet::new(),
                effect_instances: BTreeMap::new(),
                operation_effects: HashMap::new(),
                operation_instances: HashMap::new(),
                effect_applications: HashMap::new(),
                effect_var_applications: HashMap::new(),
                subset_tags: HashMap::new(),
                subset_types: HashMap::new(),
                tuple_payloads: HashMap::new(),
                receptions: HashMap::new(),
                exported_param_proofs: BTreeMap::new(),
                exported_return_proofs: BTreeMap::new(),
                exported_type_invariants: BTreeMap::new(),
                boxed_var_captures: std::collections::BTreeSet::new(),
            },
            diagnostics,
        );
    }
    let types = std::mem::take(&mut ck.types)
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let subset_types = std::mem::take(&mut ck.subset_types)
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let bindings = std::mem::take(&mut ck.bindings)
        .into_iter()
        .map(|(id, ty)| (id, ck.finalize(&ty)))
        .collect();
    let navigation_values = std::mem::take(&mut ck.navigation_values)
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let propagation_inputs = std::mem::take(&mut ck.propagation_inputs)
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let nominal_layouts = std::mem::take(&mut ck.nominal_layouts)
        .into_iter()
        .map(|(id, ty)| (id, ck.finalize(&ty)))
        .collect();
    let sum_variant_payloads = std::mem::take(&mut ck.sum_variant_payloads)
        .into_iter()
        .map(|(id, variants)| {
            (
                id,
                variants
                    .into_iter()
                    .map(|(name, tys)| (name, tys.into_iter().map(|ty| ck.finalize(&ty)).collect()))
                    .collect(),
            )
        })
        .collect();
    let static_generic_arguments = std::mem::take(&mut ck.generic_arguments)
        .into_iter()
        .map(|(span, arguments)| {
            let arguments: HashMap<_, _> = arguments
                .into_iter()
                .map(|(id, arg)| {
                    (
                        id,
                        match arg {
                            GenericValue::Type(ty) => GenericValue::Type(ck.finalize(&ty)),
                            GenericValue::Effects(row) => {
                                GenericValue::Effects(ck.normalize_effect_row(&row))
                            }
                            value => value,
                        },
                    )
                })
                .collect();
            (span, arguments)
        })
        .collect::<HashMap<_, _>>();
    let type_arguments = static_generic_arguments
        .iter()
        .map(|(&span, args)| {
            let args = args
                .iter()
                .filter_map(|(&id, value)| match value {
                    GenericValue::Type(ty) => Some((id, ty.clone())),
                    _ => None,
                })
                .collect();
            (span, args)
        })
        .collect();
    let Checker {
        callables,
        sum_must_consume,
        static_values,
        meta_calls,
        static_folds,
        static_conditions,
        static_matches,
        static_mapped,
        concrete_mapped,
        static_dynamic_members,
        concrete_dynamic_tags,
        concrete_dynamic_targets,
        static_generic_wraps,
        static_sum_dispatches,
        concrete_sum_dispatches,
        meta_if_decisions,
        meta_match_decisions,
        unreachable_match_arms,
        budget: static_budget,
        meta_parameters,
        inspection_scopes,
        narrowings,
        proved_ops,
        proved_small_shifts,
        proved_checked_ops,
        proved_conditions,
        proved_terminating_loops,
        zero_jump_loops,
        recur_varying_outer,
        drained_containers,
        proved_terminating_fns,
        effect_instances,
        operation_effects,
        operation_instances,
        effect_applications,
        effect_var_applications,
        subset_tags,
        tuple_payloads,
        receptions,
        record_adts,
        narrow_drops,
        exported_param_proofs,
        exported_return_proofs,
        exported_type_invariants,
        ..
    } = ck;
    let mut program = TypedProgram {
        hir,
        types,
        type_arguments,
        bindings,
        callables,
        imported_functions: BTreeMap::new(),
        imported_behaviors: BTreeMap::new(),
        imported_must_consume: HashSet::new(),
        imported_must_consume_params: HashMap::new(),
        sum_must_consume,
        narrow_drops,
        static_values,
        meta_calls,
        static_folds,
        static_conditions,
        static_matches,
        static_mapped,
        concrete_mapped,
        static_dynamic_members,
        concrete_dynamic_tags,
        concrete_dynamic_targets,
        static_generic_wraps,
        static_sum_dispatches,
        concrete_sum_dispatches,
        meta_if_decisions,
        meta_match_decisions,
        unreachable_match_arms,
        static_generic_arguments,
        static_budget,
        meta_parameters,
        inspection_scopes,
        narrowings,
        proved_ops,
        proved_small_shifts,
        proved_checked_ops,
        proved_conditions,
        proved_terminating_loops,
        zero_jump_loops,
        recur_varying_outer,
        drained_containers,
        proved_terminating_fns,
        navigation_values,
        propagation_inputs,
        nominal_layouts,
        sum_variant_payloads,
        record_adts,
        effect_instances,
        operation_effects,
        operation_instances,
        effect_applications,
        effect_var_applications,
        subset_tags,
        subset_types,
        tuple_payloads,
        receptions,
        exported_param_proofs,
        exported_return_proofs,
        exported_type_invariants,
        boxed_var_captures: std::collections::BTreeSet::new(),
    };
    if let Err(spec_diags) = program.validate_specializations() {
        diagnostics.extend(spec_diags);
    }
    if !partial && !diagnostics.is_empty() {
        return (program, diagnostics);
    }
    program.boxed_var_captures = super::captures::collect_boxed_var_captures(&program.hir);
    (program, diagnostics)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Phase {
    Runtime,
    MetaValue,
    TypeEval,
}

#[derive(Clone)]
pub(super) struct PendingClosureParamProof {
    pub(super) cb_param_idx: usize,
    pub(super) tf_id: DefinitionId,
    pub(super) extra: Vec<Option<super::ProofAstArg>>,
    pub(super) def_file: FileId,
    pub(super) formal_to_caller: HashMap<DefinitionId, syntax::ExprId>,
}

#[derive(Clone)]
pub(super) struct PendingHandlerProofs {
    pub(super) op_id: DefinitionId,
    pub(super) op_file: FileId,
    pub(super) is_ctl: bool,
}

#[derive(Clone)]
pub(super) struct CtlResumeProof {
    pub(super) op_id: DefinitionId,
    pub(super) op_file: FileId,
    pub(super) formal_to_local: HashMap<DefinitionId, DefinitionId>,
}

#[derive(Clone)]
pub(super) struct RecurRangeSlot {
    pub(super) inclusive: bool,
    pub(super) single_cursor: bool,
    pub(super) lo_def: Option<DefinitionId>,
    pub(super) lo_name: Option<String>,
    pub(super) hi_def: Option<DefinitionId>,
    pub(super) hi_name: Option<String>,
    pub(super) init_lo: super::dbm::Atom,
    pub(super) init_hi: super::dbm::Atom,
}

#[derive(Clone)]
pub(super) struct RecurSlot {
    pub(super) is_range: Option<RecurRangeSlot>,
    pub(super) ty: Ty,
    pub(super) simple_def: Option<DefinitionId>,
    pub(super) simple_name: Option<String>,
    pub(super) acyclic_structural: bool,
}

#[derive(Clone)]
pub(super) struct RecurFrame {
    pub(super) slots: Vec<RecurSlot>,
    pub(super) invariants: Vec<syntax::WhereProof>,
    pub(super) loop_span: Span,
    pub(super) varying_outer: HashSet<DefinitionId>,
    pub(super) all_state_defs: Vec<DefinitionId>,
    pub(super) tracked_containers: Vec<(DefinitionId, super::dbm::Atom)>,
    pub(super) entry_defer_depth: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum SctRel {
    None,
    Le,
    Lt,
}

impl SctRel {
    pub(super) fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, _) | (_, Self::None) => Self::None,
            (Self::Lt, _) | (_, Self::Lt) => Self::Lt,
            (Self::Le, Self::Le) => Self::Le,
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Lt, _) | (_, Self::Lt) => Self::Lt,
            (Self::Le, _) | (_, Self::Le) => Self::Le,
            (Self::None, Self::None) => Self::None,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) struct SctMatrix {
    pub(super) dim: usize,
    pub(super) cells: Vec<SctRel>,
}

impl SctMatrix {
    pub(super) fn new(dim: usize) -> Self {
        Self {
            dim,
            cells: vec![SctRel::None; dim * dim],
        }
    }

    pub(super) fn get(&self, row: usize, col: usize) -> SctRel {
        self.cells
            .get(row * self.dim + col)
            .copied()
            .unwrap_or(SctRel::None)
    }

    pub(super) fn set(&mut self, row: usize, col: usize, rel: SctRel) {
        if let Some(cell) = self.cells.get_mut(row * self.dim + col) {
            *cell = cell.join(rel);
        }
    }

    pub(super) fn mul(&self, other: &Self) -> Self {
        let n = self.dim;
        let mut out = Self::new(n);
        for i in 0..n {
            for k in 0..n {
                let mut acc = SctRel::None;
                for j in 0..n {
                    acc = acc.join(self.get(i, j).compose(other.get(j, k)));
                }
                out.set(i, k, acc);
            }
        }
        out
    }

    pub(super) fn has_strict_diagonal(&self) -> bool {
        (0..self.dim).any(|i| self.get(i, i) == SctRel::Lt)
    }
}

#[derive(Clone, Default)]
pub(super) struct RecurTerminationTrack {
    pub(super) jump_count: usize,
    pub(super) invalid_jump: bool,
    pub(super) matrices: Vec<SctMatrix>,
}

impl RecurTerminationTrack {
    /// Lee-Jones-Ben-Amram Size-Change Termination (SCT):
    /// Close the set of jump matrices under matrix multiplication and verify that
    /// every idempotent matrix `M` (`M * M == M`) has a strict decrease on its diagonal.
    pub(super) fn is_terminating(&self) -> bool {
        if self.invalid_jump {
            return false;
        }
        if self.jump_count == 0 {
            return true;
        }
        let Some(first) = self.matrices.first() else {
            return false;
        };
        if first.dim == 0 {
            return false;
        }
        let mut closure: std::collections::BTreeSet<SctMatrix> =
            self.matrices.iter().cloned().collect();
        let mut worklist: Vec<SctMatrix> = closure.iter().cloned().collect();
        let base: Vec<SctMatrix> = worklist.clone();
        const MAX_CLOSURE: usize = 256;
        while let Some(cur) = worklist.pop() {
            for b in &base {
                let prod = cur.mul(b);
                if closure.insert(prod.clone()) {
                    if closure.len() > MAX_CLOSURE {
                        return false;
                    }
                    worklist.push(prod);
                }
            }
        }
        closure
            .iter()
            .all(|m| m.mul(m) != *m || m.has_strict_diagonal())
    }
}

#[derive(Clone)]
pub(super) struct Env {
    pub(super) file: FileId,
    pub(super) scope: ScopeId,
    pub(super) caller_scope: Option<ScopeId>,
    pub(super) error_span: Option<Span>,
    pub(super) phase: Phase,
    pub(super) generics: HashMap<DefinitionId, GenericValue>,
    pub(super) domains: HashMap<DefinitionId, Vec<Ty>>,
    pub(super) dependent_bounds: Vec<(DefinitionId, Vec<syntax::TypeId>)>,
    pub(super) meta_keys: HashMap<DefinitionId, Ty>,
    pub(super) expected_return: Option<Ty>,
    pub(super) inferred_return: Option<usize>,
    pub(super) return_scope: Option<Span>,
    pub(super) return_proofs: Vec<syntax::Path>,
    pub(super) exit_where_proofs: Vec<syntax::RefinementPred>,
    pub(super) pending_closure_param_proofs: Vec<PendingClosureParamProof>,
    pub(super) pending_handler_proofs: Option<PendingHandlerProofs>,
    pub(super) active_handler_return_proofs: Option<CtlResumeProof>,
    pub(super) ctl_resume_proofs: HashMap<DefinitionId, CtlResumeProof>,
    pub(super) callback_param_sigs: HashMap<DefinitionId, (FileId, syntax::Signature)>,
    pub(super) checking_fn_tail: bool,
    pub(super) active_defers: Vec<syntax::ExprId>,
    pub(super) shadow: bool,
    pub(super) effects_seen: HashSet<String>,
    pub(super) effect_vars_seen: HashSet<DefinitionId>,
    pub(super) open_effects_seen: bool,
    pub(super) direct_open_effects_seen: bool,
    pub(super) refinements: Refinements,
    pub(super) unrefined: Option<Span>,
    pub(super) nominal_fields: Option<Span>,
    pub(super) map_store: Option<Span>,
    pub(super) checking_type_template: bool,
    pub(super) allow_open_record: bool,
    pub(super) allow_domain: bool,
    pub(super) mode_scope: Option<bool>,
    pub(super) staging_owner: Option<Span>,
    pub(super) staging_gates: Vec<super::staging::StaticGate>,
    pub(super) require_concrete_types: bool,
    pub(super) static_boundary: Option<Span>,
    pub(super) recur_frame: Option<RecurFrame>,
    /// Maps a local destructured from a plain immutable parent (`sub -> parent`) for GC-safe structural SCT.
    pub(super) structural_parents: HashMap<DefinitionId, DefinitionId>,
    /// Maps a generic type parameter refined via `<_::(let Inner)>` to its inner representation type.
    /// Boxed to keep `Env` stack frames small during recursive static evaluation.
    #[allow(clippy::box_collection)]
    pub(super) nominal_inner: Option<Box<HashMap<DefinitionId, Ty>>>,
}

impl Env {
    pub(super) fn merge_effects_from(&mut self, other: &Self) {
        self.effects_seen.extend(other.effects_seen.iter().cloned());
        self.effect_vars_seen
            .extend(other.effect_vars_seen.iter().copied());
        self.open_effects_seen |= other.open_effects_seen;
        self.direct_open_effects_seen |= other.direct_open_effects_seen;
    }

    pub(super) fn clear_effects_seen(&mut self) {
        self.effects_seen.clear();
        self.effect_vars_seen.clear();
        self.open_effects_seen = false;
        self.direct_open_effects_seen = false;
    }

    pub(super) fn has_effects_seen(&self) -> bool {
        !self.effects_seen.is_empty()
            || !self.effect_vars_seen.is_empty()
            || self.open_effects_seen
            || self.direct_open_effects_seen
    }

    pub(super) fn new(file: FileId, scope: ScopeId) -> Self {
        Self {
            file,
            scope,
            caller_scope: None,
            error_span: None,
            phase: Phase::Runtime,
            generics: HashMap::new(),
            domains: HashMap::new(),
            dependent_bounds: Vec::new(),
            meta_keys: HashMap::new(),
            expected_return: None,
            inferred_return: None,
            return_scope: None,
            return_proofs: Vec::new(),
            exit_where_proofs: Vec::new(),
            pending_closure_param_proofs: Vec::new(),
            pending_handler_proofs: None,
            active_handler_return_proofs: None,
            ctl_resume_proofs: HashMap::new(),
            callback_param_sigs: HashMap::new(),
            checking_fn_tail: false,
            active_defers: Vec::new(),
            shadow: false,
            effects_seen: HashSet::new(),
            effect_vars_seen: HashSet::new(),
            open_effects_seen: false,
            direct_open_effects_seen: false,
            refinements: Refinements::default(),
            unrefined: None,
            nominal_fields: None,
            map_store: None,
            checking_type_template: false,
            allow_open_record: false,
            allow_domain: false,
            mode_scope: Some(false),
            staging_owner: None,
            staging_gates: Vec::new(),
            require_concrete_types: false,
            static_boundary: None,
            recur_frame: None,
            structural_parents: HashMap::new(),
            nominal_inner: None,
        }
    }

    pub(super) fn effective_scope(&self) -> ScopeId {
        self.caller_scope.unwrap_or(self.scope)
    }
}

pub(super) struct Checker<'a> {
    pub(super) hir: &'a Program,
    pub(super) diagnostics: Vec<Diagnostic>,
    pub(super) types: HashMap<Span, Ty>,
    pub(super) generic_arguments: HashMap<Span, HashMap<DefinitionId, GenericValue>>,
    pub(super) bindings: HashMap<DefinitionId, Ty>,
    pub(super) callables: BTreeMap<DefinitionId, Arc<Callable>>,
    pub(super) static_values: HashMap<Span, Value>,
    pub(super) meta_calls: HashMap<Span, super::staging::MetaCall>,
    pub(super) static_folds: HashMap<Span, super::staging::StaticFold>,
    pub(super) static_conditions: HashMap<Span, super::staging::StaticCondition>,
    pub(super) static_matches: HashMap<Span, super::staging::StaticMatch>,
    pub(super) static_mapped: HashMap<Span, super::staging::StaticMapped>,
    pub(super) concrete_mapped: HashMap<Span, Vec<Value>>,
    pub(super) static_dynamic_members: HashMap<Span, super::staging::StaticDynamicMember>,
    pub(super) concrete_dynamic_tags: HashMap<Span, String>,
    pub(super) concrete_dynamic_targets: HashMap<Span, DefinitionId>,
    pub(super) static_generic_wraps: HashMap<Span, super::staging::StaticGenericWrap>,
    pub(super) static_sum_dispatches: HashMap<Span, super::staging::StaticSumDispatch>,
    pub(super) concrete_sum_dispatches: HashMap<Span, Vec<(String, usize)>>,
    pub(super) meta_if_decisions: HashMap<Span, bool>,
    pub(super) meta_match_decisions: HashMap<Span, usize>,
    pub(super) unreachable_match_arms: Vec<Span>,
    pub(super) meta_parameters: HashSet<DefinitionId>,
    pub(super) inspection_scopes: HashMap<Span, ScopeId>,
    next_infer: u32,
    substitutions: HashMap<u32, Ty>,
    pub(super) effect_infers: Vec<super::EffectRow>,
    pub(super) resolving: HashSet<DefinitionId>,
    pub(super) must_consume_active: Vec<Arc<super::Adt>>,
    checked: HashSet<DefinitionId>,
    schemes: HashSet<DefinitionId>,
    pub(super) live: HashSet<DefinitionId>,
    pub(super) confined_locals: HashSet<DefinitionId>,
    pub(super) exclusive_mut_locals: HashSet<DefinitionId>,
    pub(super) shared_live: HashSet<DefinitionId>,
    pub(super) captured_locals: HashSet<DefinitionId>,
    pub(super) implicit_exits: Vec<ImplicitExits>,
    pub(super) narrowings: HashMap<Span, usize>,
    pub(super) proved_ops: HashSet<Span>,
    pub(super) proved_small_shifts: HashSet<Span>,
    pub(super) proved_checked_ops: HashSet<Span>,
    pub(super) proved_conditions: HashMap<Span, bool>,
    pub(super) proved_terminating_loops: HashSet<Span>,
    pub(super) zero_jump_loops: HashSet<Span>,
    pub(super) recur_varying_outer: HashMap<Span, HashSet<Span>>,
    pub(super) drained_containers: HashMap<Span, Vec<Span>>,
    pub(super) proved_terminating_fns: HashSet<DefinitionId>,
    pub(super) recur_sct: HashMap<Span, RecurTerminationTrack>,
    pub(super) lowered_proof_preds:
        HashMap<DefinitionId, Result<super::proofs::LoweredTypeFn, super::proofs::LowerError>>,
    pub(super) exported_param_proofs: BTreeMap<DefinitionId, Vec<super::proofs::ExportProof>>,
    pub(super) exported_return_proofs: BTreeMap<DefinitionId, Vec<super::proofs::ExportProof>>,
    pub(super) exported_type_invariants: BTreeMap<DefinitionId, Vec<super::proofs::ExportProof>>,
    pub(super) navigation_values: HashMap<Span, Ty>,
    pub(super) propagation_inputs: HashMap<Span, Ty>,
    pub(super) nominal_layouts: HashMap<DefinitionId, Ty>,
    pub(super) sum_variant_payloads: HashMap<DefinitionId, BTreeMap<String, Vec<Ty>>>,
    pub(super) sum_must_consume: HashSet<DefinitionId>,
    pub(super) record_adts: HashSet<DefinitionId>,
    pub(super) effect_instances: BTreeMap<String, super::effects::Instance>,
    pub(super) operation_effects: HashMap<Span, String>,
    pub(super) operation_instances: HashMap<Span, super::effects::Instance>,
    pub(super) effect_applications: HashMap<Span, Vec<String>>,
    pub(super) effect_var_applications: HashMap<Span, Vec<DefinitionId>>,
    pub(super) subset_tags: HashMap<Span, Vec<String>>,
    pub(super) subset_types: HashMap<Span, Ty>,
    pub(super) tuple_payloads: HashMap<Span, usize>,
    pub(super) receptions: HashMap<Span, Vec<super::reception::Adjustment>>,
    pub(super) narrow_errors: HashMap<Span, (Code, Span)>,
    pub(super) narrow_drops: Vec<super::NarrowDrop>,
    pub(super) pending_clone_checks: Vec<(Env, Ty, Span)>,
    constants: HashSet<DefinitionId>,
    active_metadata: HashSet<Span>,
    pub(super) stack: Vec<DefinitionId>,
    pub(super) budget: u64,
}

#[derive(Default)]
pub(super) struct ImplicitExits {
    pub(super) returns: Vec<(Span, Ty)>,
    pub(super) errors: Vec<Ty>,
    pub(super) none: bool,
}

impl<'a> Checker<'a> {
    pub(super) fn new(hir: &'a Program, budget: Option<u64>) -> Self {
        Self {
            hir,
            diagnostics: Vec::new(),
            types: HashMap::new(),
            generic_arguments: HashMap::new(),
            bindings: HashMap::new(),
            callables: BTreeMap::new(),
            static_values: HashMap::new(),
            meta_calls: HashMap::new(),
            static_folds: HashMap::new(),
            static_conditions: HashMap::new(),
            static_matches: HashMap::new(),
            static_mapped: HashMap::new(),
            concrete_mapped: HashMap::new(),
            static_dynamic_members: HashMap::new(),
            concrete_dynamic_tags: HashMap::new(),
            concrete_dynamic_targets: HashMap::new(),
            static_generic_wraps: HashMap::new(),
            static_sum_dispatches: HashMap::new(),
            concrete_sum_dispatches: HashMap::new(),
            meta_if_decisions: HashMap::new(),
            meta_match_decisions: HashMap::new(),
            unreachable_match_arms: Vec::new(),
            meta_parameters: HashSet::new(),
            next_infer: 0,
            substitutions: HashMap::new(),
            effect_infers: Vec::new(),
            resolving: HashSet::new(),
            must_consume_active: Vec::new(),
            checked: HashSet::new(),
            schemes: HashSet::new(),
            live: HashSet::new(),
            confined_locals: HashSet::new(),
            exclusive_mut_locals: HashSet::new(),
            shared_live: HashSet::new(),
            captured_locals: HashSet::new(),
            implicit_exits: Vec::new(),
            inspection_scopes: HashMap::new(),
            narrowings: HashMap::new(),
            proved_ops: HashSet::new(),
            proved_small_shifts: HashSet::new(),
            proved_checked_ops: HashSet::new(),
            proved_conditions: HashMap::new(),
            proved_terminating_loops: HashSet::new(),
            zero_jump_loops: HashSet::new(),
            recur_varying_outer: HashMap::new(),
            drained_containers: HashMap::new(),
            proved_terminating_fns: HashSet::new(),
            recur_sct: HashMap::new(),
            lowered_proof_preds: HashMap::new(),
            exported_param_proofs: BTreeMap::new(),
            exported_return_proofs: BTreeMap::new(),
            exported_type_invariants: BTreeMap::new(),
            propagation_inputs: HashMap::new(),
            nominal_layouts: HashMap::new(),
            sum_variant_payloads: HashMap::new(),
            sum_must_consume: HashSet::new(),
            record_adts: HashSet::new(),
            effect_instances: BTreeMap::new(),
            operation_effects: HashMap::new(),
            operation_instances: HashMap::new(),
            effect_applications: HashMap::new(),
            effect_var_applications: HashMap::new(),
            navigation_values: HashMap::new(),
            subset_tags: HashMap::new(),
            subset_types: HashMap::new(),
            tuple_payloads: HashMap::new(),
            receptions: HashMap::new(),
            narrow_errors: HashMap::new(),
            narrow_drops: Vec::new(),
            pending_clone_checks: Vec::new(),
            constants: HashSet::new(),
            active_metadata: HashSet::new(),
            stack: Vec::new(),
            budget: budget.unwrap_or(DEFAULT_BUDGET),
        }
    }

    pub(super) fn for_static_evaluation(program: &'a TypedProgram) -> Self {
        let mut checker = Self::new(&program.hir, Some(program.static_budget));
        checker.types.clone_from(&program.types);
        checker.bindings.clone_from(&program.bindings);
        checker.callables.clone_from(&program.callables);
        checker.checked.extend(program.callables.keys().copied());
        checker.static_values.clone_from(&program.static_values);
        checker.meta_parameters.clone_from(&program.meta_parameters);
        checker
            .generic_arguments
            .clone_from(&program.static_generic_arguments);
        checker.narrowings.clone_from(&program.narrowings);
        checker
            .navigation_values
            .clone_from(&program.navigation_values);
        checker.tuple_payloads.clone_from(&program.tuple_payloads);
        checker.nominal_layouts.clone_from(&program.nominal_layouts);
        checker
            .sum_variant_payloads
            .clone_from(&program.sum_variant_payloads);
        checker.record_adts.clone_from(&program.record_adts);
        checker
    }

    pub(super) fn ast(&self, file: FileId) -> &'a Ast {
        &self.hir.file(file).ast
    }

    pub(super) fn error(&mut self, code: Code, span: Span, message: impl Into<String>) {
        self.error_diag(Diagnostic::error(code, span, message));
    }

    pub(super) fn error_diag(&mut self, diagnostic: Diagnostic) {
        if !self.diagnostics.iter().any(|existing| {
            existing.code == diagnostic.code && existing.primary == diagnostic.primary
        }) {
            self.diagnostics.push(diagnostic);
        }
    }

    pub(super) fn resolve(&self, span: Span) -> Option<DefinitionId> {
        self.hir.resolve(span).and_then(Resolution::definition)
    }

    pub(super) fn exposes_type(
        &self,
        ty: &Ty,
        mut confined: impl FnMut(DefinitionId) -> bool,
    ) -> bool {
        let mut escaped = false;
        transform(&self.normalize(ty), &mut |part| {
            if let Ty::Adt(adt) = part {
                escaped |= confined(adt.definition);
            }
            None
        });
        escaped
    }

    pub(super) fn closure_exits(&mut self, index: usize) -> &mut ImplicitExits {
        self.implicit_exits
            .get_mut(index)
            .unwrap_or_else(|| lang_source::ice!("missing inference state for the current closure"))
    }

    pub(super) fn fresh(&mut self) -> Ty {
        let id = self.next_infer;
        self.next_infer += 1;
        Ty::Infer(id)
    }

    pub(super) fn fresh_effect(&mut self) -> usize {
        let id = self.effect_infers.len();
        self.effect_infers.push(super::EffectRow::default());
        id
    }

    pub(super) fn normalize_effect_row(&self, row: &super::EffectRow) -> super::EffectRow {
        let mut out = super::EffectRow {
            concrete: row.concrete.clone(),
            vars: row.vars.clone(),
            infers: Vec::new(),
            open: row.open,
            direct_open: row.direct_open,
        };
        let mut stack = row.infers.clone();
        let mut seen = HashSet::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(bound) = self.effect_infers.get(id) {
                for eff in &bound.concrete {
                    if !out.concrete.contains(eff) {
                        out.concrete.push(eff.clone());
                    }
                }
                for &v in &bound.vars {
                    if !out.vars.contains(&v) {
                        out.vars.push(v);
                    }
                }
                for &nested in &bound.infers {
                    stack.push(nested);
                }
                out.open |= bound.open;
                out.direct_open |= bound.direct_open;
            }
        }
        out.concrete.sort();
        out.vars.sort();
        out
    }

    pub(super) fn effect_label_has_ctl(&self, effect: &str) -> bool {
        if effect == "io" {
            return false;
        }
        let def = self
            .effect_instances
            .get(effect)
            .map(|inst| inst.definition)
            .or_else(|| self.hir.effect_by_label(effect));
        def.is_some_and(|id| {
            self.hir
                .effect_operations(id)
                .any(|op| self.hir.is_ctl_operation(op))
        })
    }

    pub(super) fn normalize(&self, ty: &Ty) -> Ty {
        if let Ty::Infer(var) = ty
            && let Some(replace) = self.substitutions.get(var)
        {
            return self.normalize(replace);
        }
        transform(ty, &mut |ty| match ty {
            Ty::Infer(var) if self.substitutions.contains_key(var) => Some(self.normalize(ty)),
            _ => None,
        })
    }

    pub(super) fn finalize(&self, ty: &Ty) -> Ty {
        if let Ty::Infer(var) = ty
            && let Some(replace) = self.substitutions.get(var)
        {
            return self.finalize(replace);
        }
        transform(ty, &mut |ty| match ty {
            Ty::Infer(var) if self.substitutions.contains_key(var) => Some(self.finalize(ty)),
            Ty::Callable(call) if !call.effect_infers.is_empty() => {
                let row = self.normalize_effect_row(&super::EffectRow {
                    concrete: call.effects.clone(),
                    vars: call.effect_vars.clone(),
                    infers: call.effect_infers.clone(),
                    open: call.open_effects,
                    direct_open: call.direct_open_effects,
                });
                Some(Ty::Callable(Arc::new(Callable {
                    parameters: call
                        .parameters
                        .iter()
                        .map(|p| Parameter {
                            ty: self.finalize(&p.ty),
                            ..p.clone()
                        })
                        .collect(),
                    result: self.finalize(&call.result),
                    effects: row.concrete,
                    effect_vars: row.vars,
                    effect_infers: Vec::new(),
                    open_effects: row.open,
                    direct_open_effects: row.direct_open,
                    ..(**call).clone()
                })))
            }
            Ty::Adt(adt)
                if adt
                    .arguments
                    .iter()
                    .any(|a| matches!(a, GenericValue::Effects(r) if !r.infers.is_empty())) =>
            {
                Some(Ty::Adt(Arc::new(super::Adt {
                    arguments: adt
                        .arguments
                        .iter()
                        .map(|arg| match arg {
                            GenericValue::Type(t) => GenericValue::Type(self.finalize(t)),
                            GenericValue::Effects(r) => {
                                GenericValue::Effects(self.normalize_effect_row(r))
                            }
                            other => other.clone(),
                        })
                        .collect(),
                    ..(**adt).clone()
                })))
            }
            _ => None,
        })
    }

    pub(super) fn value_as_slot(value: &Value) -> Option<bool> {
        match value {
            Value::Tag(tag, args) if args.is_empty() => match tag.as_str() {
                "Let" => Some(false),
                "Var" => Some(true),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn value_as_access(value: &Value) -> Option<Mode> {
        match value {
            Value::Tag(tag, args) if args.is_empty() => match tag.as_str() {
                "Immut" => Some(Mode::Plain),
                "Ref" => Some(Mode::Ref),
                "Mut" => Some(Mode::Mut),
                "SharedMut" => Some(Mode::Shared),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn resolve_mode_path_value(&self, env: &Env, path: &syntax::Path) -> Option<Value> {
        let id = self.resolve(path.span)?;
        if let Some(GenericValue::Data(val)) = env.generics.get(&id) {
            return Some(val.clone());
        }
        let def = self.hir.definition(id);
        if let lang_hir::DefinitionKind::Variant(parent) = def.kind
            && matches!(
                self.hir.std_type(parent),
                Some(lang_hir::StdType::Slot | lang_hir::StdType::Access)
            )
        {
            return Some(Value::Tag(def.name.value.clone(), Vec::new()));
        }
        None
    }

    pub(super) fn member_mode(&mut self, env: &Env, storage: &Storage) -> MemberMode {
        let mut variable = storage.variable;
        let mut mode = storage.mode;
        if let Some(path) = &storage.slot_path
            && let Some(val) = self.resolve_mode_path_value(env, path)
            && let Some(is_var) = Self::value_as_slot(&val)
        {
            variable = is_var;
        }
        if let Some(expr) = storage.slot_expr {
            let mut meta_env = env.clone();
            meta_env.phase = Phase::MetaValue;
            if let Some(val) = self.eval_root(&meta_env, expr, false)
                && let Some(is_var) = Self::value_as_slot(&val)
            {
                variable = is_var;
            }
        }
        if let Some(path) = &storage.mode_path
            && let Some(val) = self.resolve_mode_path_value(env, path)
        {
            if let Some(is_var) = Self::value_as_slot(&val) {
                variable = is_var;
            } else if let Some(acc) = Self::value_as_access(&val) {
                mode = acc;
            }
        }
        if let Some(expr) = storage.access_expr {
            let mut meta_env = env.clone();
            meta_env.phase = Phase::MetaValue;
            if let Some(val) = self.eval_root(&meta_env, expr, false) {
                if storage.slot_expr.is_none()
                    && storage.slot_path.is_none()
                    && !storage.variable
                    && let Some(is_var) = Self::value_as_slot(&val)
                {
                    variable = is_var;
                } else if let Some(acc) = Self::value_as_access(&val) {
                    mode = acc;
                }
            }
        }
        MemberMode { variable, mode }
    }

    pub(super) fn is_shared_object_ty(&mut self, env: &Env, ty: &Ty) -> Option<bool> {
        let target = self.normalize(ty);
        match &target {
            Ty::Literal(_) => Some(false),
            Ty::Refined(base, _) => self.is_shared_object_ty(env, base),
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => None,
            Ty::Record(..) | Ty::Tuple(_) | Ty::Array(_) | Ty::Map(..) => Some(true),
            Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Never
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::Draft(_)
            | Ty::TypeValue(_)
            | Ty::Domain(_) => Some(false),
            Ty::Adt(adt) => match adt.kind {
                super::AdtKind::Sum | super::AdtKind::OpaqueSum => Some(true),
                super::AdtKind::Nominal | super::AdtKind::Opaque => {
                    let underlying = self.unwrap_wrapper(env, &target);
                    match &underlying {
                        Ty::Literal(_) => Some(false),
                        Ty::Refined(base, _) => self.is_shared_object_ty(env, base),
                        Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => None,
                        Ty::Record(..) | Ty::Tuple(_) | Ty::Array(_) | Ty::Map(..) => Some(true),
                        Ty::Adt(inner)
                            if matches!(
                                inner.kind,
                                super::AdtKind::Sum | super::AdtKind::OpaqueSum
                            ) =>
                        {
                            Some(true)
                        }
                        _ => Some(false),
                    }
                }
            },
        }
    }

    pub(super) fn unwrap_raw_ty(&mut self, env: &Env, ty: &Ty, span: Span) -> Ty {
        let norm = self.normalize(ty);
        let is_draft = matches!(norm, Ty::Draft(_));
        let target = match &norm {
            Ty::Draft(wrapped) => wrapped.as_ref(),
            other => other,
        };
        let inner_ty = match target {
            Ty::Adt(adt)
                if adt.kind == super::AdtKind::Opaque
                    && !adt.is_transparent_in(self.hir, env.effective_scope()) =>
            {
                self.error(Code::E0308, span, "opaque representation is sealed");
                Ty::Unknown
            }
            Ty::Adt(adt)
                if matches!(adt.kind, super::AdtKind::Nominal | super::AdtKind::Opaque) =>
            {
                if self.hir.unit_constructor(adt.definition) {
                    Ty::Unit
                } else {
                    self.representation(env, adt).unwrap_or(Ty::Unknown)
                }
            }
            Ty::Unknown | Ty::Param(_) | Ty::Infer(_) => Ty::Unknown,
            _ => {
                self.error(
                    Code::E0301,
                    span,
                    "'::_' requires an accessible nominal or opaque wrapper type",
                );
                Ty::Unknown
            }
        };
        if is_draft && inner_ty != Ty::Unknown {
            Ty::Draft(Box::new(inner_ty))
        } else {
            inner_ty
        }
    }

    fn bind_variable(&mut self, id: u32, ty: &Ty) -> bool {
        let mut occurs = false;
        transform(ty, &mut |found| {
            occurs |= *found == Ty::Infer(id);
            None
        });
        if !occurs {
            self.substitutions.insert(id, ty.clone());
        }
        !occurs
    }

    pub(super) fn has_type_invariants(&self, def_id: DefinitionId) -> bool {
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let has_guards = matches!(
            &self.ast(def.name.span.file).stmt(stmt).value.kind,
            syntax::StmtKind::Type(decl) if !decl.guards.is_empty()
        );
        has_guards
            || self
                .nominal_layouts
                .get(&def_id)
                .is_some_and(|rep| matches!(self.normalize(rep), Ty::Refined(..) | Ty::Literal(_)))
    }

    pub(super) fn contains_live_member_schema_deep(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::Draft(_) => true,
            Ty::Array(m) | Ty::Map(_, m) => {
                m.mode.variable
                    || m.mode.mode != Mode::Plain
                    || self.contains_live_member_schema_deep(env, &m.ty, seen)
            }
            Ty::Tuple(ms) => ms.iter().any(|m| {
                m.mode.variable
                    || m.mode.mode != Mode::Plain
                    || self.contains_live_member_schema_deep(env, &m.ty, seen)
            }),
            Ty::Record(fields, _) => fields.values().any(|m| {
                m.mode.variable
                    || m.mode.mode != Mode::Plain
                    || self.contains_live_member_schema_deep(env, &m.ty, seen)
            }),
            Ty::Adt(adt) => {
                if !seen.insert(adt.definition) {
                    return false;
                }
                let res = adt.arguments.iter().any(|arg| match arg {
                    GenericValue::Type(t) => self.contains_live_member_schema_deep(env, t, seen),
                    _ => false,
                }) || match adt.kind {
                    AdtKind::Nominal | AdtKind::Opaque => self
                        .representation(env, &adt)
                        .is_some_and(|rep| self.contains_live_member_schema_deep(env, &rep, seen)),
                    AdtKind::Sum | AdtKind::OpaqueSum => {
                        self.sum_variants(&adt).values().flatten().any(|payload| {
                            self.contains_live_member_schema_deep(env, payload, seen)
                        })
                    }
                };
                seen.remove(&adt.definition);
                res
            }
            _ => false,
        }
    }

    /// GC-cycle-safe structural Inductive Acyclicity check (RFC §4.2):
    /// returns `true` iff `ty` has a mutation-free spine (`!var`, plain immutable members),
    /// strict positivity (no callables on the spine), and no sealed opaque boundary.
    pub(super) fn is_inductively_acyclic(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut seen = HashSet::new();
        self.is_inductively_acyclic_inner(env, ty, &mut seen)
    }

    fn is_inductively_acyclic_inner(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        let norm = self.normalize(ty);
        match norm {
            Ty::Bool
            | Ty::Int
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Unit
            | Ty::Never
            | Ty::Literal(_) => true,
            Ty::Refined(base, _) => self.is_inductively_acyclic_inner(env, &base, seen),
            Ty::Tuple(items) => items.iter().all(|m| {
                !m.mode.variable
                    && m.mode.mode == Mode::Plain
                    && self.is_inductively_acyclic_inner(env, &m.ty, seen)
            }),
            Ty::Array(item) => {
                !item.mode.variable
                    && item.mode.mode == Mode::Plain
                    && self.is_inductively_acyclic_inner(env, &item.ty, seen)
            }
            Ty::Map(k, v) => {
                !v.mode.variable
                    && v.mode.mode == Mode::Plain
                    && self.is_inductively_acyclic_inner(env, &k, seen)
                    && self.is_inductively_acyclic_inner(env, &v.ty, seen)
            }
            Ty::Record(fields, open) => {
                !open
                    && fields.values().all(|m| {
                        !m.mode.variable
                            && m.mode.mode == Mode::Plain
                            && self.is_inductively_acyclic_inner(env, &m.ty, seen)
                    })
            }
            Ty::Adt(adt) => {
                if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
                    && !adt.is_transparent_in(self.hir, env.effective_scope())
                {
                    return false;
                }
                if !seen.insert(adt.definition) {
                    // Already checking this ADT on the current positive spine.
                    return true;
                }
                let args_ok = adt.arguments.iter().all(|arg| match arg {
                    GenericValue::Type(t) => self.is_inductively_acyclic_inner(env, t, seen),
                    _ => true,
                });
                let body_ok = args_ok
                    && match adt.kind {
                        AdtKind::Nominal | AdtKind::Opaque => self
                            .representation(env, &adt)
                            .is_some_and(|rep| self.is_inductively_acyclic_inner(env, &rep, seen)),
                        AdtKind::Sum | AdtKind::OpaqueSum => {
                            let variants = self.sum_variants(&adt);
                            variants.values().flatten().all(|payload| {
                                self.is_inductively_acyclic_inner(env, payload, seen)
                            })
                        }
                    };
                seen.remove(&adt.definition);
                body_ok
            }
            Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::Draft(_)
            | Ty::Param(_)
            | Ty::Domain(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::TypeValue(_)
            | Ty::Unknown => false,
        }
    }

    pub(super) fn record_structural_subterms(
        &self,
        env: &mut Env,
        pattern: syntax::PatternId,
        scrutinee: syntax::ExprId,
    ) {
        let ast = self.ast(env.file);
        let parent_def = match &ast.expr(scrutinee).value {
            syntax::Expr::Path(p) => self.resolve(p.span),
            _ => None,
        };
        let Some(parent) = parent_def else {
            return;
        };
        if self.live.contains(&parent) {
            return;
        }
        self.collect_strict_subterm_bindings(env, pattern, parent, false);
    }

    fn collect_strict_subterm_bindings(
        &self,
        env: &mut Env,
        pattern: syntax::PatternId,
        parent: DefinitionId,
        inside_deconstruct: bool,
    ) {
        let ast = self.ast(env.file);
        match &ast.pattern(pattern).value {
            syntax::Pattern::Binding(st, name) if inside_deconstruct => {
                if !st.variable
                    && st.mode == Mode::Plain
                    && let Some(id) = self.resolve(name.span)
                {
                    env.structural_parents.insert(id, parent);
                }
            }
            syntax::Pattern::Rest(Some(name)) if inside_deconstruct => {
                if let Some(id) = self.resolve(name.span) {
                    env.structural_parents.insert(id, parent);
                }
            }
            syntax::Pattern::Constructor(_, Some(args)) | syntax::Pattern::Wrap(_, args) => {
                for &a in args {
                    self.collect_strict_subterm_bindings(env, a, parent, true);
                }
            }
            syntax::Pattern::Tuple(items)
            | syntax::Pattern::Slice {
                elements: items, ..
            } => {
                for &i in items {
                    self.collect_strict_subterm_bindings(env, i, parent, true);
                }
            }
            syntax::Pattern::Record { fields, .. } => {
                for f in fields {
                    if let Some(p) = f.pattern {
                        self.collect_strict_subterm_bindings(env, p, parent, true);
                    } else if !f.storage.variable
                        && f.storage.mode == Mode::Plain
                        && let Some(id) = self.resolve(f.name.span)
                    {
                        env.structural_parents.insert(id, parent);
                    }
                }
            }
            syntax::Pattern::Subset { binding, .. }
            | syntax::Pattern::Typed {
                pattern: binding, ..
            } => {
                self.collect_strict_subterm_bindings(env, *binding, parent, inside_deconstruct);
            }
            _ => {}
        }
    }

    pub(super) fn is_structural_subterm_of(
        &self,
        env: &Env,
        expr: syntax::ExprId,
        ancestor: DefinitionId,
    ) -> bool {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            syntax::Expr::Path(p) => {
                let Some(mut cur) = self.resolve(p.span) else {
                    return false;
                };
                let mut steps = 0usize;
                while let Some(&parent) = env.structural_parents.get(&cur) {
                    if parent == ancestor {
                        return true;
                    }
                    cur = parent;
                    steps += 1;
                    if steps > 32 {
                        break;
                    }
                }
                false
            }
            syntax::Expr::Member { base, .. } | syntax::Expr::Raw(base) => {
                if let syntax::Expr::Path(p) = &ast.expr(*base).value
                    && self.resolve(p.span) == Some(ancestor)
                {
                    return true;
                }
                self.is_structural_subterm_of(env, *base, ancestor)
            }
            _ => false,
        }
    }

    pub(super) fn fits(&mut self, env: &Env, actual: &Ty, expected: &Ty) -> bool {
        let actual = self.normalize(actual);
        let expected = self.normalize(expected);
        if actual == expected
            || matches!(actual, Ty::Unknown | Ty::Never)
            || matches!(expected, Ty::Unknown)
        {
            return true;
        }
        match (&actual, &expected) {
            (Ty::Infer(var), _) => self.bind_variable(*var, &expected),
            (_, Ty::Infer(var)) => self.bind_variable(*var, &actual),
            (Ty::Literal(a), Ty::Literal(b)) => a == b,
            (Ty::Literal(a), _) => self.fits(env, &Ty::literal_base(a), &expected),
            (_, Ty::Literal(b)) => self.fits(env, &actual, &Ty::literal_base(b)),
            (Ty::Refined(a_base, _), Ty::Refined(b_base, _)) => self.fits(env, a_base, b_base),
            (Ty::Refined(a_base, _), _) => self.fits(env, a_base, &expected),
            (_, Ty::Refined(b_base, _)) => self.fits(env, &actual, b_base),
            (Ty::Param(id), _) => env
                .generics
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| found != &actual && self.fits(env, found, &expected)),
            (_, Ty::Param(id)) => env
                .generics
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| found != &expected && self.fits(env, &actual, found)),
            (Ty::Draft(a), Ty::Draft(b)) => self.equiv(env, a, b),
            (Ty::TypeValue(Some(a)), Ty::TypeValue(Some(b))) => {
                self.equiv(env, a, b) && self.normalize(a) == self.normalize(b)
            }
            (Ty::TypeValue(Some(_)), Ty::TypeValue(None)) => true,
            (Ty::Domain(a), Ty::Domain(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.equiv(env, x, y))
            }
            (Ty::Array(a), Ty::Array(b)) => self.member_fits(env, a, b, true),
            (Ty::Map(ak, a), Ty::Map(bk, b)) => {
                self.equiv(env, ak, bk) && self.member_fits(env, a, b, true)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|(a, b)| self.member_fits(env, a, b, false))
            }
            (Ty::Record(a, a_open), Ty::Record(b, b_open)) => {
                (*b_open || !a_open && a.len() == b.len())
                    && b.iter().all(|(name, b)| {
                        a.get(name)
                            .is_some_and(|a| self.member_fits(env, a, b, false))
                    })
            }
            (Ty::Callable(a), Ty::Callable(b)) => self.callable_fits(env, a, b),
            (
                Ty::TypeFn {
                    params: ap,
                    result: ar,
                },
                Ty::TypeFn {
                    params: ep,
                    result: er,
                },
            ) => {
                ap.len() == ep.len()
                    && ap.iter().zip(ep).all(|(a, e)| self.fits(env, e, a))
                    && self.fits(env, ar, er)
            }
            (Ty::Adt(a), Ty::Adt(b)) if a.definition == b.definition => {
                a.arguments.len() == b.arguments.len()
                    && a.arguments.iter().zip(&b.arguments).enumerate().all(
                        |(idx, (actual, expected))| match (actual, expected) {
                            (GenericValue::Type(actual), GenericValue::Type(expected)) => {
                                if self.adt_param_is_covariant(env, a, idx) {
                                    self.fits(env, actual, expected)
                                } else {
                                    self.equiv(env, actual, expected)
                                }
                            }
                            (GenericValue::Effects(actual), GenericValue::Effects(expected)) => {
                                if !expected.infers.is_empty() {
                                    for &eid in &expected.infers {
                                        if let Some(slot) = self.effect_infers.get_mut(eid) {
                                            slot.merge(actual);
                                        }
                                    }
                                    true
                                } else {
                                    actual == expected
                                }
                            }
                            _ => actual == expected,
                        },
                    )
            }
            (Ty::Adt(adt), _)
                if adt.kind == AdtKind::Opaque
                    && adt.is_transparent_in(self.hir, env.scope)
                    && !self.has_type_invariants(adt.definition) =>
            {
                self.representation(env, adt)
                    .is_some_and(|ty| self.fits(env, &ty, &expected))
            }
            (_, Ty::Adt(adt))
                if adt.kind == AdtKind::Opaque
                    && adt.is_transparent_in(self.hir, env.scope)
                    && !self.has_type_invariants(adt.definition) =>
            {
                self.representation(env, adt)
                    .is_some_and(|ty| self.fits(env, &actual, &ty))
            }
            _ => false,
        }
    }

    fn adt_param_is_covariant(&mut self, env: &Env, adt: &Adt, param_idx: usize) -> bool {
        let mut active = HashSet::new();
        self.adt_param_is_covariant_inner(env, adt.definition, adt.kind, param_idx, &mut active)
    }

    fn adt_param_is_covariant_inner(
        &mut self,
        env: &Env,
        def_id: DefinitionId,
        kind: AdtKind,
        param_idx: usize,
        active: &mut HashSet<(DefinitionId, usize)>,
    ) -> bool {
        if !active.insert((def_id, param_idx)) {
            return true;
        }
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            active.remove(&(def_id, param_idx));
            return matches!(
                self.hir.std_type(def_id),
                Some(lang_hir::StdType::Option | lang_hir::StdType::Result)
            );
        };
        let def_file = def.name.span.file;
        let Some(decl) = (match &self.ast(def_file).stmt(stmt).value.kind {
            StmtKind::Type(decl) => Some(decl.clone()),
            _ => None,
        }) else {
            active.remove(&(def_id, param_idx));
            return false;
        };
        let make_adt = |arguments: Vec<GenericValue>| Adt {
            definition: def_id,
            kind,
            pkg_opaque: decl.pkg_opaque,
            is_linear: decl.is_linear,
            defining_scope: def.scope,
            visibility: def.visibility,
            arguments,
        };
        if matches!(kind, AdtKind::Opaque | AdtKind::OpaqueSum) {
            let dummy = make_adt(Vec::new());
            if !dummy.is_transparent_in(self.hir, env.scope) {
                active.remove(&(def_id, param_idx));
                return false;
            }
        }
        let Some(param_id) = decl
            .generics
            .get(param_idx)
            .and_then(|p| self.resolve(p.name.span))
        else {
            active.remove(&(def_id, param_idx));
            return false;
        };
        let result = match kind {
            AdtKind::Nominal | AdtKind::Opaque => {
                if let Some(layout) = self.nominal_layouts.get(&def_id).cloned() {
                    self.ty_is_covariant_in(env, &layout, param_id, active)
                } else if let lang_syntax::syntax::TypeDefinition::Data(ty_id) = decl.definition {
                    let mut local = Env::new(def_file, def.scope);
                    local.shadow = true;
                    for gp in &decl.generics {
                        if let Some(pid) = self.resolve(gp.name.span) {
                            local
                                .generics
                                .insert(pid, GenericValue::Type(Ty::Param(pid)));
                        }
                    }
                    let layout = self.type_expr(&mut local, ty_id);
                    self.ty_is_covariant_in(env, &layout, param_id, active)
                } else {
                    false
                }
            }
            AdtKind::Sum | AdtKind::OpaqueSum => {
                let payloads: Vec<Ty> =
                    if let Some(variants) = self.sum_variant_payloads.get(&def_id) {
                        variants.values().flatten().cloned().collect()
                    } else {
                        let args = decl
                            .generics
                            .iter()
                            .filter_map(|p| self.resolve(p.name.span))
                            .map(|pid| GenericValue::Type(Ty::Param(pid)))
                            .collect();
                        let temp_adt = make_adt(args);
                        self.sum_variants(&temp_adt)
                            .into_values()
                            .flatten()
                            .collect()
                    };
                payloads
                    .iter()
                    .all(|ty| self.ty_is_covariant_in(env, ty, param_id, active))
            }
        };
        active.remove(&(def_id, param_idx));
        result
    }

    fn ty_mentions_param(&self, ty: &Ty, param_id: DefinitionId) -> bool {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Param(id) => *id == param_id,
            Ty::Projection(base, _) | Ty::Draft(base) | Ty::Refined(base, _) => {
                self.ty_mentions_param(base, param_id)
            }
            Ty::TypeValue(Some(inner)) => self.ty_mentions_param(inner, param_id),
            Ty::Array(m) => self.ty_mentions_param(&m.ty, param_id),
            Ty::Map(k, m) => {
                self.ty_mentions_param(k, param_id) || self.ty_mentions_param(&m.ty, param_id)
            }
            Ty::Tuple(ms) => ms.iter().any(|m| self.ty_mentions_param(&m.ty, param_id)),
            Ty::Record(fs, _) => fs.values().any(|m| self.ty_mentions_param(&m.ty, param_id)),
            Ty::Domain(ms) => ms.iter().any(|m| self.ty_mentions_param(m, param_id)),
            Ty::Callable(sig) => {
                sig.parameters
                    .iter()
                    .any(|p| self.ty_mentions_param(&p.ty, param_id))
                    || self.ty_mentions_param(&sig.result, param_id)
            }
            Ty::TypeFn { params, result } => {
                params.iter().any(|p| self.ty_mentions_param(p, param_id))
                    || self.ty_mentions_param(result, param_id)
            }
            Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                GenericValue::Type(t) => self.ty_mentions_param(t, param_id),
                _ => false,
            }),
            _ => false,
        }
    }

    fn ty_is_covariant_in(
        &mut self,
        env: &Env,
        ty: &Ty,
        param_id: DefinitionId,
        active: &mut HashSet<(DefinitionId, usize)>,
    ) -> bool {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Param(_) => true,
            Ty::Draft(inner) | Ty::Refined(inner, _) => {
                self.ty_is_covariant_in(env, inner, param_id, active)
            }
            Ty::Array(m) => {
                if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !self.ty_mentions_param(&m.ty, param_id)
                } else {
                    self.ty_is_covariant_in(env, &m.ty, param_id, active)
                }
            }
            Ty::Map(k, m) => {
                !self.ty_mentions_param(k, param_id)
                    && if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                        !self.ty_mentions_param(&m.ty, param_id)
                    } else {
                        self.ty_is_covariant_in(env, &m.ty, param_id, active)
                    }
            }
            Ty::Tuple(ms) => ms.iter().all(|m| {
                if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !self.ty_mentions_param(&m.ty, param_id)
                } else {
                    self.ty_is_covariant_in(env, &m.ty, param_id, active)
                }
            }),
            Ty::Record(fs, _) => fs.values().all(|m| {
                if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !self.ty_mentions_param(&m.ty, param_id)
                } else {
                    self.ty_is_covariant_in(env, &m.ty, param_id, active)
                }
            }),
            Ty::Callable(sig) => {
                !sig.parameters
                    .iter()
                    .any(|p| self.ty_mentions_param(&p.ty, param_id))
                    && self.ty_is_covariant_in(env, &sig.result, param_id, active)
            }
            Ty::TypeFn { params, result } => {
                !params.iter().any(|p| self.ty_mentions_param(p, param_id))
                    && self.ty_is_covariant_in(env, result, param_id, active)
            }
            Ty::Adt(adt) => adt
                .arguments
                .iter()
                .enumerate()
                .all(|(idx, arg)| match arg {
                    GenericValue::Type(t) if self.ty_mentions_param(t, param_id) => {
                        self.adt_param_is_covariant_inner(
                            env,
                            adt.definition,
                            adt.kind,
                            idx,
                            active,
                        ) && self.ty_is_covariant_in(env, t, param_id, active)
                    }
                    _ => true,
                }),
            Ty::Projection(base, _) => !self.ty_mentions_param(base, param_id),
            _ => true,
        }
    }

    pub(super) fn equiv(&mut self, env: &Env, a: &Ty, b: &Ty) -> bool {
        let a = self.normalize(a);
        let b = self.normalize(b);
        if a == b || matches!(a, Ty::Unknown) || matches!(b, Ty::Unknown) {
            return true;
        }
        match (&a, &b) {
            (Ty::Infer(var), _) => self.bind_variable(*var, &b),
            (_, Ty::Infer(var)) => self.bind_variable(*var, &a),
            (Ty::Literal(x), Ty::Literal(y)) => x == y,
            (Ty::Refined(xb, xr), Ty::Refined(yb, yr)) => {
                self.equiv(env, xb, yb) && self.refinements_equiv(xr, yr)
            }
            (Ty::Literal(_), _) | (_, Ty::Literal(_)) => false,
            (Ty::Refined(..), _) | (_, Ty::Refined(..)) => false,
            (Ty::Param(id), _) => env
                .generics
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| found != &a && self.equiv(env, found, &b)),
            (_, Ty::Param(id)) => env
                .generics
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| found != &b && self.equiv(env, &a, found)),
            (Ty::Draft(x), Ty::Draft(y)) => self.equiv(env, x, y),
            (Ty::TypeValue(Some(x)), Ty::TypeValue(Some(y))) => self.equiv(env, x, y),
            (Ty::Domain(x), Ty::Domain(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(a, b)| self.equiv(env, a, b))
            }
            (Ty::Array(x), Ty::Array(y)) => self.member_equiv(env, x, y),
            (Ty::Map(xk, x), Ty::Map(yk, y)) => {
                self.equiv(env, xk, yk) && self.member_equiv(env, x, y)
            }
            (Ty::Tuple(x), Ty::Tuple(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.member_equiv(env, x, y))
            }
            (Ty::Record(x, x_open), Ty::Record(y, y_open)) => {
                x_open == y_open
                    && x.len() == y.len()
                    && x.iter()
                        .all(|(k, xv)| y.get(k).is_some_and(|yv| self.member_equiv(env, xv, yv)))
            }
            (Ty::Callable(x), Ty::Callable(y)) => self.callable_equiv(env, x, y),
            (
                Ty::TypeFn {
                    params: xp,
                    result: xr,
                },
                Ty::TypeFn {
                    params: yp,
                    result: yr,
                },
            ) => {
                xp.len() == yp.len()
                    && xp.iter().zip(yp).all(|(a, b)| self.equiv(env, a, b))
                    && self.equiv(env, xr, yr)
            }
            (Ty::Adt(x), Ty::Adt(y)) if x.definition == y.definition => {
                x.arguments.len() == y.arguments.len()
                    && x.arguments
                        .iter()
                        .zip(&y.arguments)
                        .all(|(xa, ya)| match (xa, ya) {
                            (GenericValue::Type(xt), GenericValue::Type(yt)) => {
                                self.equiv(env, xt, yt)
                            }
                            _ => xa == ya,
                        })
            }
            (Ty::Adt(adt), _)
                if adt.kind == AdtKind::Opaque
                    && adt.is_transparent_in(self.hir, env.scope)
                    && !self.has_type_invariants(adt.definition) =>
            {
                self.representation(env, adt)
                    .is_some_and(|ty| self.equiv(env, &ty, &b))
            }
            (_, Ty::Adt(adt))
                if adt.kind == AdtKind::Opaque
                    && adt.is_transparent_in(self.hir, env.scope)
                    && !self.has_type_invariants(adt.definition) =>
            {
                self.representation(env, adt)
                    .is_some_and(|ty| self.equiv(env, &a, &ty))
            }
            _ => false,
        }
    }

    fn refinements_equiv(
        &self,
        xr: &[super::TypeRefinement],
        yr: &[super::TypeRefinement],
    ) -> bool {
        if xr.len() != yr.len() {
            return false;
        }
        xr.iter().zip(yr).all(|(a, b)| self.refinement_equiv(a, b))
    }

    fn refinement_equiv(&self, a: &super::TypeRefinement, b: &super::TypeRefinement) -> bool {
        use super::TypeRefinement;
        match (a, b) {
            (
                TypeRefinement::IntRange {
                    lo: xlo,
                    hi: xhi,
                    inclusive: xinc,
                },
                TypeRefinement::IntRange {
                    lo: ylo,
                    hi: yhi,
                    inclusive: yinc,
                },
            )
            | (
                TypeRefinement::ArrayLen {
                    lo: xlo,
                    hi: xhi,
                    inclusive: xinc,
                },
                TypeRefinement::ArrayLen {
                    lo: ylo,
                    hi: yhi,
                    inclusive: yinc,
                },
            ) => xlo == ylo && xhi == yhi && xinc == yinc,
            (
                TypeRefinement::FloatRange {
                    lo: xlo,
                    hi: xhi,
                    inclusive: xinc,
                },
                TypeRefinement::FloatRange {
                    lo: ylo,
                    hi: yhi,
                    inclusive: yinc,
                },
            ) => xlo == ylo && xhi == yhi && xinc == yinc,
            (TypeRefinement::ValueUnion(xs), TypeRefinement::ValueUnion(ys)) => xs == ys,
            (TypeRefinement::SingletonExpr(x), TypeRefinement::SingletonExpr(y)) => x == y,
            (
                TypeRefinement::BoolSingleton { file: xf, pred: xp },
                TypeRefinement::BoolSingleton { file: yf, pred: yp },
            ) => match (xp, yp) {
                (
                    super::BoolSingletonPred::Has {
                        container: xc,
                        key: xk,
                    },
                    super::BoolSingletonPred::Has {
                        container: yc,
                        key: yk,
                    },
                ) => xc == yc && self.ast_exprs_equiv(*xf, *xk, *yf, *yk),
                (
                    super::BoolSingletonPred::Named {
                        tf_id: xid,
                        value_args: xargs,
                    },
                    super::BoolSingletonPred::Named {
                        tf_id: yid,
                        value_args: yargs,
                    },
                ) => xid == yid && self.proof_ast_args_equiv(*xf, xargs, *yf, yargs),
                (super::BoolSingletonPred::Expr(xe), super::BoolSingletonPred::Expr(ye)) => {
                    self.ast_exprs_equiv(*xf, *xe, *yf, *ye)
                }
                _ => false,
            },
            (
                TypeRefinement::NamedGuard {
                    tf_id: xid,
                    file: xf,
                    value_args: xargs,
                    ..
                },
                TypeRefinement::NamedGuard {
                    tf_id: yid,
                    file: yf,
                    value_args: yargs,
                    ..
                },
            ) => xid == yid && self.proof_ast_args_equiv(*xf, xargs, *yf, yargs),
            (
                TypeRefinement::ExprGuard {
                    file: xf, expr: xe, ..
                },
                TypeRefinement::ExprGuard {
                    file: yf, expr: ye, ..
                },
            ) => self.ast_exprs_equiv(*xf, *xe, *yf, *ye),
            _ => false,
        }
    }

    fn proof_ast_args_equiv(
        &self,
        xf: lang_source::span::FileId,
        xargs: &[Option<super::ProofAstArg>],
        yf: lang_source::span::FileId,
        yargs: &[Option<super::ProofAstArg>],
    ) -> bool {
        if xargs.len() != yargs.len() {
            return false;
        }
        xargs.iter().zip(yargs).all(|(xa, ya)| match (xa, ya) {
            (None, None) => true,
            (Some(super::ProofAstArg::TypeFnRef(xi)), Some(super::ProofAstArg::TypeFnRef(yi))) => {
                xi == yi
            }
            (Some(super::ProofAstArg::Expr(xe)), Some(super::ProofAstArg::Expr(ye))) => {
                self.ast_exprs_equiv(xf, *xe, yf, *ye)
            }
            _ => false,
        })
    }

    fn ast_exprs_equiv(
        &self,
        xf: lang_source::span::FileId,
        xe: lang_syntax::syntax::ExprId,
        yf: lang_source::span::FileId,
        ye: lang_syntax::syntax::ExprId,
    ) -> bool {
        use lang_syntax::syntax::Expr;
        if xf == yf && xe == ye {
            return true;
        }
        let xnode = self.ast(xf).expr(xe);
        let ynode = self.ast(yf).expr(ye);
        match (&xnode.value, &ynode.value) {
            (Expr::Literal(xl), Expr::Literal(yl)) => {
                super::literal(xl).ok() == super::literal(yl).ok()
            }
            (Expr::Unit, Expr::Unit) => true,
            (Expr::Path(xp), Expr::Path(yp)) => {
                self.resolve(xp.span) == self.resolve(yp.span) && self.resolve(xp.span).is_some()
            }
            (Expr::Unary { op: xo, value: xv }, Expr::Unary { op: yo, value: yv }) => {
                xo.value == yo.value && self.ast_exprs_equiv(xf, *xv, yf, *yv)
            }
            (
                Expr::Binary {
                    op: xo,
                    left: xl,
                    right: xr,
                },
                Expr::Binary {
                    op: yo,
                    left: yl,
                    right: yr,
                },
            ) => {
                xo.value == yo.value
                    && self.ast_exprs_equiv(xf, *xl, yf, *yl)
                    && self.ast_exprs_equiv(xf, *xr, yf, *yr)
            }
            (
                Expr::Range {
                    start: xs,
                    end: xe2,
                    inclusive: xi,
                },
                Expr::Range {
                    start: ys,
                    end: ye2,
                    inclusive: yi,
                },
            ) => {
                xi == yi
                    && match (xs, ys) {
                        (Some(a), Some(b)) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        (None, None) => true,
                        _ => false,
                    }
                    && match (xe2, ye2) {
                        (Some(a), Some(b)) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        (None, None) => true,
                        _ => false,
                    }
            }
            (
                Expr::Call {
                    callee: xc,
                    args: xa,
                },
                Expr::Call {
                    callee: yc,
                    args: ya,
                },
            ) => {
                xa.len() == ya.len()
                    && self.ast_exprs_equiv(xf, *xc, yf, *yc)
                    && xa.iter().zip(ya).all(|(a, b)| {
                        a.mode == b.mode && self.ast_exprs_equiv(xf, a.value, yf, b.value)
                    })
            }
            (
                Expr::Member {
                    base: xb,
                    member: xm,
                    safe: xs,
                },
                Expr::Member {
                    base: yb,
                    member: ym,
                    safe: ys,
                },
            ) => {
                xs == ys
                    && self.ast_exprs_equiv(xf, *xb, yf, *yb)
                    && match (xm, ym) {
                        (
                            lang_syntax::syntax::Member::Name(a),
                            lang_syntax::syntax::Member::Name(b),
                        )
                        | (
                            lang_syntax::syntax::Member::Index(a),
                            lang_syntax::syntax::Member::Index(b),
                        ) => a.value == b.value,
                        (
                            lang_syntax::syntax::Member::Computed(a),
                            lang_syntax::syntax::Member::Computed(b),
                        ) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    fn member_equiv(&mut self, env: &Env, a: &Member, b: &Member) -> bool {
        a.mode.variable == b.mode.variable
            && (a.mode.mode == b.mode.mode || a.mode.mode == Mode::Via || b.mode.mode == Mode::Via)
            && self.equiv(env, &a.ty, &b.ty)
    }

    fn callable_equiv(&mut self, env: &Env, a: &Callable, b: &Callable) -> bool {
        let effects_eq = if !b.effect_infers.is_empty() && a.effect_infers.is_empty() {
            for &eid in &b.effect_infers {
                if let Some(slot) = self.effect_infers.get_mut(eid) {
                    slot.merge(&super::EffectRow {
                        concrete: a.effects.clone(),
                        vars: a.effect_vars.clone(),
                        infers: Vec::new(),
                        open: a.open_effects,
                        direct_open: a.direct_open_effects,
                    });
                }
            }
            true
        } else if !a.effect_infers.is_empty() && b.effect_infers.is_empty() {
            for &eid in &a.effect_infers {
                if let Some(slot) = self.effect_infers.get_mut(eid) {
                    slot.merge(&super::EffectRow {
                        concrete: b.effects.clone(),
                        vars: b.effect_vars.clone(),
                        infers: Vec::new(),
                        open: b.open_effects,
                        direct_open: b.direct_open_effects,
                    });
                }
            }
            true
        } else {
            a.open_effects == b.open_effects
                && a.direct_open_effects == b.direct_open_effects
                && a.effects == b.effects
                && a.effect_vars == b.effect_vars
        };
        let param_modes: Vec<Mode> = a
            .parameters
            .iter()
            .map(|p| self.parameter_callable_mode(env, p))
            .collect();
        let proofs_equiv = (a.preconditions.is_empty() && b.preconditions.is_empty()
            || (super::proofs::export_proofs_entail(&a.preconditions, &b.preconditions)
                && super::proofs::export_proofs_entail(&b.preconditions, &a.preconditions)))
            && (a.postconditions.is_empty() && b.postconditions.is_empty()
                || (super::proofs::export_proofs_entail_post(
                    &b.preconditions,
                    &param_modes,
                    &a.postconditions,
                    &b.postconditions,
                ) && super::proofs::export_proofs_entail_post(
                    &a.preconditions,
                    &param_modes,
                    &b.postconditions,
                    &a.postconditions,
                )));
        a.is_ctl == b.is_ctl
            && a.parameters.len() == b.parameters.len()
            && effects_eq
            && a.open_state == b.open_state
            && a.state == b.state
            && (a.result_mode == b.result_mode
                || a.result_mode == Mode::Infer
                || b.result_mode == Mode::Infer)
            && a.parameters.iter().zip(&b.parameters).all(|(p, q)| {
                self.parameter_callable_mode(env, p) == self.parameter_callable_mode(env, q)
                    && self.equiv(env, &p.ty, &q.ty)
            })
            && self.equiv(env, &a.result, &b.result)
            && proofs_equiv
    }

    fn member_fits(&mut self, env: &Env, a: &Member, b: &Member, container: bool) -> bool {
        a.mode.variable == b.mode.variable
            && (a.mode.mode == b.mode.mode || b.mode.mode == Mode::Via)
            && if container || a.mode.variable || matches!(a.mode.mode, Mode::Mut | Mode::Shared) {
                self.equiv(env, &a.ty, &b.ty)
            } else {
                self.fits(env, &a.ty, &b.ty)
            }
    }

    pub(super) fn state_clause_fits(expected: &[String], clause: &str) -> bool {
        if expected.iter().any(|e| e == clause) {
            return true;
        }
        if clause == "up" || clause == "up(ref)" || clause.starts_with("up(") {
            if expected.iter().any(|e| e == "up") {
                return true;
            }
            if clause != "up" && expected.iter().any(|e| e == "up(ref)") {
                let inner = clause
                    .strip_prefix("up(")
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or("");
                return inner.split(',').all(|binding| {
                    let b = binding.trim();
                    !b.starts_with("mut ") && !b.starts_with("^mut ")
                });
            }
        }
        false
    }

    fn callable_fits(&mut self, env: &Env, actual: &Callable, expected: &Callable) -> bool {
        if actual.is_ctl != expected.is_ctl || actual.parameters.len() != expected.parameters.len()
        {
            return false;
        }
        let effects_ok = if !expected.effect_infers.is_empty() {
            // Union any effects of `actual` not already covered by `expected`'s explicit effects/vars
            // into each effect inference variable on `expected`. Pure-spread composite effects
            // expand into their constituent leaf effects so partial handlers discharge subsets.
            let mut extra_concrete: Vec<String> = actual
                .effects
                .iter()
                .flat_map(|eff| self.expand_pure_spread_effect(eff))
                .filter(|eff| {
                    !expected
                        .effects
                        .iter()
                        .any(|cover| self.effect_covers(cover, eff))
                })
                .collect();
            extra_concrete.sort();
            extra_concrete.dedup();
            let extra_vars: Vec<DefinitionId> = actual
                .effect_vars
                .iter()
                .filter(|v| !expected.effect_vars.contains(v))
                .copied()
                .collect();
            let extra_infers: Vec<usize> = actual
                .effect_infers
                .iter()
                .filter(|i| !expected.effect_infers.contains(i))
                .copied()
                .collect();
            for &eid in &expected.effect_infers {
                if let Some(slot) = self.effect_infers.get_mut(eid) {
                    slot.merge(&super::EffectRow {
                        concrete: extra_concrete.clone(),
                        vars: extra_vars.clone(),
                        infers: extra_infers.clone(),
                        open: actual.open_effects,
                        direct_open: actual.direct_open_effects,
                    });
                }
            }
            true
        } else if expected.open_effects {
            true
        } else if expected.direct_open_effects {
            !actual.open_effects
                && actual
                    .effects
                    .iter()
                    .flat_map(|eff| self.expand_pure_spread_effect(eff))
                    .all(|eff| {
                        expected
                            .effects
                            .iter()
                            .any(|cover| self.effect_covers(cover, &eff))
                            || !self.effect_label_has_ctl(&eff)
                    })
                && actual.effect_vars.iter().all(|v| {
                    expected.effect_vars.contains(v) || self.hir.is_direct_effect_param(*v)
                })
        } else {
            !actual.open_effects
                && !actual.direct_open_effects
                && actual
                    .effects
                    .iter()
                    .flat_map(|effect| self.expand_pure_spread_effect(effect))
                    .all(|effect| {
                        expected
                            .effects
                            .iter()
                            .any(|cover| self.effect_covers(cover, &effect))
                    })
                && actual
                    .effect_vars
                    .iter()
                    .all(|v| expected.effect_vars.contains(v))
        };
        let param_modes: Vec<Mode> = expected
            .parameters
            .iter()
            .map(|p| self.parameter_callable_mode(env, p))
            .collect();
        let pre_ok = actual.preconditions.is_empty()
            || super::proofs::export_proofs_entail(&expected.preconditions, &actual.preconditions);
        let post_ok = expected.postconditions.is_empty()
            || super::proofs::export_proofs_entail_post(
                &expected.preconditions,
                &param_modes,
                &actual.postconditions,
                &expected.postconditions,
            );
        effects_ok
            && (expected.open_state
                || !actual.open_state
                    && actual
                        .state
                        .iter()
                        .all(|clause| Self::state_clause_fits(&expected.state, clause)))
            && (actual.result_mode == expected.result_mode
                || expected.result_mode == Mode::Infer
                || actual.result_mode == Mode::New && expected.result_mode == Mode::Plain)
            && actual
                .parameters
                .iter()
                .zip(&expected.parameters)
                .all(|(a, b)| {
                    self.parameter_callable_mode(env, a) == self.parameter_callable_mode(env, b)
                        && self.fits(env, &b.ty, &a.ty)
                })
            && self.fits(env, &actual.result, &expected.result)
            && pre_ok
            && post_ok
    }

    pub(super) fn require(&mut self, env: &Env, span: Span, actual: &Ty, expected: &Ty) -> bool {
        if self.fits(env, actual, expected) {
            return true;
        }
        if let Some((code, cause_span)) = self.narrow_errors.get(&span).copied() {
            self.error_diag(
                Diagnostic::error(code, span, "previous narrowing no longer holds")
                    .with_label(cause_span, "narrowing invalidated here"),
            );
            return false;
        }
        let actual = self.normalize(actual);
        let expected = self.normalize(expected);
        if let (Ty::Callable(actual), Ty::Callable(expected)) = (&actual, &expected) {
            let direct_ctl_mismatch = expected.direct_open_effects
                && !expected.open_effects
                && (actual.open_effects
                    || actual
                        .effects
                        .iter()
                        .flat_map(|eff| self.expand_pure_spread_effect(eff))
                        .any(|eff| {
                            !expected
                                .effects
                                .iter()
                                .any(|cover| self.effect_covers(cover, &eff))
                                && self.effect_label_has_ctl(&eff)
                        })
                    || actual.effect_vars.iter().any(|v| {
                        !expected.effect_vars.contains(v) && !self.hir.is_direct_effect_param(*v)
                    }));
            let code = if actual.parameters.len() != expected.parameters.len() {
                Code::E0314
            } else if actual
                .parameters
                .iter()
                .zip(&expected.parameters)
                .any(|(a, b)| {
                    self.parameter_callable_mode(env, a) != self.parameter_callable_mode(env, b)
                })
            {
                Code::E0407
            } else if direct_ctl_mismatch {
                Code::E0616
            } else {
                Code::E0534
            };
            let msg = if code == Code::E0616 {
                "callable using ctl effect cannot be passed to a '@fn' target"
            } else {
                "callable is incompatible with the target signature"
            };
            self.error(code, span, msg);
            return false;
        }
        let code = if matches!((&actual, &expected), (Ty::Adt(a), Ty::Adt(b)) if a.definition != b.definition
            && a.kind == AdtKind::Nominal && b.kind == AdtKind::Nominal)
        {
            Code::E0305
        } else {
            Code::E0301
        };
        self.error(
            code,
            span,
            format!(
                "expected {}, found {}",
                expected.display(self.hir),
                actual.display(self.hir)
            ),
        );
        false
    }

    pub(super) fn join(&mut self, env: &Env, span: Span, one: Ty, two: Ty) -> Ty {
        if matches!(one, Ty::Never) {
            two
        } else if matches!(two, Ty::Never) || self.fits(env, &two, &one) {
            self.normalize(&one)
        } else if self.fits(env, &one, &two) {
            self.normalize(&two)
        } else if env.phase != Phase::Runtime
            && matches!((&one, &two), (Ty::TypeValue(_), Ty::TypeValue(_)))
        {
            Ty::TypeValue(None)
        } else {
            self.error(
                Code::E0351,
                span,
                format!(
                    "branch types {} and {} cannot join",
                    one.display(self.hir),
                    two.display(self.hir)
                ),
            );
            Ty::Unknown
        }
    }

    pub(super) fn define_name(&mut self, name: &Name, ty: Ty) {
        if let Some(id) = self.resolve(name.span) {
            self.bindings.insert(id, ty);
        }
    }
}

pub(super) fn substitute_effect_row(
    row: &super::EffectRow,
    generics: &HashMap<DefinitionId, GenericValue>,
) -> super::EffectRow {
    let mut out = super::EffectRow {
        concrete: row.concrete.clone(),
        vars: Vec::new(),
        infers: row.infers.clone(),
        open: row.open,
        direct_open: row.direct_open,
    };
    for &var in &row.vars {
        if let Some(GenericValue::Effects(bound)) = generics.get(&var) {
            out.merge(bound);
        } else if !out.vars.contains(&var) {
            out.vars.push(var);
        }
    }
    out.concrete.sort();
    out.vars.sort();
    out.infers.sort();
    out
}

pub(super) fn substitute(ty: &Ty, generics: &HashMap<DefinitionId, GenericValue>) -> Ty {
    transform(ty, &mut |ty| match ty {
        Ty::Param(id) => {
            if let Some(GenericValue::Type(ty)) = generics.get(id) {
                Some(ty.clone())
            } else {
                None
            }
        }
        Ty::Callable(call) if !call.effect_vars.is_empty() => {
            let row = substitute_effect_row(
                &super::EffectRow {
                    concrete: call.effects.clone(),
                    vars: call.effect_vars.clone(),
                    infers: call.effect_infers.clone(),
                    open: call.open_effects,
                    direct_open: call.direct_open_effects,
                },
                generics,
            );
            Some(Ty::Callable(Arc::new(Callable {
                result: substitute(&call.result, generics),
                parameters: call
                    .parameters
                    .iter()
                    .map(|p| Parameter {
                        ty: substitute(&p.ty, generics),
                        ..p.clone()
                    })
                    .collect(),
                effects: row.concrete,
                effect_vars: row.vars,
                effect_infers: row.infers,
                open_effects: row.open,
                direct_open_effects: row.direct_open,
                ..(**call).clone()
            })))
        }
        Ty::Adt(adt)
            if adt
                .arguments
                .iter()
                .any(|a| matches!(a, GenericValue::Effects(r) if !r.vars.is_empty())) =>
        {
            Some(Ty::Adt(Arc::new(super::Adt {
                arguments: adt
                    .arguments
                    .iter()
                    .map(|arg| match arg {
                        GenericValue::Type(t) => GenericValue::Type(substitute(t, generics)),
                        GenericValue::Effects(r) => {
                            GenericValue::Effects(substitute_effect_row(r, generics))
                        }
                        other => other.clone(),
                    })
                    .collect(),
                ..(**adt).clone()
            })))
        }
        _ => None,
    })
}

pub(super) fn transform(ty: &Ty, f: &mut impl FnMut(&Ty) -> Option<Ty>) -> Ty {
    if let Some(replaced) = f(ty) {
        return replaced;
    }
    let wrap = |t, f: &mut _| Box::new(transform(t, f));
    let member = |m: &Member, f: &mut _| Member {
        mode: m.mode,
        ty: transform(&m.ty, f),
    };
    match ty {
        Ty::Adt(adt) => Ty::Adt(Arc::new(super::Adt {
            arguments: adt
                .arguments
                .iter()
                .map(|arg| match arg {
                    GenericValue::Type(ty) => GenericValue::Type(transform(ty, f)),
                    arg => arg.clone(),
                })
                .collect(),
            ..(**adt).clone()
        })),
        Ty::Tuple(items) => Ty::Tuple(items.iter().map(|item| member(item, f)).collect()),
        Ty::Record(items, open) => Ty::Record(
            items
                .iter()
                .map(|(name, item)| (name.clone(), member(item, f)))
                .collect(),
            *open,
        ),
        Ty::Array(item) => Ty::Array(Box::new(member(item, f))),
        Ty::Map(key, item) => Ty::Map(wrap(key, f), Box::new(member(item, f))),
        Ty::Draft(ty) => Ty::Draft(wrap(ty, f)),
        Ty::Projection(ty, key) => Ty::Projection(wrap(ty, f), *key),
        Ty::TypeValue(Some(ty)) => Ty::TypeValue(Some(wrap(ty, f))),
        Ty::TypeFn { params, result } => Ty::TypeFn {
            params: params.iter().map(|p| transform(p, f)).collect(),
            result: wrap(result, f),
        },
        Ty::Domain(items) => Ty::Domain(items.iter().map(|ty| transform(ty, f)).collect()),
        Ty::Refined(base, refs) => Ty::Refined(wrap(base, f), refs.clone()),
        Ty::Callable(call) => Ty::Callable(Arc::new(Callable {
            result: transform(&call.result, f),
            parameters: call
                .parameters
                .iter()
                .map(|p| Parameter {
                    ty: transform(&p.ty, f),
                    ..p.clone()
                })
                .collect(),
            ..(**call).clone()
        })),
        _ => ty.clone(),
    }
}

pub(super) fn unknown_callable() -> Callable {
    Callable {
        is_ctl: false,
        parameters: Vec::new(),
        result: Ty::Unknown,
        result_mode: Mode::Plain,
        effects: Vec::new(),
        effect_vars: Vec::new(),
        effect_infers: Vec::new(),
        open_effects: false,
        direct_open_effects: false,
        state: Vec::new(),
        open_state: false,
        preconditions: Vec::new(),
        postconditions: Vec::new(),
    }
}

pub(super) fn path_name(path: &syntax::Path) -> String {
    path.segments
        .iter()
        .map(|segment| segment.name.value.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

impl Checker<'_> {
    pub(super) fn check_resource_privacy(&mut self) {
        use std::collections::VecDeque;
        let mut queue: VecDeque<(Span, Span)> = VecDeque::new();
        let mut visited: HashSet<DefinitionId> = HashSet::new();

        for (id, def) in self.hir.definitions() {
            if def.visibility != syntax::Visibility::Public
                || def.name.span.file == FileId::BUILTIN
                || self.hir.is_stdlib_file(def.name.span.file)
            {
                continue;
            }
            let file = self.hir.file(def.name.span.file);
            if file.kind != lang_syntax::parser::FileKind::Module {
                continue;
            }
            let Some(stmt_id) = def.stmt else {
                continue;
            };
            let stmt = file.ast.stmt(stmt_id);
            match &stmt.value.kind {
                StmtKind::Function(fun) if fun.is_meta => {
                    visited.insert(id);
                    queue.push_back((stmt.span, def.name.span));
                }
                StmtKind::Function(fun) => {
                    for g in &fun.generics {
                        if let Some(d) = &g.default {
                            let s = match d {
                                syntax::GenericArg::Type(t) => file.ast.ty(*t).span,
                                syntax::GenericArg::Value(e) => file.ast.expr(*e).span,
                                syntax::GenericArg::Mode(_) | syntax::GenericArg::Effect(_, _) => {
                                    continue;
                                }
                            };
                            queue.push_back((s, def.name.span));
                        }
                    }
                    for p in &fun.signature.params {
                        if let Some(d) = p.default {
                            queue.push_back((file.ast.expr(d).span, def.name.span));
                        }
                    }
                }
                StmtKind::Type(decl) if decl.kind != syntax::TypeKind::Opaque => {
                    visited.insert(id);
                    queue.push_back((stmt.span, def.name.span));
                }
                _ => {}
            }
        }

        let mut reported: HashSet<(Span, DefinitionId)> = HashSet::new();
        while let Some((scan_span, origin_span)) = queue.pop_front() {
            for (ref_span, target_id) in self.hir.references_within(scan_span) {
                let target_def = self.hir.definition(target_id);
                if target_def.name.span.file == FileId::BUILTIN
                    || self.hir.is_stdlib_file(target_def.name.span.file)
                {
                    continue;
                }
                let Some(target_stmt_id) = target_def.stmt else {
                    continue;
                };
                let target_file = self.hir.file(target_def.name.span.file);
                let target_stmt = target_file.ast.stmt(target_stmt_id);
                match &target_stmt.value.kind {
                    StmtKind::Resource(decl) => {
                        if target_def.visibility != syntax::Visibility::Public
                            && reported.insert((ref_span, target_id))
                        {
                            self.error(
                                Code::E0201,
                                ref_span,
                                format!(
                                    "exported static declaration cannot reference non-public resource '{}'",
                                    decl.name.value
                                ),
                            );
                        }
                    }
                    StmtKind::Function(fun) if fun.is_meta => {
                        if visited.insert(target_id) {
                            queue.push_back((target_stmt.span, origin_span));
                        }
                    }
                    StmtKind::Type(decl) if decl.kind != syntax::TypeKind::Opaque => {
                        if visited.insert(target_id) {
                            queue.push_back((target_stmt.span, origin_span));
                        }
                    }
                    StmtKind::Binding(binding)
                        if binding.is_meta
                            && target_def.visibility != syntax::Visibility::Public
                            && visited.insert(target_id) =>
                    {
                        queue.push_back((target_stmt.span, origin_span));
                    }
                    _ => {}
                }
            }
        }
    }
}
