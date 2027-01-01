use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, ScopeId};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax;

use super::{
    GenericValue, Ty, narrowing::Refinements, proofs::CallReturnProof, sct::RecurFrame,
    solver::Dbm, staging::StaticGate,
};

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

/// Core evaluation position and phase (`Copy`).
#[derive(Clone, Copy)]
pub(super) struct EvalCtx {
    pub(super) file: FileId,
    pub(super) scope: ScopeId,
    pub(super) caller_scope: Option<ScopeId>,
    pub(super) error_span: Option<Span>,
    pub(super) phase: Phase,
}

impl EvalCtx {
    pub(super) fn new(file: FileId, scope: ScopeId) -> Self {
        Self {
            file,
            scope,
            caller_scope: None,
            error_span: None,
            phase: Phase::Runtime,
        }
    }

    pub(super) fn effective_scope(self) -> ScopeId {
        self.caller_scope.unwrap_or(self.scope)
    }
}

/// Mode / context switches carried across expression and type checks (`Copy`).
#[derive(Clone, Copy)]
pub(super) struct CheckFlags {
    pub(super) shadow: bool,
    pub(super) checking_fn_tail: bool,
    pub(super) checking_type_template: bool,
    pub(super) observing_input: bool,
    pub(super) checking_mapped_dependent: bool,
    pub(super) reify_pattern_bindings: bool,
    pub(super) allow_open_record: bool,
    pub(super) allow_domain: bool,
    pub(super) allow_bare_type: bool,
    pub(super) allow_sum_literal: bool,
    pub(super) allow_concrete_via_callback: bool,
    pub(super) allow_symbolic_type_arg: bool,
    pub(super) require_concrete_types: bool,
    pub(super) in_live_arg: bool,
    pub(super) slice_view_arg: Option<Span>,
    pub(super) mode_scope: Option<bool>,
    pub(super) unrefined: Option<Span>,
    pub(super) nominal_fields: Option<Span>,
    pub(super) map_store: Option<Span>,
    pub(super) static_boundary: Option<Span>,
}

impl Default for CheckFlags {
    fn default() -> Self {
        Self {
            shadow: false,
            checking_fn_tail: false,
            checking_type_template: false,
            observing_input: false,
            checking_mapped_dependent: false,
            reify_pattern_bindings: false,
            allow_open_record: false,
            allow_domain: false,
            allow_bare_type: false,
            allow_sum_literal: false,
            allow_concrete_via_callback: false,
            allow_symbolic_type_arg: false,
            require_concrete_types: false,
            in_live_arg: false,
            slice_view_arg: None,
            mode_scope: Some(false),
            unrefined: None,
            nominal_fields: None,
            map_store: None,
            static_boundary: None,
        }
    }
}

/// Enclosing function / handler return context (shared via `Arc` for cheap `Env::clone`).
#[derive(Clone, Default)]
pub(super) struct FnCtx {
    pub(super) current_fn: Option<DefinitionId>,
    pub(super) enclosing_fn: Option<DefinitionId>,
    /// A target gate on an outer function also applies to its local helpers.
    pub(super) enclosing_target_inactive: bool,
    pub(super) inline_sct_safe: bool,
    pub(super) param_defs: HashSet<DefinitionId>,
    pub(super) current_mut_params: HashSet<DefinitionId>,
    pub(super) current_ref_params: HashSet<DefinitionId>,
    pub(super) via_param_defs: HashSet<DefinitionId>,
    pub(super) expected_return: Option<Ty>,
    pub(super) inferred_return: Option<usize>,
    pub(super) return_scope: Option<Span>,
    pub(super) exit_where_proofs: Vec<syntax::RefinementPred>,
    pub(super) active_handler_return_proofs: Option<CtlResumeProof>,
    pub(super) closure_result_bindings: HashMap<DefinitionId, DefinitionId>,
    pub(super) ctl_resume_proofs: HashMap<DefinitionId, CtlResumeProof>,
    pub(super) callback_param_sigs: HashMap<DefinitionId, (FileId, syntax::Signature)>,
    pub(super) draft_params: Vec<(DefinitionId, Ty)>,
    pub(super) remaining_with_effects: Vec<String>,
    pub(super) remaining_with_effect_vars: Vec<DefinitionId>,
}

/// Symbolic integer binding inside a type function evaluated over runtime/erased indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SymVal {
    Bound(super::BoundExpr),
    Mul(Vec<super::BoundExpr>),
}

/// Generic parameter bindings and type-level refinements (shared via `Arc`).
#[derive(Clone, Default)]
pub(super) struct GenericEnv {
    pub(super) values: HashMap<DefinitionId, GenericValue>,
    pub(super) value_param_tys: HashMap<DefinitionId, Ty>,
    pub(super) sym_values: HashMap<DefinitionId, SymVal>,
    pub(super) sym_param_preds: Vec<crate::solver::ProofPred<crate::RefinementAtom>>,
    pub(super) domains: HashMap<DefinitionId, Vec<Ty>>,
    pub(super) assumed_guards: HashMap<DefinitionId, Vec<DefinitionId>>,
    pub(super) pattern_narrowed: HashSet<DefinitionId>,
    pub(super) dependent_bounds: Vec<(DefinitionId, Vec<syntax::TypeId>)>,
    pub(super) meta_keys: HashMap<DefinitionId, Ty>,
    /// Maps a generic type parameter refined via `<_::(let Inner)>` to its inner representation type.
    #[allow(clippy::box_collection)]
    pub(super) nominal_inner: Option<Box<HashMap<DefinitionId, Ty>>>,
}

/// Why a loop dropped previously known DBM facts on an outer binding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LoopInvalidationReason {
    Mutated,
    OpenCall,
}

/// Lexical frame state for loops, defers, structural parents, and staging gates.
#[derive(Clone, Default)]
pub(crate) struct ScopeState {
    pub(super) active_defers: Vec<syntax::ExprId>,
    pub(super) recur_frame: Option<Box<RecurFrame>>,
    /// Maps a local destructured from a plain immutable parent (`sub -> parent`) for GC-safe structural SCT.
    pub(super) structural_parents: HashMap<DefinitionId, DefinitionId>,
    pub(super) staging_owner: Option<Span>,
    pub(super) staging_gates: Vec<StaticGate>,
    /// Outer bindings whose `Len` or `Val` facts were dropped on entry to an enclosing loop.
    pub(crate) loop_invalidated_lens: HashMap<DefinitionId, LoopInvalidationReason>,
    pub(crate) loop_invalidated_vals: HashMap<DefinitionId, LoopInvalidationReason>,
}

impl ScopeState {
    pub(crate) fn clear_loop_invalidations(&mut self) {
        self.loop_invalidated_lens.clear();
        self.loop_invalidated_vals.clear();
    }

    pub(crate) fn merge_loop_invalidations(
        &mut self,
        lens: &HashMap<DefinitionId, LoopInvalidationReason>,
        vals: &HashMap<DefinitionId, LoopInvalidationReason>,
    ) {
        for (&id, &reason) in lens {
            self.loop_invalidated_lens
                .entry(id)
                .and_modify(|existing| {
                    if reason == LoopInvalidationReason::Mutated {
                        *existing = LoopInvalidationReason::Mutated;
                    }
                })
                .or_insert(reason);
        }
        for (&id, &reason) in vals {
            self.loop_invalidated_vals
                .entry(id)
                .and_modify(|existing| {
                    if reason == LoopInvalidationReason::Mutated {
                        *existing = LoopInvalidationReason::Mutated;
                    }
                })
                .or_insert(reason);
        }
    }
}

/// Observed effects within the current control-flow path.
#[derive(Clone, Default)]
pub(super) struct SeenEffects {
    pub(super) effects_seen: HashSet<String>,
    pub(super) effect_vars_seen: HashSet<DefinitionId>,
    pub(super) open_effects_seen: bool,
    pub(super) direct_open_effects_seen: bool,
    /// Intersection of explicit `@no(<Eff>)` exclusions guaranteed across all open-effect calls
    /// observed on this path (`None` until at least one open-effect call is observed).
    pub(super) open_forbid_effects: Option<HashSet<String>>,
}

impl SeenEffects {
    pub(super) fn record_open_forbids(&mut self, forbids: &[String]) {
        let next: HashSet<String> = forbids.iter().cloned().collect();
        match &mut self.open_forbid_effects {
            Some(existing) => existing.retain(|e| next.contains(e)),
            slot @ None => *slot = Some(next),
        }
    }

    pub(super) fn merge_from(&mut self, other: &Self) {
        self.effects_seen.extend(other.effects_seen.iter().cloned());
        self.effect_vars_seen
            .extend(other.effect_vars_seen.iter().copied());
        self.open_effects_seen |= other.open_effects_seen;
        self.direct_open_effects_seen |= other.direct_open_effects_seen;
        if let Some(other_forbids) = &other.open_forbid_effects {
            match &mut self.open_forbid_effects {
                Some(existing) => existing.retain(|e| other_forbids.contains(e)),
                slot @ None => *slot = Some(other_forbids.clone()),
            }
        }
    }

    pub(super) fn clear(&mut self) {
        self.effects_seen.clear();
        self.effect_vars_seen.clear();
        self.open_effects_seen = false;
        self.direct_open_effects_seen = false;
        self.open_forbid_effects = None;
    }

    pub(super) fn is_nonempty(&self) -> bool {
        !self.effects_seen.is_empty()
            || !self.effect_vars_seen.is_empty()
            || self.open_effects_seen
            || self.direct_open_effects_seen
    }
}

/// Flow-sensitive state (effects + DBM/narrowing refinements), kept disjoint from `ctx`/`generics`.
#[derive(Clone, Default)]
pub(super) struct FlowState {
    pub(super) effects: SeenEffects,
    pub(super) refinements: Refinements,
}

/// Type-checking environment for a lexical scope and control-flow point.
#[derive(Clone)]
pub(super) struct Env {
    pub(super) ctx: EvalCtx,
    pub(super) flags: CheckFlags,
    pub(super) fn_ctx: Arc<FnCtx>,
    pub(super) generics: Arc<GenericEnv>,
    pub(super) frame: ScopeState,
    pub(super) flow: FlowState,
}

/// Disjoint read-only view of `Env` usable alongside `&mut Dbm` without `std::mem::take`.
#[derive(Clone, Copy)]
pub(crate) struct DbmCtx<'a> {
    pub(crate) file: FileId,
    pub(crate) generics: &'a GenericEnv,
    pub(crate) call_proofs: &'a HashMap<syntax::ExprId, Vec<CallReturnProof>>,
}

impl Env {
    pub(crate) fn split_dbm(&mut self) -> (DbmCtx<'_>, &mut Dbm) {
        (
            DbmCtx {
                file: self.ctx.file,
                generics: &self.generics,
                call_proofs: &self.flow.refinements.tables.call_proofs,
            },
            &mut self.flow.refinements.dbm,
        )
    }

    pub(crate) fn dbm_ctx(&self) -> DbmCtx<'_> {
        DbmCtx {
            file: self.ctx.file,
            generics: &self.generics,
            call_proofs: &self.flow.refinements.tables.call_proofs,
        }
    }

    /// Runs `f` with a scoped undo-trail session over `self.flow.refinements.dbm`, rolling back
    /// all speculative DBM mutations on return. Avoids cloning `Dbm` when uniquely owned.
    pub(crate) fn with_dbm_scope<R>(&mut self, f: impl FnOnce(&mut Env, &mut Dbm) -> R) -> R {
        let mut dbm = std::mem::take(&mut self.flow.refinements.dbm);
        let out = dbm.scope(|scratch| f(self, scratch));
        self.flow.refinements.dbm = dbm;
        out
    }

    pub(super) fn new(file: FileId, scope: ScopeId) -> Self {
        Self {
            ctx: EvalCtx::new(file, scope),
            flags: CheckFlags::default(),
            fn_ctx: Arc::new(FnCtx::default()),
            generics: Arc::new(GenericEnv::default()),
            frame: ScopeState::default(),
            flow: FlowState::default(),
        }
    }

    pub(super) fn effective_scope(&self) -> ScopeId {
        self.ctx.effective_scope()
    }

    pub(super) fn fn_ctx_mut(&mut self) -> &mut FnCtx {
        Arc::make_mut(&mut self.fn_ctx)
    }

    pub(super) fn generics_mut(&mut self) -> &mut GenericEnv {
        Arc::make_mut(&mut self.generics)
    }

    pub(super) fn merge_effects_from(&mut self, other: &Self) {
        self.flow.effects.merge_from(&other.flow.effects);
    }

    pub(super) fn clear_effects_seen(&mut self) {
        self.flow.effects.clear();
    }

    pub(super) fn has_effects_seen(&self) -> bool {
        self.flow.effects.is_nonempty()
    }
}

/// Stripped environment captured inside staging plans stored on `TypedProgram`.
/// Deliberately omits `FlowState` (DBM / refinements), `FnCtx`, and `RecurFrame` so
/// `TypedProgram` does not retain proof solver state after type checking finishes.
#[derive(Clone)]
pub(super) struct StagingEnv {
    pub(super) ctx: EvalCtx,
    pub(super) generics: Arc<GenericEnv>,
    pub(super) staging_owner: Option<Span>,
    pub(super) staging_gates: Vec<StaticGate>,
    pub(super) static_boundary: Option<Span>,
}

impl StagingEnv {
    pub(super) fn from_env(env: &Env) -> Self {
        Self {
            ctx: env.ctx,
            generics: Arc::clone(&env.generics),
            staging_owner: env.frame.staging_owner,
            staging_gates: env.frame.staging_gates.clone(),
            static_boundary: env.flags.static_boundary,
        }
    }

    pub(super) fn to_env(&self) -> Env {
        let mut env = Env::new(self.ctx.file, self.ctx.scope);
        env.ctx = self.ctx;
        env.generics = Arc::clone(&self.generics);
        env.frame.staging_owner = self.staging_owner;
        env.frame.staging_gates = self.staging_gates.clone();
        env.flags.static_boundary = self.static_boundary;
        env
    }
}
