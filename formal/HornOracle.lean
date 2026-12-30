import Lean
import AccessModel.Examples.Access
import AccessModel.Examples.Boundary
import AccessModel.Examples.Call
import AccessModel.Examples.Composition
import AccessModel.Examples.Draft
import AccessModel.Examples.Graph
import AccessModel.Examples.RecursiveStorage
import AccessModel.Examples.ResolvedProvenance
import AccessModel.Examples.Results
import AccessModel.Examples.Scoped
import AccessModel.Examples.Ctl
import AccessModel.Examples.Summary
import AccessModel.Examples.Visibility
import AccessModel.Signatures
import AccessModel.Solver
import AccessModel.StackEscape
import AccessModel.Layout

open Lean

structure JsonRule where
  premises : List Nat
  conclusion : Nat
  deriving FromJson

structure JsonCoordinate where
  kind : String
  key : String
  deriving FromJson, DecidableEq

structure JsonSource where
  formal : Nat
  source_path : List JsonCoordinate
  result_path : List JsonCoordinate
  access : Nat
  deriving FromJson, DecidableEq

def JsonSource.parameter (formal : Nat) : JsonSource := ⟨formal, [], [], 0⟩

structure JsonInvocation where
  receiver : Nat
  parameter : Nat
  input : Option String
  formal : Option Nat
  preserves_input : Bool
  deriving FromJson

def JsonInvocation.contract (call : JsonInvocation) : AccessModel.CallbackInvocation :=
  ⟨call.receiver, call.parameter,
    call.formal.elim (.input (call.input.getD "")) .formal, call.preserves_input⟩

structure JsonModeAxis where
  parameter : Nat
  path : List Json
  deriving FromJson

structure JsonModeCall where
  receiver : JsonModeAxis
  arguments : List (JsonModeAxis × Json)
  recursive_path : Option (List Json)
  deriving FromJson

def JsonModeCall.contract (call : JsonModeCall) :
    AccessModel.CallbackModeCall (Nat × List String) String :=
  ⟨(call.receiver.parameter, call.receiver.path.map Json.compress),
   (call.arguments.map fun (axis, mode) =>
    ((axis.parameter, axis.path.map Json.compress),
     match mode with
     | .str "Unknown" => none
     | other => some other.compress)),
   call.recursive_path.map (·.map Json.compress)⟩

structure JsonSnapshotOrigin where
  shape : Json
  provider : Option Nat
  deriving FromJson

structure JsonSnapshotProjection where
  shape : Json
  origin : JsonSnapshotOrigin
  live_callable_state : Option Bool
  deriving FromJson

structure JsonCallbackReturn where
  shape : Json
  projections : List (List JsonSnapshotProjection)
  deriving FromJson

structure JsonStorageUpdate where
  formal : Nat
  path : List JsonCoordinate
  sources : List JsonSource
  callback_returns : List JsonCallbackReturn
  snapshot_projections : List JsonSnapshotProjection
  allocations : List Json
  definite : Bool
  constructs : Bool
  deriving FromJson

def JsonStorageUpdate.contract (update : JsonStorageUpdate) :
    AccessModel.StorageUpdate (Nat × List JsonCoordinate) JsonSource :=
  ⟨(update.formal, update.path), update.sources, update.callback_returns.map (·.shape.compress),
    update.allocations.map Json.compress, update.definite, update.constructs⟩

structure JsonStorageOperand where
  shape : Json
  projections : List JsonSnapshotProjection
  callback_returns : List JsonCallbackReturn
  deriving FromJson

structure JsonStorageInvocation where
  receiver : JsonStorageOperand
  arguments : List JsonStorageOperand
  deriving FromJson

structure JsonStorageRead where
  shape : Json
  base : JsonStorageOperand
  deriving FromJson

structure JsonStorageObservedWrite where
  shape : Json
  value : JsonStorageOperand
  definite : Bool
  deriving FromJson

structure JsonStorageDerivation where
  index : Nat
  base : JsonStorageOperand
  updater : JsonStorageOperand
  deriving FromJson

structure JsonStorageClone where
  index : Nat
  base : JsonStorageOperand
  deriving FromJson

structure JsonStorageStep where
  write : Option JsonStorageUpdate
  invoke : Option JsonStorageInvocation
  read : Option JsonStorageRead
  write_observed : Option JsonStorageObservedWrite
  derivation : Option JsonStorageDerivation
  clone : Option JsonStorageClone
  deriving FromJson

structure JsonStorageFlow where
  interleaved : Bool
  paths : List (List JsonStorageStep)
  deriving FromJson

structure JsonEffectUse where
  effect : String
  operation : Option String
  deriving FromJson, DecidableEq

structure JsonSnapshotInput where
  formal : Nat
  path : List JsonCoordinate
  replaced : List (List JsonCoordinate)
  deriving FromJson

def JsonSnapshotInput.contract (input : JsonSnapshotInput) :
    AccessModel.SnapshotInput JsonCoordinate :=
  ⟨input.formal, input.path, input.replaced⟩

structure JsonSnapshotNode where
  shape : Json
  roots : List JsonSnapshotOrigin
  deriving FromJson

structure JsonSnapshotArgument where
  shape : Json
  graph : List JsonSnapshotNode
  deriving FromJson

structure JsonSnapshotFactoryStep where
  shape : Json
  arguments : List JsonSnapshotArgument
  deriving FromJson

structure JsonSnapshotCall where
  shape : Json
  arguments : List JsonSnapshotArgument
  factory_steps : List JsonSnapshotFactoryStep
  deriving FromJson

structure JsonSnapshotProvider where
  via_parameters : List Bool
  inputs : List JsonSnapshotInput
  calls : List JsonSnapshotCall
  captured_slots : List Bool
  storage_updates : List JsonStorageUpdate
  storage_flow : Option JsonStorageFlow
  returns : List JsonSnapshotProjection
  callback_returns : List JsonCallbackReturn
  returns_new : Bool
  deriving FromJson

def JsonSnapshotOrigin.contract (origin : JsonSnapshotOrigin) : AccessModel.SnapshotOriginContract :=
  ⟨origin.shape.compress, origin.provider⟩

def JsonSnapshotProjection.contract (proj : JsonSnapshotProjection) : AccessModel.SnapshotProjectionContract :=
  ⟨proj.shape.compress, proj.live_callable_state.getD false, proj.origin.contract⟩

def snapshotOriginsSubsumed (pairs : AccessModel.ProviderPairs) (old new : List JsonSnapshotOrigin) : Bool :=
  AccessModel.snapshotOriginsSubsumed pairs (old.map JsonSnapshotOrigin.contract) (new.map JsonSnapshotOrigin.contract)

def snapshotProjectionsSubsumed (pairs : AccessModel.ProviderPairs) (old new : List JsonSnapshotProjection) : Bool :=
  AccessModel.snapshotProjectionsSubsumed pairs (old.map JsonSnapshotProjection.contract) (new.map JsonSnapshotProjection.contract)

def snapshotCallbackReturnsSubsumed (pairs : AccessModel.ProviderPairs) (old new : List JsonCallbackReturn) : Bool :=
  new.all fun required => old.any fun offered =>
    offered.shape.compress == required.shape.compress &&
    offered.projections.length == required.projections.length &&
    (offered.projections.zip required.projections).all fun (left, right) =>
      snapshotProjectionsSubsumed pairs left right

def snapshotStorageUpdatesSubsumed (pairs : AccessModel.ProviderPairs) (old new : List JsonStorageUpdate) : Bool :=
  AccessModel.storageUpdatesSubsumed (old.map JsonStorageUpdate.contract)
    (new.map JsonStorageUpdate.contract) &&
  new.all fun update => old.any fun allowed =>
    allowed.contract.permits update.contract &&
      snapshotCallbackReturnsSubsumed pairs allowed.callback_returns update.callback_returns &&
      snapshotProjectionsSubsumed pairs allowed.snapshot_projections update.snapshot_projections

def storageOperandSubsumed (pairs : AccessModel.ProviderPairs) (old new : JsonStorageOperand) : Bool :=
  old.shape.compress == new.shape.compress &&
    snapshotProjectionsSubsumed pairs old.projections new.projections &&
    old.callback_returns.length == new.callback_returns.length &&
    (old.callback_returns.zip new.callback_returns).all fun (left, right) =>
      snapshotCallbackReturnsSubsumed pairs [left] [right]

def storageStepSubsumed (pairs : AccessModel.ProviderPairs) (old new : JsonStorageStep) : Bool :=
  match old.write, new.write, old.invoke, new.invoke, old.read, new.read with
  | some left, some right, _, _, _, _ => snapshotStorageUpdatesSubsumed pairs [left] [right]
  | none, none, some left, some right, _, _ =>
      storageOperandSubsumed pairs left.receiver right.receiver &&
      left.arguments.length == right.arguments.length &&
      (left.arguments.zip right.arguments).all fun (left, right) => storageOperandSubsumed pairs left right
  | none, none, none, none, some left, some right =>
      left.shape.compress == right.shape.compress && storageOperandSubsumed pairs left.base right.base
  | none, none, none, none, none, none =>
      match old.write_observed, new.write_observed, old.derivation, new.derivation, old.clone, new.clone with
      | some left, some right, _, _, _, _ => left.shape.compress == right.shape.compress &&
          (!left.definite || right.definite) && storageOperandSubsumed pairs left.value right.value
      | none, none, some left, some right, _, _ => left.index == right.index &&
          storageOperandSubsumed pairs left.base right.base &&
          storageOperandSubsumed pairs left.updater right.updater
      | none, none, none, none, some left, some right => left.index == right.index &&
          storageOperandSubsumed pairs left.base right.base
      | _, _, _, _, _, _ => false
  | _, _, _, _, _, _ => false

def JsonStorageFlow.contract (flow : JsonStorageFlow) : AccessModel.StorageFlowContract JsonStorageStep :=
  ⟨flow.interleaved, flow.paths⟩

def storageFlowsSubsumed (pairs : AccessModel.ProviderPairs) (old new : Option JsonStorageFlow) : Bool :=
  AccessModel.storageFlowsSubsumed (storageStepSubsumed pairs)
    (old.map JsonStorageFlow.contract) (new.map JsonStorageFlow.contract)

def snapshotArgsSubsumed (pairs : AccessModel.ProviderPairs) (old new : List JsonSnapshotArgument) : Bool :=
  old.length == new.length && (old.zip new).all fun (offered, required) =>
    offered.shape.compress == required.shape.compress && offered.graph.length == required.graph.length &&
    (offered.graph.zip required.graph).all fun (left, right) =>
      left.shape.compress == right.shape.compress && snapshotOriginsSubsumed pairs left.roots right.roots

def snapshotCallsSubsumed (pairs : AccessModel.ProviderPairs) (old new : List JsonSnapshotCall) : Bool :=
  new.all fun required => old.any fun offered =>
    offered.shape.compress == required.shape.compress &&
      snapshotArgsSubsumed pairs offered.arguments required.arguments &&
      offered.factory_steps.length == required.factory_steps.length &&
      (offered.factory_steps.zip required.factory_steps).all fun (left, right) =>
        left.shape.compress == right.shape.compress && snapshotArgsSubsumed pairs left.arguments right.arguments

def pruneSnapshotProviders (old new : Array JsonSnapshotProvider) : Nat → AccessModel.ProviderPairs → AccessModel.ProviderPairs
  | 0, pairs => pairs
  | fuel + 1, pairs =>
    let next := pairs.filter fun (i, j) =>
      match old[i]?, new[j]? with
      | some left, some right => snapshotCallsSubsumed pairs left.calls right.calls &&
          (!left.returns_new || right.returns_new) &&
          ((right.storage_updates.isEmpty && right.storage_flow.isNone) || left.captured_slots == right.captured_slots) &&
          snapshotStorageUpdatesSubsumed pairs left.storage_updates right.storage_updates &&
          storageFlowsSubsumed pairs left.storage_flow right.storage_flow &&
          snapshotProjectionsSubsumed pairs left.returns right.returns &&
          snapshotCallbackReturnsSubsumed pairs left.callback_returns right.callback_returns
      | _, _ => false
    if next.length == pairs.length then pairs else pruneSnapshotProviders old new fuel next

def compareSnapshotProviders (old new : List JsonSnapshotProvider) : AccessModel.ProviderPairs :=
  let seed := old.zipIdx.flatMap fun (left, i) => new.zipIdx.filterMap fun (right, j) =>
    if left.via_parameters == right.via_parameters &&
       AccessModel.snapshotInputsSubsumed (left.inputs.map JsonSnapshotInput.contract)
         (right.inputs.map JsonSnapshotInput.contract)
    then some (i, j) else none
  pruneSnapshotProviders old.toArray new.toArray seed.length seed

structure JsonSummary where
  writes : List Nat
  retained : List Nat
  independent_retention : List Nat
  snapshot_inputs : List JsonSnapshotInput
  snapshot_calls : List JsonSnapshotCall
  snapshot_providers : List JsonSnapshotProvider
  snapshot_returns : List JsonSnapshotProjection
  return_sources : List JsonSource
  return_allocations : List Json
  effects : List Nat
  effect_uses : List JsonEffectUse
  invocations : List JsonInvocation
  mode_calls : List JsonModeCall
  invoked : List Nat
  callback_returns : List JsonCallbackReturn
  storage_updates : List JsonStorageUpdate
  storage_flow : Option JsonStorageFlow
  captures : Bool
  constructs : Bool
  nonreturning : Bool
  forbids_linear_drop : List Nat
  forbids_linear_dup : List Nat
  forbids_linear_suspend : List Nat
  alloc_into_mut : List Nat
  region_to_return : List Nat
  returns_caller_alloc : Bool
  deriving FromJson

def JsonSummary.formal (summary : JsonSummary) : AccessModel.SummaryOf JsonSource :=
  { rootReturn := summary.return_sources.filter (·.result_path.isEmpty)
    contained := summary.return_sources.filter (!·.result_path.isEmpty)
    writes := summary.writes.map JsonSource.parameter
    retained := summary.retained.map JsonSource.parameter
    createdEnvironments := if summary.captures then [JsonSource.parameter 0] else []
    effects := summary.effects }

structure JsonComparison where
  baseline : JsonSummary
  revision : JsonSummary
  deriving FromJson

def compareSummaries (baseline revision : JsonSummary) : Bool :=
  let providers := compareSnapshotProviders baseline.snapshot_providers revision.snapshot_providers
  AccessModel.SummaryOf.subsumesBy (fun _ => false) baseline.formal revision.formal &&
    decide (baseline.return_allocations.map Json.compress = revision.return_allocations.map Json.compress) &&
    revision.independent_retention.all baseline.independent_retention.contains &&
    AccessModel.snapshotInputsSubsumed (baseline.snapshot_inputs.map JsonSnapshotInput.contract)
      (revision.snapshot_inputs.map JsonSnapshotInput.contract) &&
    snapshotCallsSubsumed providers baseline.snapshot_calls revision.snapshot_calls &&
    snapshotProjectionsSubsumed providers baseline.snapshot_returns revision.snapshot_returns &&
    revision.effect_uses.all (fun effect => baseline.effect_uses.any fun old =>
      old.effect == effect.effect && (old.operation.isNone || old.operation == effect.operation)) &&
    AccessModel.callbackInvocationsSubsumed (baseline.invocations.map JsonInvocation.contract)
      (revision.invocations.map JsonInvocation.contract) &&
    AccessModel.callbackModeCallsSubsumed
      (baseline.mode_calls.map JsonModeCall.contract)
      (revision.mode_calls.map JsonModeCall.contract) &&
    revision.invoked.all baseline.invoked.contains &&
    snapshotCallbackReturnsSubsumed providers baseline.callback_returns revision.callback_returns &&
    snapshotStorageUpdatesSubsumed providers baseline.storage_updates revision.storage_updates &&
    storageFlowsSubsumed providers baseline.storage_flow revision.storage_flow &&
    (!baseline.constructs || revision.constructs) &&
    (!baseline.nonreturning || revision.nonreturning) &&
    revision.forbids_linear_drop.all baseline.forbids_linear_drop.contains &&
    revision.forbids_linear_dup.all baseline.forbids_linear_dup.contains &&
    revision.forbids_linear_suspend.all baseline.forbids_linear_suspend.contains &&
    revision.alloc_into_mut.all baseline.alloc_into_mut.contains &&
    revision.region_to_return.all baseline.region_to_return.contains &&
    (!revision.returns_caller_alloc || baseline.returns_caller_alloc)

structure JsonInstance where
  modes : List String
  summary : JsonSummary
  deriving FromJson

structure JsonDomainComparison where
  baseline : List JsonInstance
  revision : List JsonInstance
  deriving FromJson

def compareDomains (case : JsonDomainComparison) : Bool :=
  let domain := fun (rows : List JsonInstance) => rows.map fun row => (row.modes, row.summary)
  AccessModel.viaDomainSubsumes compareSummaries (domain case.baseline) (domain case.revision)

def solve (entries : List JsonRule) : List Nat :=
  let rules : List (AccessModel.Rule Nat) :=
    entries.map fun rule => ⟨rule.premises, rule.conclusion⟩
  (AccessModel.solve rules).mergeSort

def decodeAccess : Nat → Option AccessModel.Access
  | 0 => some .immutable
  | 1 => some .ref
  | 2 => some .mut
  | 3 => some .shared
  | _ => none

def encodeAccess : AccessModel.Access → Nat
  | .immutable => 0
  | .ref => 1
  | .mut => 2
  | .shared => 3

def checkPath (path : List Nat) : Option Nat := do
  let root :: members ← path.mapM decodeAccess | none
  return encodeAccess (AccessModel.pathAccess root members)

open AccessModel.CoreSummary AccessModel.CoreSummary.Examples in
def callEntryCases : List (String × Bool) :=
  [("replaced_member_is_not_from_old_formal_entry", (check actual entries forged).isOk),
   ("replaced_member_is_in_new_call_entry", (checkAtEntry actual laterHeap arguments forged).isOk),
   ("replaced_member_participates_in_call_overlap",
     AccessModel.CoreEntry.separated laterHeap [saved] [inserted]),
   ("call_entry_graph_includes_later_argument_preparation",
     decide (inserted ∈ capturedInstances laterHeap [saved]))]

open AccessModel.GraphAuthority AccessModel.GraphAuthority.Examples in
def graphCases : List (String × Bool) :=
  [("a_cyclic_graph_can_be_cloned_compared_and_inspected",
     decide (Fact.mk 0 1 .mut ∈ analyze cycle) &&
     decide (resolvePath cycle.edges 0 .mut [0, 0] = some (0, .mut))),
   ("cloning_preserves_repeated_paths_to_one_object",
     decide (resolvePath repeated.edges 0 .mut [0] = resolvePath repeated.edges 0 .mut [1])),
   ("a_readonly_member_cannot_use_its_sibling_writer", canWritePath readonlySibling 0 [0]),
   ("a_writable_member_can_coexist_with_its_readonly_alias", canWritePath readonlySibling 0 [1]),
   ("nested_shared_replacement_keeps_writable_outer_layers",
     (nestedSharedStored.map fun graph =>
       canWritePath graph 0 [0, 0] && canWritePath graph 0 [0, 0, 0] &&
       canWritePath graph 0 [0, 0, 1]).getD false),
   ("a_nested_ref_is_readonly_under_writable_layers", canWritePath nestedSources 0 [0, 0, 2]),
   ("a_nested_snapshot_is_readonly_under_writable_layers", canWritePath nestedSources 0 [0, 0, 3]),
   ("a_new_wrapper_cannot_freeze_an_existing_writer", immutableConsistent frozenNestedSources),
   ("an_indirect_freeze_checks_retained_authority_in_the_actual_argument",
     immutableConsistent handedOffBeforeStore),
   ("passing_a_freezing_callback_accepts_a_complete_new_argument",
     immutableConsistent handedOffAfterStore),
   ("snapshot_checks_follow_callback_receivers_in_recursive_data",
     immutableConsistent handedOffBeforeStore),
   ("snapshot_checks_converge_when_recursive_calls_wrap_an_argument",
     immutableConsistent frozenNestedSources),
   ("conditional_store_keeps_the_original_snapshot_requirement",
     immutableConsistent handedOffBeforeStore && immutableConsistent handedOffAfterStore),
   ("a_snapshot_can_freeze_a_completely_new_graph",
     immutableConsistent frozenRoot && !hasWriter frozenRoot 1),
   ("a_member_reached_through_a_ref_cannot_be_received_as_mutable",
     canWritePath { repeated with roots := [⟨0, 0, .ref⟩] } 0 [0]),
   ("replacing_a_ref_member_keeps_it_readonly",
     (checkedRef.map fun graph => canWritePath graph 0 [0]).getD false),
   ("a_mutable_path_cannot_implicitly_fill_a_ref_member", (receiveStored .ref .mut false).isSome),
   ("a_shared_marker_requires_a_shared_binding", (receiveStored .ref .mut true).isSome),
   ("a_fixed_shared_member_cannot_be_replaced", (checkedReplace fixedSlot 0 [] 0 1 [] true).isSome),
   ("replacing_a_shared_member_requires_acknowledgment", (checkedReplace sharedSlot 0 [] 0 1 [] false).isSome),
   ("publication_survives_in_a_caller_member", checkedShared.isSome),
   ("replaced_member_is_not_from_old_formal_entry", decide (2 ∈ entryObjects mutableSlot 0)),
   ("replaced_member_is_in_new_call_entry", (checkedShared.map fun graph =>
      decide (2 ∈ entryObjects graph 0)).getD false),
   ("polish_array_map_via_first_last_pop_remove_ok",
      (detachMember detachMutGraph 0 [] 0).isSome &&
      (detachMember detachSharedGraph 0 [] 0).isSome &&
      (detachMember detachRefGraph 0 [] 0).isSome),
   ("map_pop_entry_ref_cannot_decompose_mut_e0551",
      match detachMember detachRefGraph 0 [] 0 with
      | some res => res.access.writes
      | none => false),
   ("map_pop_entry_shared_cannot_freeze_e0535",
      match detachMember detachSharedGraph 0 [] 0 with
      | some res => res.restoresNew || res.access == .immutable
      | none => false)]

open AccessModel.Provenance AccessModel.Provenance.Examples in
def cleanupCompositionCases : List (String × Bool) :=
  [("panic_runs_both_cleanups_through_their_installed_handler", (check (cleanupProgram true)).isOk),
   ("synchronous_cleanup_may_diverge", (check divergingCleanupProgram).isOk),
   ("a_cleanup_handler_write_exercises_mut_parameter", (check (cleanupProgram true)).isOk)]

open AccessModel.CoreCtl AccessModel.CoreCtl.Examples AccessModel.CoreBoundary in
def ctlLinearityCases : List (String × Bool) :=
  [("ctl_op_requires_ctl_arm_prefix", validHandlerArm .algebraicCtl false),
   ("fn_op_forbids_ctl_arm_prefix", validHandlerArm .directFn true),
   ("unconsumed_ctl_continuation_rejected", canExitLinearScope singleCont),
   ("must_consume_across_unhandled_ctl_requires_armed_defer", canCrossUnhandledCtl singleCont),
   ("must_consume_across_unhandled_ctl_with_armed_defer_passes",
      canCrossUnhandledCtl armedCont && canExitLinearScope (runArmedDefers armedCont)),
   ("ctl_continuation_forbids_projected_invocation", (consumeLinear singleCont 1 true).isSome),
   ("ctl_continuation_forbids_double_invocation", (consumeLinear afterConsume 1 false).isSome),
   ("shared_writer_forbids_downgrade_across_unhandled_ctl", canPassSharedAs .shared .mutable true),
   ("fifo_scheduler_runs_spawned_tasks_in_deterministic_order",
      canCrossUnhandledCtl armedCont && canExitLinearScope (runArmedDefers armedCont) &&
      (consumeLinear singleCont 1 false).isSome)]

open AccessModel.CoreBoundary AccessModel.CoreBoundary.Examples in
def boundaryCases : List (String × Bool) :=
  [("confined_new_container_writes_discharge", (outward privateBoundary 7 9).isEmpty),
   ("handler_contains_effect", (handled privateBoundary 3).effects.isEmpty),
   ("installed_handler_does_not_cover_its_own_arm", (handled handlerEffect 3).effects.isEmpty),
   ("outer_handler_covers_inner_arm", (handled outerHandler 3).effects.isEmpty),
   ("defer_requires_covering_handler_before_defer", (handled cleanupEffect 3).effects.isEmpty),
   ("panic_recover_forbids_outer_ctl_handler",
      absorbPanicAdmissible pureSources pureBody [] true false),
   ("derive_forbids_outer_ctl", deriveCallbackAdmissible true false)]

open AccessModel.Provenance AccessModel.Provenance.Examples in
def provenanceCases : List (String × Bool) :=
  [("replacing_a_reference_slot_removes_its_old_origin",
    decide (beforeWrites overwrite 2 0 = [⟨20, none⟩])),
   ("helper_capture_before_initialization", accepts future),
   ("dead_branch_is_not_write_authority", accepts (recursiveWriter false)),
   ("loops_and_recursion_with_no_exit_typecheck_as_never",
    accepts divergentLoop && accepts divergentRecursion),
   ("while_backedge_can_make_arguments_overlap", accepts (loopAlias true false)),
   ("for_continue_carries_aliases_to_the_next_iteration", accepts (loopAlias true false)),
   ("a_single_iteration_for_does_not_revisit_the_body", accepts (loopAlias false false)),
   ("loop_aliases_can_take_multiple_iterations_to_reach_the_call", accepts (loopAlias true true)),
   ("shared_chain_keeps_deep_aliases_after_the_loop", sharedLoopSeparated 0),
   ("loops_can_grow_shared_recursive_data", sharedLoopSeparated 3),
   ("recursive_forwarding_is_ungrounded", accepts (recursiveWriter false)),
   ("mutual_recursion_has_grounded_writer", accepts (recursiveWriter true)),
   ("exact_fields_are_separate_mutable_arguments", accepts (fields false)),
   ("exclusive_arguments_remain_disjoint_when_branches_swap_them", accepts permutedFields),
   ("unknown_index_cannot_prove_separation", accepts (fields true)),
   ("cyclic_arguments_share_a_reachable_descendant", accepts cycle),
   ("replaced_member_is_in_new_call_entry", accepts (entryReturn false)),
   ("replaced_member_is_not_from_old_formal_entry", accepts (entryReturn true)),
   ("a_nested_ref_is_readonly_under_writable_layers", accepts upgradeOld),
   ("a_new_wrapper_cannot_freeze_an_existing_ref", accepts freezeOldView),
   ("a_snapshot_can_freeze_a_completely_new_graph", accepts (completeNewGraph .immutable)),
   ("new_reception_can_select_mutable_element_mode", accepts (completeNewGraph .mut)),
   ("publication_survives_in_a_caller_member", accepts (retention false)),
   ("overwriting_a_publication_ends_retention", accepts (retention true)),
   ("forwarded_call_scoped_ref_cannot_be_published", accepts temporaryForward),
   ("aborting_writer_declares_the_write", accepts (abortingWriter true)),
   ("new_container_existing_member_writes_compiles", accepts (writeThroughWrapper true)),
   ("new_container_writes_existing_member", accepts (writeThroughWrapper true)),
   ("factory_writes_to_a_later_instance_are_local", accepts (localFactoryWrite false)),
   ("factory_writes_to_a_later_instance_compiles", accepts (localFactoryWrite false))]

open AccessModel.Integrated AccessModel.Examples.ScopedExamples in
def scopedCases : List (String × Bool) :=
  [("defer_resource_can_be_observed_and_mutated_by_helpers", accepted scopedCallRefAndMutAccess),
   ("defer_read_only_binding_cannot_write", accepted scopedReadOnlyRejectsWrite),
   ("defer_forbids_unhandled_ctl", validDeferBody { hasUnhandledCtl := true }),
   ("defer_forbids_escaping_return", validDeferBody { escapesControlFlow := true }),
   ("defer_body_must_be_unit", validDeferBody { returnsUnit := false }),
   ("closure_exit_promotion_single_capturer_ok", singleCapturerOk),
   ("closure_exit_promotion_two_siblings_rejected_e0510", twoSiblingCapturersRejected),
   ("closure_exit_promotion_outer_var_rejected_e0510", outerScopeVarRejected),
   ("closure_exit_promotion_mid_scope_rejected_e0510", midScopeSurvivingVarRejected)] ++
  refScopeCases.map fun (name, anchors, slot, _) => (name, refSourcesEnclose anchors slot)

open AccessModel.VisibilityModel AccessModel.Examples.VisibilityExamples in
def visibilityCases : List (String × Bool) :=
  [("package_private", visibleFrom .pubPkg .externalPkg),
   ("package_item_visible_to_other_module_in_package", visibleFrom .pubPkg .samePkg),
   ("private_selection", visibleFrom .priv .samePkg),
   ("visibility_leak", signatureWellFormed publicRoot [⟨true, [], .priv⟩]),
   ("public_signature_cannot_expose_package_item", signatureWellFormed publicRoot [packageRoot]),
   ("opaque_converts_inside_scope", representationTransparent .priv .subScope .sameScope),
   ("opaque_member_outside_scope", representationTransparent .pubExport .subScope .samePkg),
   ("no_top_level_var", validTopLevelBinding .mutableOrLiveState)]

/-! ### MIR Stack-Escape Translation Validation Wire (`mir-stack-escape`) -/

structure JsonMirInst where
  kind : String
  op : Option String := none
  slot : Option Nat := none
  value : Option Nat := none
  deriving FromJson

structure JsonMirCallTarget where
  kind : String
  op : Option String := none
  callee : Option Nat := none
  deriving FromJson

structure JsonMirTerminator where
  kind : String
  target : Option Nat := none
  args : Option (List Nat) := none
  cond : Option Nat := none
  yes : Option Nat := none
  no : Option Nat := none
  call_target : Option JsonMirCallTarget := none
  normal : Option Nat := none
  unwind : Option Nat := none
  keep_result : Option Bool := none
  reg : Option Nat := none
  deriving FromJson

structure JsonMirBlock where
  params : List Nat
  insts : List (Nat × JsonMirInst)
  term : JsonMirTerminator
  deriving FromJson

structure JsonMirFn where
  id : Nat
  name : String
  policy : String
  sret_bytes : Nat
  reg_domains : List String
  blocks : List JsonMirBlock
  deriving FromJson

structure JsonMirProgram where
  callee_sret_bytes : List Nat
  functions : List JsonMirFn
  deriving FromJson

structure JsonMirFnVerdict where
  id : Nat
  name : String
  stack_escape_ok : Bool
  managed_gc_stores_ok : Bool
  strict_arena_ok : Bool
  deriving ToJson

def decodeMemPolicy : String → AccessModel.StackEscape.MemPolicy
  | "strict_flat" => .strictFlat
  | "strict_arena" => .strictArena
  | "inferred_unmanaged" => .inferredUnmanaged
  | _ => .managed

def decodeMemDomain : String → AccessModel.StackEscape.MemDomain
  | "scalar" => .scalar
  | "stack" => .stack
  | "arena" => .arena
  | "manual_buf" => .manualBuf
  | "static_data" => .staticData
  | "gc_heap" => .gcHeap
  | _ => .any

def decodeStackRuntimeOp : Option String → AccessModel.StackEscape.StackRuntimeOp
  | some "sret_copy" => .sretCopy
  | some "array_split_view" => .arraySplitView
  | some "slice_view_from_bytes" => .sliceViewFromBytes
  | some "slice_view_from_sys_buf" => .sliceViewFromSysBuf
  | _ => .other

def decodeMirInst (i : JsonMirInst) : AccessModel.StackEscape.Inst :=
  match i.kind with
  | "stack_composite_init" => .stackCompositeInit
  | "stack_array_init" => .stackArrayInit
  | "stack_sret_buf" => .stackSretBuf
  | "box_f64" => .boxF64
  | "runtime_call" => .runtimeCall (decodeStackRuntimeOp i.op)
  | "stack_load" => .stackLoad (i.slot.getD 0)
  | "stack_store" => .stackStore (i.slot.getD 0) (i.value.getD 0)
  | "gc_store" => .gcStore (i.value.getD 0)
  | _ => .other

def decodeMirCallTarget : Option JsonMirCallTarget → AccessModel.StackEscape.CallTarget
  | some t =>
    match t.kind with
    | "runtime" => .runtime (decodeStackRuntimeOp t.op)
    | "fn_call" => .fnCall (t.callee.getD 0)
    | _ => .other
  | none => .other

def decodeMirTerminator (t : JsonMirTerminator) : AccessModel.StackEscape.Terminator :=
  match t.kind with
  | "jump" => .jump (t.target.getD 0) (t.args.getD [])
  | "branch" => .branch (t.cond.getD 0) (t.yes.getD 0) (t.no.getD 0)
  | "invoke" =>
    .invoke (decodeMirCallTarget t.call_target) (t.args.getD [])
      (t.normal.getD 0) (t.unwind.getD 0) (t.keep_result.getD false)
  | "ret" => .ret (t.reg.getD 0)
  | _ => .unreachable

def decodeMirBlock (b : JsonMirBlock) : AccessModel.StackEscape.Block :=
  { params := b.params
  , insts := b.insts.map fun (dst, inst) => (dst, decodeMirInst inst)
  , term := decodeMirTerminator b.term }

def decodeMirFn (f : JsonMirFn) : AccessModel.StackEscape.MirFn :=
  { policy := decodeMemPolicy f.policy
  , sretBytes := f.sret_bytes
  , regDomains := f.reg_domains.map decodeMemDomain
  , blocks := f.blocks.map decodeMirBlock }

def verifyMirStackEscapeProgram (p : JsonMirProgram) : List JsonMirFnVerdict :=
  let prog : AccessModel.StackEscape.MirProg := { calleeSretBytes := p.callee_sret_bytes }
  p.functions.map fun jf =>
    let fn := decodeMirFn jf
    { id := jf.id
    , name := jf.name
    , stack_escape_ok := AccessModel.StackEscape.verifyStackEscape prog fn
    , managed_gc_stores_ok := AccessModel.StackEscape.verifyManagedGcStores prog fn
    , strict_arena_ok := AccessModel.StackEscape.verifyStrictArenaInsts fn }

/-! ### Freestanding Memory Layout Oracle Wire (`layout`) -/

structure JsonFieldSpec where
  size : Nat
  align : Nat
  deriving FromJson

structure JsonLayoutQuery where
  fields : List JsonFieldSpec
  is_packed : Bool := false
  min_align : Option Nat := none
  deriving FromJson

structure JsonLayoutAnswer where
  offsets : List Nat
  total_size : Nat
  total_align : Nat
  deriving ToJson

def evalLayoutQuery (q : JsonLayoutQuery) : JsonLayoutAnswer :=
  let fields := q.fields.map fun f => ({ size := f.size, align := f.align } : AccessModel.Layout.FieldSpec)
  let attrs : AccessModel.Layout.LayoutAttrs := { isPacked := q.is_packed, minAlign := q.min_align }
  let res := AccessModel.Layout.layoutFields fields attrs
  { offsets := res.offsets, total_size := res.totalSize, total_align := res.totalAlign }

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let source ← stdin.readToEnd
  let stdout ← IO.getStdout
  let .ok json := Json.parse source
    | throw (IO.userError "expected JSON oracle input")
  if args == ["summary"] then
    let .ok cases := fromJson? (α := List JsonComparison) json
      | throw (IO.userError "expected a JSON array of callable summaries")
    stdout.putStrLn (toJson (cases.map fun case => compareSummaries case.baseline case.revision)).compress
  else if args == ["domain"] then
    let .ok cases := fromJson? (α := List JsonDomainComparison) json
      | throw (IO.userError "expected a JSON array of via domain comparisons")
    stdout.putStrLn (toJson (cases.map compareDomains)).compress
  else if args == ["batch"] then
    let .ok cases := fromJson? (α := List (List JsonRule)) json
      | throw (IO.userError "expected a JSON array of Horn programs")
    stdout.putStrLn (toJson (cases.map solve)).compress
  else if args == ["path-access"] then
    let .ok paths := fromJson? (α := List (List Nat)) json
      | throw (IO.userError "expected a JSON array of access paths")
    let some answers := paths.mapM checkPath
      | throw (IO.userError "access paths require a root and mode numbers 0 to 3")
    stdout.putStrLn (toJson answers).compress
  else if args == ["access-ledger"] then
    stdout.putStrLn (toJson AccessModel.Integrated.Examples.sourceChecks).compress
  else if args == ["call-entry"] then
    stdout.putStrLn (toJson callEntryCases).compress
  else if args == ["graph"] then
    stdout.putStrLn (toJson graphCases).compress
  else if args == ["cleanup-composition"] then
    stdout.putStrLn (toJson cleanupCompositionCases).compress
  else if args == ["summary-reuse"] then
    stdout.putStrLn (toJson (AccessModel.Provenance.Examples.summaryReuse false)).compress
  else if args == ["recursive-storage"] then
    stdout.putStrLn (toJson AccessModel.RecursiveStorage.Examples.contracts).compress
  else if args == ["call-authority"] then
    stdout.putStrLn (toJson AccessModel.Calls.Examples.sourceChecks).compress
  else if args == ["call-obligations"] then
    stdout.putStrLn (toJson AccessModel.Calls.Examples.publishedObligations).compress
  else if args == ["summary-signatures"] then
    stdout.putStrLn (toJson (AccessModel.CoreSummary.Examples.signatureCases.map
      fun (name, verdict, _) => (name, verdict))).compress
  else if args == ["ctl-linearity"] then
    stdout.putStrLn (toJson ctlLinearityCases).compress
  else if args == ["result-patterns"] then
    stdout.putStrLn (toJson (AccessModel.ResultInspection.Examples.cases.map
      fun (name, accepted, _) => (name, accepted))).compress
  else if args == ["boundary"] then
    stdout.putStrLn (toJson boundaryCases).compress
  else if args == ["draft"] then
    stdout.putStrLn (toJson AccessModel.Draft.Examples.runtimeObservations).compress
  else if args == ["draft-roots"] then
    stdout.putStrLn (toJson AccessModel.Draft.Examples.sourceChecks).compress
  else if args == ["draft-via-domains"] then
    stdout.putStrLn (toJson AccessModel.Draft.Examples.viaSnapshotDomains).compress
  else if args == ["provenance"] then
    stdout.putStrLn (toJson provenanceCases).compress
  else if args == ["callback-graph"] then
    let .ok cases := fromJson? (α := List (Nat × Nat)) json
      | throw (IO.userError "expected a JSON array of projection depths and outside objects")
    stdout.putStrLn (toJson (cases.map fun (depth, outside) =>
      AccessModel.Provenance.Examples.callbackProjectionSeparated depth outside)).compress
  else if args == ["scoped"] then
    stdout.putStrLn (toJson scopedCases).compress
  else if args == ["visibility"] then
    stdout.putStrLn (toJson visibilityCases).compress
  else if args == ["mir-stack-escape"] then
    let .ok prog := fromJson? (α := JsonMirProgram) json
      | throw (IO.userError "expected a JSON MIR program for mir-stack-escape")
    stdout.putStrLn (toJson (verifyMirStackEscapeProgram prog)).compress
  else if args == ["mir-stack-escape-batch"] then
    let .ok progs := fromJson? (α := List JsonMirProgram) json
      | throw (IO.userError "expected a JSON array of MIR programs for mir-stack-escape-batch")
    stdout.putStrLn (toJson (progs.map verifyMirStackEscapeProgram)).compress
  else if args == ["layout"] then
    let .ok queries := fromJson? (α := List JsonLayoutQuery) json
      | throw (IO.userError "expected a JSON array of layout queries")
    stdout.putStrLn (toJson (queries.map evalLayoutQuery)).compress
  else
    let .ok entries := fromJson? (α := List JsonRule) json
      | throw (IO.userError "expected a JSON array of Horn rules")
    stdout.putStrLn (toJson (solve entries)).compress
