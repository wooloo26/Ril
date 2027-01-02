import AccessModel.Call.Proofs
import AccessModel.Call.Summary
import AccessModel.Graph.Authority
import AccessModel.Reference.Provenance.Identity
import AccessModel.Effects.Boundary
import AccessModel.Effects.Ctl
import AccessModel.Effects.Join
import AccessModel.Access.Handoff
import AccessModel.Access.Scoped
import AccessModel.Visibility
import AccessModel.Draft.Lowering
import AccessModel.Reference.Provenance.Limits
import AccessModel.Provenance.MachineProofs
import AccessModel.Provenance.Module
import AccessModel.Provenance.Cleanup
import AccessModel.StackEscape
import AccessModel.PassSoundness
import AccessModel.Layout

/-! Principal interface results, grouped by semantics. This bundle is not a
refinement theorem for an unrestricted language combining every model. All
boundary authenticity/completeness premises remain explicit in their interfaces. -/
namespace AccessModel.CoreVerification

structure SolverGuarantees : Prop where
  leastGrounded : ∀ (Fact : Type) [DecidableEq Fact] (rules : List (Rule Fact)), Closed rules (solve rules) ∧
    Grounded rules (solve rules) ∧ (solve rules).Nodup ∧
    ∀ facts, Closed rules facts → ∀ fact ∈ solve rules, fact ∈ facts

structure ProvenanceGuarantees : Prop where
  resolved : ∀ (program : Provenance.Program) budget certificate,
    Provenance.check program budget = .ok certificate →
    Provenance.Checked program certificate.facts ∧
    ∀ result, Provenance.Executes program.erase 0 {} result →
      Provenance.Covered program certificate.facts Provenance.startEntry result ∧
      Provenance.RuntimeGuarantee program certificate.facts Provenance.startEntry {} result
  erasedMachine : ∀ (program : Provenance.Program) budget certificate machine,
    Provenance.check program budget = .ok certificate → Provenance.MachineTrace program.erase machine →
    Provenance.MachineGuarantee program certificate.facts machine
  erasedProgress : ∀ (program : Provenance.Program) budget certificate fn pc frame stack,
    Provenance.check program budget = .ok certificate →
    Provenance.MachineTrace program.erase (.running fn pc frame stack) →
    ∃ next, Provenance.MachineStep program.erase (.running fn pc frame stack) next

structure ReferenceProvenanceGuarantees : Prop where
  coverage : ∀ (program : ResolvedProgram) analysis state event,
    analyze program = .ok analysis → Trace program (initial program.entry) state → event ∈ state.events →
      Fact.event event.kind event.srcInst.source ∈ analysis.facts
  identity : ∀ (program : ResolvedProgram) state,
    Trace program (initial program.entry) state → ProvenanceIdentity.WorldInvariant state
  entry : ∀ (program : ResolvedProgram) state arguments,
    Trace program (initial program.entry) state →
    (∀ srcInst ∈ arguments.flatMap Prod.snd, ProvenanceIdentity.Known state srcInst) →
    ∃ frozen, CoreEntry.capturePrepared state.heap arguments = .ok frozen

structure CompositionGuarantees : Prop where
  entryFootprint : ∀ signature before arguments prepared,
    Provenance.prepare signature before arguments = .ok prepared →
    Includes (prepared.caller.outsideVisible ++ prepared.caller.liveObjects) prepared.entered.outside
  summary : ∀ (program : Provenance.Program) (entry : Provenance.Entry) budget summary frozen result,
    Provenance.summarize program entry budget = .ok summary →
    entry.world.raw = Provenance.RawFrame.abstract frozen →
    Provenance.Executes program.erase entry.function frozen result →
    Provenance.SummaryCovers program summary frozen result
  cleanupOrder : ∀ first resources,
    Provenance.cleanupInvocations (Provenance.cleanupRoute first resources) =
      resources.reverse.map Provenance.CleanupSlot.closer
  cleanupContinuation : ∀ first resources target args destination next onAbort,
    Provenance.Instruction.invoke target args destination next onAbort ∈ Provenance.cleanupRoute first resources →
    onAbort = none ∧ ∃ register,
      Provenance.Instruction.step [.expire register] (next + 1) ∈ Provenance.cleanupRoute first resources
  cleanupHandler : ∀ slot effect above below,
    Provenance.resolveCleanups [] [.handler effect above, .resource slot (some effect), .handler effect below] =
      [{ slot with closer := above }]
  draftHeap : ∀ (input : Draft.Input) (cell : Draft.Cell) child index member,
    cell ∈ input.pool → (Draft.Value.reference child, index) ∈ cell.contents.zipIdx →
    cell.storage.member index = some member →
    (⟨cell.srcInst.object, index, child⟩ : HeapLink Nat) ∈ input.physicalHeap
  transfer : ∀ (world : Provenance.World) register object handed ended frame outside,
    Provenance.takeHandoff world register = .ok (object, handed, ended) →
    world.raw = Provenance.RawFrame.abstract frame →
    Includes (outside.map Provenance.Object.abstract) (ended.liveObjects ++ ended.outsideVisible) →
    ∃ root, frame.get register = some root ∧
      ∀ target, Heap.Reaches (Provenance.newLinks world.newSlots frame.memory.heap) [root] target →
        Heap.Reaches frame.memory.heap outside target → False

structure AccessGuarantees : Prop where
  calls : ∀ (program : Calls.Syntax) analysis middle event,
    Calls.check program = .ok analysis →
    Integrated.Prefix (Integrated.erase (Calls.lower program)) Integrated.initialWorld.raw middle →
    event ∈ middle.observations → event.pointer.source ∈ analysis.srcInsts ∧
      ∃ accessCheck, accessCheck.observation = event ∧ Integrated.authorized accessCheck = true
  progress : ∀ (program : Calls.Syntax) analysis,
    Calls.check program = .ok analysis → ∃ result, result ∈ Calls.execute program Integrated.initialWorld.raw
  handoff : ∀ (world next : Integrated.World) source destination,
    Integrated.checkAtom (.handoff source destination) world = .ok next →
    ∃ resolved, Integrated.resolve world ⟨source, []⟩ = some resolved ∧
      Integrated.rawLookup next.raw destination = some resolved.pointer
  derivedExpiry : ∀ (world next : Integrated.World) source destination resolved path derived id,
    Integrated.checkAtom (.handoff source destination) world = .ok next →
    Integrated.resolve world ⟨source, []⟩ = some resolved →
    Integrated.resolve next path = some derived →
    id ∈ derived.binding.dependencies → id ∈ resolved.binding.dependencies →
    Integrated.live derived = false
  reachableUses : ∀ (program : Calls.Syntax) analysis requirement,
    Calls.check program = .ok analysis →
    requirement ∈ analysis.worlds.flatMap Integrated.World.requirements →
      Integrated.satisfiesUse (Integrated.allUses analysis.worlds) requirement = true
  retainedSurvival : ∀ entry frontier (argument : Calls.Argument),
    Calls.requiredUse entry frontier argument = true →
    argument.mode = .retained →
      ∃ token, Calls.parameterToken entry argument.formal = some token ∧
        ∃ world ∈ frontier, Calls.retainedBeyond token world = true
  detachMemberSeversLink : ∀ {Node : Type} [DecidableEq Node] (graph : GraphAuthority.Graph Node)
    containerView parentPath field parent acc res,
    GraphAuthority.resolveView graph containerView parentPath = some (parent, acc) →
    GraphAuthority.detachMember graph containerView parentPath field = some res →
    ∀ e ∈ res.nextGraph.edges, e.parent ≠ parent ∨ e.field ≠ field
  detachMemberMutRestoresUnique : ∀ {Node : Type} [DecidableEq Node] (graph : GraphAuthority.Graph Node)
    containerView parentPath field res,
    GraphAuthority.detachMember graph containerView parentPath field = some res →
    res.restoresNew = true →
    res.access = .mut ∧
      ∀ root ∈ res.nextGraph.roots,
        ¬ Heap.Reaches (GraphAuthority.eraseEdges res.nextGraph.edges) [root.object] res.object
  detachMemberSharedStaysShared : ∀ {Node : Type} [DecidableEq Node] (graph : GraphAuthority.Graph Node)
    containerView parentPath field parent acc edge res,
    GraphAuthority.resolveView graph containerView parentPath = some (parent, acc) →
    graph.edges.find? (fun e => decide (e.parent = parent ∧ e.field = field)) = some edge →
    edge.member.access = .shared →
    GraphAuthority.detachMember graph containerView parentPath field = some res →
    res.access = .shared ∧ res.restoresNew = false
  detachMemberRefNoEscalate : ∀ {Node : Type} [DecidableEq Node] (graph : GraphAuthority.Graph Node)
    containerView parentPath field parent acc edge res,
    GraphAuthority.resolveView graph containerView parentPath = some (parent, acc) →
    graph.edges.find? (fun e => decide (e.parent = parent ∧ e.field = field)) = some edge →
    (edge.member.access = .ref ∨ edge.member.access = .immutable) →
    GraphAuthority.detachMember graph containerView parentPath field = some res →
    res.access.writes = false ∧ res.restoresNew = false
  detachMemberRequiresWritable : ∀ {Node : Type} [DecidableEq Node] (graph : GraphAuthority.Graph Node)
    containerView parentPath field parent acc,
    GraphAuthority.resolveView graph containerView parentPath = some (parent, acc) →
    acc.writes = false →
    GraphAuthority.detachMember graph containerView parentPath field = none

structure EntryGuarantees : Prop where
  physical : ∀ (frozen : CoreEntry.Frozen) entry object,
    entry ∈ frozen.snapshots →
    (object ∈ entry.objects ↔ ∃ root ∈ entry.roots, Identity.Reach frozen.heap root.object object)
  parameter : ∀ actual heap arguments summary result formal selection,
    CoreSummary.checkAtEntry actual heap arguments summary = .ok result →
    CoreSummary.Reference.parameter formal selection ∈ CoreSummary.references summary →
    ∃ roots, (formal, roots) ∈ arguments ∧
      ∃ root ∈ roots, Identity.Reach heap root.object (actual.parameter formal selection).object
  substitution : ∀ actual frozen summary result,
    CoreSummary.check actual frozen summary = .ok result →
      CoreSummary.InputFacts actual frozen summary ∧ result = CoreSummary.instantiate actual summary

structure EffectGuarantees : Prop where
  residualEffects : ∀ (boundary : CoreBoundary.Boundary) handledEffect effect,
    effect ∈ (CoreBoundary.handled boundary handledEffect).effects ↔
      (effect ∈ boundary.body.effects ∧ effect ≠ handledEffect) ∨
        effect ∈ boundary.handler.effects ∨ effect ∈ boundary.cleanup.effects
  environments : ∀ (boundary : CoreBoundary.Boundary) activation scope srcInst,
    srcInst ∈ boundary.handlerEnvironment ++ boundary.cleanupEnvironment →
    allocatedIn activation scope srcInst = false →
    CoreBoundary.outward boundary activation scope = CoreBoundary.state boundary
  fnRevokesScopedWrites : ∀ (authority next : Integrated.World) opScope id path resolved,
    CoreBoundary.completeFnOp authority opScope = some next →
    Integrated.resolve next path = some resolved →
    id ∈ Integrated.scopedWrites authority authority.scope →
    id ∈ resolved.binding.dependencies →
      Integrated.live resolved = false
  fnEndsDependentHolds : ∀ (authority next : Integrated.World) opScope hold,
    CoreBoundary.completeFnOp authority opScope = some next →
    hold ∈ next.holds →
    hold.token ∈ Integrated.scopeClosure authority
      (Integrated.scopedWrites authority authority.scope) →
      hold.active = false
  fnPreservesNonScoped : ∀ (authority next : Integrated.World) opScope id token,
    CoreBoundary.completeFnOp authority opScope = some next →
    Integrated.lookupToken authority id = some token →
    token.scopedHold = false →
      Integrated.lookupToken next id = some token
  validHandlerArm : ∀ (opKind : CoreBoundary.OpKind) armHasCtlPrefix,
    CoreBoundary.validHandlerArm opKind armHasCtlPrefix = true ↔
      decide (opKind = .algebraicCtl) = armHasCtlPrefix
  absorbPanicIsolated : ∀ pureSources body outerEnv usesOuterCtlHandler capturesMustConsume,
    CoreBoundary.absorbPanicAdmissible pureSources body outerEnv usesOuterCtlHandler capturesMustConsume = true →
      Summary.isPure pureSources body = true ∧
      (∀ o ∈ outerEnv, isPureInstance pureSources o = true) ∧
      usesOuterCtlHandler = false ∧
      capturesMustConsume = false
  deriveRejectsOuterCtl : ∀ usesOuterCtl hasUnhandledCtl,
    CoreBoundary.deriveCallbackAdmissible usesOuterCtl hasUnhandledCtl = true ↔
      usesOuterCtl = false ∧ hasUnhandledCtl = false

structure DraftGuarantees : Prop where
  preparedRoot : ∀ (shape : Draft.RootShape) value input start,
    Draft.prepareRoot shape value input = .ok start →
    ∃ tag root cell, shape.objectTag = some tag ∧ value = .reference root ∧
      Draft.lookup input.pool root = some cell ∧ cell.storage.tag = tag ∧
      Draft.prepare { input with root } = some start
  prefixes : ∀ (input : Draft.Input) recipe analysis,
    Draft.checkRecipe input recipe = some analysis →
    ∃ start commands, Draft.prepare input = some start ∧ Draft.lowerRecipe start recipe = some commands ∧
      ∀ middle, Draft.Prefix commands start middle →
        Draft.WorldInvariant input middle ∧ Draft.SourcesCovered middle.memory input.sources ∧
    ∀ event ∈ middle.events, Draft.Fact.event event.kind event.srcInst.source ∈ analysis.facts
  publication : ∀ (input : Draft.Input) start program finish published,
    Draft.prepare input = some start → Draft.Trace program start finish → finish.output = some published →
    published.access = .immutable ∧ finish.active = false ∧
      (∀ command, Draft.step command finish = none) ∧ ∃ cell, finish.memory published.object = some cell
  outsideFrame : ∀ (input : Draft.Input) start program finish observation next actualEvents actualEffects footprint srcInst,
    Draft.prepare input = some start → Draft.Trace program start finish →
    Draft.step (.outsideOp observation) finish = some next →
    Draft.OutsideConforms observation actualEvents actualEffects footprint →
    srcInst ∈ footprint.roots ++ footprint.environments ++ footprint.escaping →
      srcInst.object ∉ finish.draftObjects

structure ScopedGuarantees : Prop where
  resourceNoPlainOrSharedCopy : ∀ (world : Integrated.World) resolved mode scope,
    resolved.grant.resource = true → (mode.access = .immutable ∨ mode.access = .shared) →
      Integrated.receiving world resolved mode scope = false
  resourceNoRetain : ∀ (accessCheck : Integrated.AccessCheck),
    Integrated.authorized accessCheck = true → accessCheck.rule = .retain →
      accessCheck.resolved.grant.resource = false
  resourceHandoffExclusive : ∀ (world next : Integrated.World) source destination resolved,
    Integrated.checkAtom (.handoff source destination) world = .ok next →
    Integrated.resolve world ⟨source, []⟩ = some resolved →
      (∀ dep ∈ resolved.binding.dependencies, (Integrated.lookupToken next dep).any Integrated.Token.active = false) ∧
        ∃ fresh, Integrated.lookupToken next world.nextToken = some fresh ∧
          fresh.qualified = true ∧ fresh.active = true ∧ fresh.region = resolved.pointer
  scopedRejectsEscape : ∀ (world : Integrated.World) resolved mode scope,
    resolved.binding.isScoped = true →
      Integrated.eligibleHandoff world resolved = false ∧
        Integrated.receiving world resolved mode scope = false
  scopedNoRetain : ∀ (accessCheck : Integrated.AccessCheck),
    Integrated.authorized accessCheck = true → accessCheck.rule = .retain →
      accessCheck.resolved.binding.isScoped = false
  scopedRejectsReassignment : ∀ (world : Integrated.World) source destination target,
    Integrated.lookupBinding world destination = some target →
    target.isScoped = true →
      Integrated.transfer world (.assign ⟨source, []⟩ destination) = none
  scopeExitDeactivatesInner : ∀ (world next : Integrated.World) frame perm,
    Integrated.checkAtom .leaveScope world = .ok next →
    world.frames.head? = some frame →
    perm ∈ next.bindings →
    frame.parentScope < perm.scope →
      perm.alive = false
  deferBody : ∀ (body : Integrated.DeferBodyContract),
    Integrated.validDeferBody body = true ↔
      body.returnsUnit = true ∧ body.hasUnhandledCtl = false ∧
      body.escapesControlFlow = false ∧ body.handlersPrecededDefer = true
  singleCapturerNoSecondWriter : ∀ act scope capId obj handles h,
    Integrated.singleCapturerExitUnique act scope obj capId handles = true →
    h ∈ handles → obj ∈ h.reachable → h.id = capId
  singleCapturerZeroOutsideRefs : ∀ act scope capId obj handles outer,
    Integrated.singleCapturerExitUnique act scope obj capId handles = true →
    outer ∈ handles → outer.isExitingClosure = false →
    (∀ c ∈ handles, c.id = capId → c.isExitingClosure = true) →
    obj ∉ outer.reachable
  twoCapturersRejectUnique : ∀ act scope c1 c2 obj handles h2,
    h2 ∈ handles → h2.id = c2 → c1 ≠ c2 → obj ∈ h2.reachable →
    Integrated.singleCapturerExitUnique act scope obj c1 handles = false

structure VisibilityGuarantees : Prop where
  subScopeAndPkgScopeBoundary :
    VisibilityModel.visibleFrom .pubExport .samePkg = true ∧
    VisibilityModel.visibleFrom .pubExport .externalPkg = true ∧
    VisibilityModel.representationTransparent .pubExport .subScope .sameScope = true ∧
    VisibilityModel.representationTransparent .pubExport .subScope .samePkg = false ∧
    VisibilityModel.representationTransparent .pubExport .subScope .externalPkg = false ∧
    VisibilityModel.representationTransparent .pubExport .pkgScope .sameScope = true ∧
    VisibilityModel.representationTransparent .pubExport .pkgScope .samePkg = true ∧
    VisibilityModel.representationTransparent .pubExport .pkgScope .externalPkg = false ∧
    VisibilityModel.fieldAccessible .pubExport .transparent .transparent .externalPkg = true ∧
    VisibilityModel.fieldAccessible .pubExport .transparent .subScope .externalPkg = false ∧
    VisibilityModel.fullyAccessible .pubExport .transparent [.transparent, .subScope] .externalPkg = false
  signatureVisibility : ∀ (decl : VisibilityModel.DeclarationVisibility) refs,
    VisibilityModel.signatureWellFormed decl refs = true ↔
      ∀ ref ∈ refs, decl.effective.rank ≤ ref.effective.rank
  topLevelPurity :
    VisibilityModel.validTopLevelBinding .pureConst = true ∧
    VisibilityModel.validTopLevelBinding .metaConst = true ∧
    VisibilityModel.validTopLevelBinding .mutableOrLiveState = false
  closedSumExhaustiveness : ∀ (s : VisibilityModel.SumDef) ctx covered,
    VisibilityModel.canMatchVariants s ctx = true → (∀ v ∈ s.variants, v ∈ covered) →
      VisibilityModel.exhaustiveMatch s ctx covered false = true ∧
        VisibilityModel.exhaustiveMatch s ctx covered true = false
  subScopeSumBlocksOutsideMatch : ∀ (s : VisibilityModel.SumDef) ctx covered hasWildcard,
    s.rep = .subScope → ctx ≠ .sameScope →
      VisibilityModel.exhaustiveMatch s ctx covered hasWildcard = false
  pkgAnchorIsolation :
    VisibilityModel.visibleFrom .pubPkg (VisibilityModel.importContext .pkg) = true ∧
    VisibilityModel.visibleFrom .pubPkg (VisibilityModel.importContext .std) = false ∧
    VisibilityModel.visibleFrom .pubPkg (VisibilityModel.importContext .externalDep) = false ∧
    VisibilityModel.validDependencyMountName "pkg" = false ∧
    VisibilityModel.validDependencyMountName "std" = false
  enclosingSubCapsVisibility : ∀ moduleHasPub (enclosingSubs : List VisibilityModel.Visibility) declVis subVis,
    subVis ∈ enclosingSubs →
      VisibilityModel.Visibility.le (VisibilityModel.pathVisibility moduleHasPub enclosingSubs declVis) subVis = true

structure CallableMatchGuarantees : Prop where
  reflexive : ∀ (pureSources : List Source) (s : Summary), s.subsumes pureSources s = true
  transitive : ∀ (pureSources : List Source) (a b c : Summary),
    b.subsumes pureSources a = true → c.subsumes pureSources b = true → c.subsumes pureSources a = true
  pureMatchesReturns : ∀ (pureSources : List Source) (actual expected : Summary),
    actual.isPure pureSources = true →
      (expected.subsumes pureSources actual = true ↔
        (∀ o ∈ actual.rootReturn, o ∈ expected.rootReturn) ∧
        (∀ o ∈ actual.contained, o ∈ expected.contained))
  retainedStrict : ∀ (pureSources : List Source) (expected actual : Summary) (o : SourceInstance),
    o ∈ actual.retained → expected.subsumes pureSources actual = true → o ∈ expected.retained
  instantiationMonotone : ∀ (pureSources : List Source) (expected actual : CoreSummary.Template) (call : CoreSummary.CallInstance),
    expected.subsumes pureSources actual = true →
      (CoreSummary.instantiate call expected).subsumes pureSources (CoreSummary.instantiate call actual) = true
  exactRejectsExcessWrite : ∀ (pureSources : List Source) (declared actual : Summary) (o : SourceInstance),
    o ∈ declared.writes → o ∉ actual.writes →
      Summary.exactSignature pureSources declared actual = false
  exactRejectsExcessRetained : ∀ (pureSources : List Source) (declared actual : Summary) (o : SourceInstance),
    o ∈ declared.retained → o ∉ actual.retained →
      Summary.exactSignature pureSources declared actual = false
  exactRejectsMissingEnvironment : ∀ (pureSources : List Source) (declared actual : Summary) (o : SourceInstance),
    isPureInstance pureSources o = false → o ∈ actual.createdEnvironments → o ∉ declared.createdEnvironments →
      Summary.exactSignature pureSources declared actual = false
  exactRejectsMissingLiveRead : ∀ (pureSources : List Source) (declared actual : Summary) (o : SourceInstance),
    isPureInstance pureSources o = false → o ∈ actual.namedReads → o ∉ declared.namedReads →
      Summary.exactSignature pureSources declared actual = false
  paramModeNoWriteForgery : ∀ (actual expected : ParameterMode),
    callableParamModeFits actual expected = true → actual.access.writes = true →
      expected.access.writes = true
  linearCannotSatisfyReusable : CallableLinearity.linear.fits .reusable = false
  liveBorrowBlocksPlainDetach : ∀ (actual : CallableStateSpec),
    (actual.level = .upRef ∨ actual.level = .upMut ∨ actual.level = .up ∨ actual.level = .open) →
      actual.fits { level := .pure, detach := true } = false
  pureCapturesNoEnv : ∀ pureSources localClosures escapingCalleeEnvs,
    (∀ c ∈ localClosures, ∀ o ∈ c.captures, isPureInstance pureSources o = true) →
    (∀ b ∈ escapingCalleeEnvs, b = false) →
    requiresEnvClause pureSources localClosures escapingCalleeEnvs = false
  nonEscapingClosuresNoEnv : ∀ pureSources localClosures escapingCalleeEnvs,
    (∀ c ∈ localClosures, c.escapesViaReturn = false ∧ c.escapesViaPublish = false) →
    (∀ b ∈ escapingCalleeEnvs, b = false) →
    requiresEnvClause pureSources localClosures escapingCalleeEnvs = false
  escapingLiveRequiresEnv : ∀ pureSources localClosures escapingCalleeEnvs c o,
    c ∈ localClosures → o ∈ c.captures → isPureInstance pureSources o = false →
    (c.escapesViaReturn = true ∨ c.escapesViaPublish = true) →
    requiresEnvClause pureSources localClosures escapingCalleeEnvs = true
  calleeEnvPropagates : ∀ pureSources localClosures escapingCalleeEnvs,
    true ∈ escapingCalleeEnvs →
    requiresEnvClause pureSources localClosures escapingCalleeEnvs = true
  envSubtypingRejectsPure :
    CallableStateSpec.fits { level := .pure, hasEnv := true } { level := .pure, hasEnv := false } = false
  namedFnPrefixExact : ∀ (declared : DeclPrefix) (obs : FnDeclObligations),
    validNamedFnPrefix declared obs = true ↔
      (declared = .shared ∧
        ((∃ m ∈ obs.paramModes, m = .retained) ∨ (∃ u ∈ obs.upCaptures, u.access = .shared))) ∨
      (declared = .mut ∧
        (∀ m ∈ obs.paramModes, m ≠ .retained) ∧ (∀ u ∈ obs.upCaptures, u.access ≠ .shared) ∧
        ((∃ m ∈ obs.paramModes, m = .mutable) ∨
          (∃ u ∈ obs.upCaptures, u.access = .mut ∨ u.replaceable = true) ∨
          obs.viaRootWrites = true)) ∨
      (declared = .ref ∧
        (∀ m ∈ obs.paramModes, m ≠ .retained) ∧ (∀ u ∈ obs.upCaptures, u.access ≠ .shared) ∧
        (∀ m ∈ obs.paramModes, m ≠ .mutable) ∧
        (∀ u ∈ obs.upCaptures, u.access ≠ .mut ∧ u.replaceable = false) ∧
        obs.viaRootWrites = false ∧
        ((∃ m ∈ obs.paramModes, m = .observe) ∨
          (∃ u ∈ obs.upCaptures, u.access = .ref) ∨
          obs.hasLiveBareUp = true)) ∨
      (declared = .plain ∧
        (∀ m ∈ obs.paramModes, m ≠ .retained ∧ m ≠ .mutable ∧ m ≠ .observe) ∧
        (∀ u ∈ obs.upCaptures, u.access ≠ .shared ∧ u.access ≠ .mut ∧ u.replaceable = false ∧ u.access ≠ .ref) ∧
        obs.viaRootWrites = false ∧ obs.hasLiveBareUp = false)
  notWritableSound : ∀ (t : TypeShape),
    isWritable t = false → ¬ HasWritablePath t ∧ ¬ HasLiveCallableEnv t ∧ carriesInherentLive t = false
  refUnionNoWrites : ∀ (sources : List Access),
    ∀ acc ∈ refUnionReturnAccess sources, acc.writes = false
  refUnionPreservesImmutable : ∀ (sources : List Access),
    (∀ s ∈ sources, s = .immutable) →
    ∀ acc ∈ refUnionReturnAccess sources, acc = .immutable
  refUnionLiveAttenuates : ∀ (sources : List Access) (s : Access),
    s ∈ sources → s ≠ .immutable → .ref ∈ refUnionReturnAccess sources
  viaCoercionViaToPlainIff : ∀ (actualAxes expectedAxes : List ViaAxisMode),
    viaReturnCoercionFits .via .plain actualAxes expectedAxes = true ↔
      actualAxes.length = expectedAxes.length ∧
        ∀ pair ∈ actualAxes.zip expectedAxes, pair.1 = .via → pair.2 = .plain
  viaDomainPureInstantiation : ∀ (Sig : Type) (subsumes : Sig → Sig → Bool)
    (actualAxes expectedAxes : List ViaAxisMode) (expectedSig : Sig)
    (domain : List (List ViaAxisMode × Sig)),
    viaDomainSubsumes subsumes [(expectedAxes, expectedSig)] domain = true →
    viaAxesAllPlain actualAxes expectedAxes = true →
    viaReturnCoercionFits .via .plain actualAxes expectedAxes = true ∧
      ∃ actualSig, (expectedAxes, actualSig) ∈ domain ∧ subsumes expectedSig actualSig = true

structure CtlGuarantees : Prop where
  projectedCtlRejected : ∀ (st : CoreCtl.LinearState) targetId,
    CoreCtl.consumeLinear st targetId true = none
  doubleCtlRejected : ∀ (st next : CoreCtl.LinearState) targetId anyProjected,
    CoreCtl.consumeLinear st targetId false = some next →
      CoreCtl.consumeLinear next targetId anyProjected = none
  unarmedBlocksUnhandledCtl : ∀ (st : CoreCtl.LinearState) entry,
    entry ∈ st.entries → entry.consumed = false → entry.armedDefer = none →
      CoreCtl.canCrossUnhandledCtl st = false
  unconsumedBlocksExit : ∀ (st : CoreCtl.LinearState) entry,
    entry ∈ st.entries → entry.consumed = false →
      CoreCtl.canExitLinearScope st = false
  armedDischargedOnExit : ∀ (st : CoreCtl.LinearState),
    CoreCtl.canCrossUnhandledCtl st = true →
      CoreCtl.canExitLinearScope (CoreCtl.runArmedDefers st) = true
  sharedForbidsDowngradeAcrossEffect : ∀ (paramMode : Integrated.ParameterMode),
    (paramMode = .mutable ∨ paramMode = .observe) →
      CoreCtl.canPassSharedAs .shared paramMode true = false
  noCtlParamRejectsCtl : ∀ noCtlParams argIdx,
    argIdx ∈ noCtlParams →
      CoreCtl.checkNoCtlCall noCtlParams argIdx true = false
  ctlForbidsScopedBorrow : ∀ (mode : Integrated.ParameterMode) (entry : CoreCtl.LinearEntry),
    CoreCtl.canScopedBorrow .ctlContinuation mode entry = false
  userLinearForbidsSharedBorrow : ∀ (entry : CoreCtl.LinearEntry),
    CoreCtl.canScopedBorrow .userLinear .retained entry = false
  nonConsumingDeferCannotArm : ∀ (st : CoreCtl.LinearState) targetId deferScope,
    CoreCtl.armDeferIfConsumes st targetId deferScope false = none
  returnAfterDeferRejected : ∀ (st armed : CoreCtl.LinearState) targetId deferScope,
    CoreCtl.armDefer st targetId deferScope = some armed →
      CoreCtl.canReturnAfterDefer armed targetId = false
  conditionalTargetExact : ∀ (paths : List (List Nat)) owner,
    CoreCtl.conditionalTarget paths = some owner →
      paths ≠ [] ∧ ∀ path ∈ paths, path = [owner]
  transferDisarmsCleanup : ∀ (st next : CoreCtl.LinearState) targetId,
    CoreCtl.consumeLinear st targetId false = some next →
      ∀ e ∈ next.entries, e.id = targetId → CoreCtl.runsConditional e = false
  memberTransferExact : ∀ (st next : CoreCtl.LinearState) reserved complete,
    CoreCtl.finishMembers st reserved complete = some next →
      next.entries = st.entries.map (fun e =>
        if complete && reserved.contains e.id then { e with consumed := true } else e)

structure JoinGuarantees : Prop where
  allPairs : ∀ (α : Type) (rel : α → α → Prop) (tree : StructuredJoin.Fork α),
    StructuredJoin.compatible rel tree ↔ (StructuredJoin.slots tree).Pairwise rel
  activatedEffects : ∀ tree, (StructuredJoin.activated tree).effects =
    (StructuredJoin.slots tree).flatMap SummaryOf.effects
  slotOrder : ∀ (ε α : Type) (tree : StructuredJoin.Fork (Except ε α)),
    StructuredJoin.collect tree = StructuredJoin.ordered (StructuredJoin.slots tree)
  transferOnce : ∀ claims before after,
    StructuredJoin.transfer claims before = some after →
      claims.Nodup ∧ (∀ id ∈ claims, StructuredJoin.live before id) ∧
        ∀ id, StructuredJoin.live after id → id ∉ claims ∧ StructuredJoin.live before id
  earlyExit : ∀ (world : ResultInspection.World) root sibling,
    world.constructors.find? (·.path.isEmpty) = some root →
    (root.tag = "Err" ∨ root.tag = "None") →
    sibling ∈ world.pending →
    sibling ∉ world.constructors.filterMap ResultInspection.Constructor.obligation →
    ResultInspection.canPropagate world = false

structure StackEscapeGuarantees : Prop where
  joinMasksAny : StackEscape.MemDomain.stack.join .any = .any ∧ StackEscape.MemDomain.any.join .stack = .any
  joinMasksNonScalar : ∀ (d : StackEscape.MemDomain), d ≠ .stack → d ≠ .scalar →
    StackEscape.MemDomain.stack.join d = .any
  naiveDomainCheckUnsound :
    (StackEscape.mergedStackFn.domainOf 3 != .stack) = true ∧
    (∃ st0, StackEscape.ValidEntryState StackEscape.mergedStackFn st0 ∧
      StackEscape.Returns {} StackEscape.mergedStackFn st0 .stackFrame) ∧
    StackEscape.verifyStackEscape {} StackEscape.mergedStackFn = false
  liveBlocksExact : ∀ (fn : StackEscape.MirFn) b, b ∈ StackEscape.liveBlocks fn ↔ StackEscape.CfgReach fn b
  mayBeStackExact : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn) f,
    f ∈ StackEscape.mayBeStackFacts prog fn ↔ Derives (StackEscape.stackRules prog fn) f
  mayBeStackLeast : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn) facts,
    Closed (StackEscape.stackRules prog fn) facts →
    ∀ f ∈ StackEscape.mayBeStackFacts prog fn, f ∈ facts
  returnSound : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn) st0 v,
    StackEscape.verifyStackEscape prog fn = true → fn.sretBytes = 0 →
    StackEscape.ValidEntryState fn st0 → StackEscape.Returns prog fn st0 v →
    v = .nonStack
  managedGcStoreSound : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn)
    st0 st blk prefixInsts suffixInsts dst val,
    StackEscape.verifyManagedGcStores prog fn = true → fn.policy.isStrict = false →
    fn.sretBytes = 0 → StackEscape.ValidEntryState fn st0 →
    StackEscape.ReachState prog fn st0 st → fn.blocks[st.pc]? = some blk →
    blk.insts = prefixInsts ++ (dst, .gcStore val) :: suffixInsts →
    (StackEscape.execInsts fn.policy prefixInsts st.regs st.slots).1 val = .nonStack
  branchMergePropagates : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn)
    bFrom bMerge rStack pMerge blkFrom blkMerge args,
    StackEscape.CfgReach fn bFrom → fn.blocks[bFrom]? = some blkFrom →
    blkFrom.term = .jump bMerge args → fn.blocks[bMerge]? = some blkMerge →
    (rStack, pMerge) ∈ args.zip blkMerge.params →
    .reg rStack ∈ StackEscape.mayBeStackFacts prog fn →
    .reg pMerge ∈ StackEscape.mayBeStackFacts prog fn
  slotStoreLoadPropagates : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn)
    bStore bLoad s v dst dStore blkStore blkLoad,
    StackEscape.CfgReach fn bStore → fn.blocks[bStore]? = some blkStore →
    (dStore, .stackStore s v) ∈ blkStore.insts →
    StackEscape.CfgReach fn bLoad → fn.blocks[bLoad]? = some blkLoad →
    (dst, .stackLoad s) ∈ blkLoad.insts →
    .reg v ∈ StackEscape.mayBeStackFacts prog fn →
    .slot s ∈ StackEscape.mayBeStackFacts prog fn ∧ .reg dst ∈ StackEscape.mayBeStackFacts prog fn
  sretInvokePropagates : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn)
    bCall cid normal unwind bufReg resReg blkCall blkNormal args,
    StackEscape.CfgReach fn bCall → fn.blocks[bCall]? = some blkCall →
    blkCall.term = .invoke (.fnCall cid) args normal unwind true →
    prog.calleeHasSret cid = true → args.getLast? = some bufReg →
    fn.blocks[normal]? = some blkNormal → blkNormal.params.head? = some resReg →
    .reg bufReg ∈ StackEscape.mayBeStackFacts prog fn →
    .reg resReg ∈ StackEscape.mayBeStackFacts prog fn
  sretNonzeroPermits : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn),
    fn.sretBytes > 0 → StackEscape.verifyStackEscape prog fn = true
  strictBoxF64Taints : ∀ (prog : StackEscape.MirProg) (fn : StackEscape.MirFn) bid dst blk,
    fn.policy.isStrict = true → StackEscape.CfgReach fn bid → fn.blocks[bid]? = some blk →
    (dst, .boxF64) ∈ blk.insts → .reg dst ∈ StackEscape.mayBeStackFacts prog fn
  strictArenaForbids : ∀ (fn : StackEscape.MirFn) bid dst blk inst,
    StackEscape.verifyStrictArenaInsts fn = true → fn.policy = .strictArena →
    StackEscape.CfgReach fn bid → fn.blocks[bid]? = some blk →
    (dst, inst) ∈ blk.insts → inst ≠ .boxF64 ∧ inst ≠ .stackCompositeInit

structure PassSoundnessGuarantees : Prop where
  sroaSound : ∀ origin extInit ops,
    PassSoundness.originIsFresh origin = true →
    PassSoundness.opsNoEscape ops = true →
    PassSoundness.evalSroa origin extInit ops = PassSoundness.evalHeap origin extInit ops
  sroaRedlineEscaping : ∃ origin extInit ops,
    PassSoundness.originIsFresh origin = true ∧
    PassSoundness.opsNoEscape ops = false ∧
    PassSoundness.evalSroa origin extInit ops ≠ PassSoundness.evalHeap origin extInit ops
  sroaRedlineMerged : ∃ origin extInit ops,
    PassSoundness.originIsFresh origin = false ∧
    PassSoundness.opsNoEscape ops = true ∧
    PassSoundness.evalSroa origin extInit ops ≠ PassSoundness.evalHeap origin extInit ops
  specializeCtlSound : ∀ h usedOps outer body,
    PassSoundness.coversExposed usedOps body →
    PassSoundness.evalCtl (PassSoundness.pruneAndDemoteActive h usedOps :: outer) body =
      PassSoundness.evalCtl (h :: outer) body
  specializeCtlRedlinePruned : ∃ h usedOps body,
    ¬ PassSoundness.coversExposed usedOps body ∧
    PassSoundness.evalCtl [PassSoundness.pruneAndDemoteActive h usedOps] body ≠
      PassSoundness.evalCtl [h] body
  specializeCtlRedlineDemoted : ∃ arm body,
    arm.isStackful = true ∧
    PassSoundness.evalCtl [{ tier := .fast, arms := [arm] }] body ≠
      PassSoundness.evalCtl [{ tier := .stackful, arms := [arm] }] body
  specializeCtlRedlineInner : ∃ outerH innerH body,
    (PassSoundness.lookupArm innerH.arms 0).isSome = true ∧
    PassSoundness.evalCtl [outerH] body ≠ PassSoundness.evalCtl [innerH, outerH] body
  deriveTier1Sound : ∀ h b obs,
    obs.observeBaseNormal = false → obs.observeBaseUnwind = false → b.mutatesChild = false →
    PassSoundness.evalDeriveInPlace h b obs = PassSoundness.evalDeriveCoW h b obs
  deriveTier2Sound : ∀ h b obs,
    b.mutatesChild = false →
    PassSoundness.evalDeriveShallowCopy h b obs = PassSoundness.evalDeriveCoW h b obs
  deriveRedlineUnwind : ∃ h b obs,
    obs.observeBaseNormal = false ∧ obs.observeBaseUnwind = true ∧ b.mutatesChild = false ∧
    PassSoundness.evalDeriveInPlace h b obs ≠ PassSoundness.evalDeriveCoW h b obs
  deriveRedlineChild : ∃ h b obs,
    obs.observeBaseNormal = false ∧ obs.observeBaseUnwind = false ∧ b.mutatesChild = true ∧
    PassSoundness.evalDeriveInPlace h b obs ≠ PassSoundness.evalDeriveCoW h b obs ∧
    PassSoundness.evalDeriveShallowCopy h b obs ≠ PassSoundness.evalDeriveCoW h b obs
  deriveRedlineLoopOuter : ∃ baseInit,
    PassSoundness.loopOuterDeriveInPlace baseInit ≠ PassSoundness.loopOuterDeriveCoW baseInit

structure LayoutGuarantees : Prop where
  alignUpDivisible : ∀ offset align, Layout.effAlign align ∣ Layout.alignUp offset align
  alignUpMinimal : ∀ offset align m, offset ≤ m → Layout.effAlign align ∣ m →
    Layout.alignUp offset align ≤ m
  alignUpCheckedNoOverflow : ∀ offset align maxVal r,
    Layout.alignUpChecked offset align maxVal = some r →
    r ≤ maxVal ∧ offset ≤ r ∧ Layout.effAlign align ∣ r
  bvAlignUpMaskEq : ∀ {w k : Nat}, k < w → ∀ (pos : BitVec w),
    pos.toNat + (2 ^ k - 1) < 2 ^ w →
    (Layout.bvAlignUpMask pos (BitVec.ofNat w (2 ^ k))).toNat = Layout.alignUp pos.toNat (2 ^ k)
  fieldsAligned : ∀ fields attrs i (hi : i < fields.length),
    Layout.fieldEffAlign attrs fields[i] ∣ (Layout.layoutFields fields attrs).offsets[i]!
  fieldsNonOverlapping : ∀ fields attrs i j (hi : i < fields.length) (hj : j < fields.length),
    i < j →
    (Layout.layoutFields fields attrs).offsets[i]! + fields[i].size ≤
      (Layout.layoutFields fields attrs).offsets[j]!
  fieldsInBounds : ∀ fields attrs i (hi : i < fields.length),
    (Layout.layoutFields fields attrs).offsets[i]! + fields[i].size ≤
      (Layout.layoutFields fields attrs).totalSize
  totalSizeAligned : ∀ fields attrs,
    (Layout.layoutFields fields attrs).totalAlign ∣ (Layout.layoutFields fields attrs).totalSize
  packedLeNatural : ∀ fields,
    (Layout.layoutFields fields { isPacked := true }).totalSize ≤
      (Layout.layoutFields fields {}).totalSize
  checkedLayoutSound : ∀ fields attrs maxVal L,
    Layout.layoutFieldsChecked fields attrs maxVal = some L →
    L = Layout.layoutFields fields attrs ∧ L.totalSize ≤ maxVal
  wrapCancel : ∀ w a b, a < 2 ^ w → b < 2 ^ w → Layout.wrapSub w (Layout.wrapAdd w a b) b = a
  pageAlignBounds : ∀ addr,
    Layout.pageAlignDown addr ≤ addr ∧ addr ≤ Layout.pageAlignUp addr ∧
    4096 ∣ Layout.pageAlignDown addr ∧ 4096 ∣ Layout.pageAlignUp addr ∧
    Layout.pageAlignUp addr - Layout.pageAlignDown addr ≤ 4096
  fixedArrayBounds : ∀ elemSize elemAlign count i, i < count →
    let stride := Layout.fixedArrayStride elemSize elemAlign
    Layout.effAlign elemAlign ∣ (i * stride) ∧
    i * stride + elemSize ≤ (i + 1) * stride ∧
    i * stride + elemSize ≤ count * stride
  redlineNonPow2Bitmask : (Layout.bvAlignUpMask (4#32) (3#32)).toNat ≠ Layout.alignUp 4 3
  redlineUncheckedU32Wrap :
    let pos : BitVec 32 := BitVec.ofNat 32 (2 ^ 32 - 3)
    (Layout.bvAlignUpMask pos (8#32)).toNat < pos.toNat ∧
    Layout.alignUpChecked (2 ^ 32 - 3) 8 (2 ^ 32 - 1) = none
  redlineUnalignedField :
    let f0 : Layout.FieldSpec := { size := 1, align := 1 }
    let f1 : Layout.FieldSpec := { size := 4, align := 4 }
    let natural := Layout.layoutFields [f0, f1] {}
    let packed := Layout.layoutFields [f0, f1] { isPacked := true }
    natural.offsets = [0, 4] ∧ packed.offsets = [0, 1] ∧ ¬ (4 ∣ packed.offsets[1]!)

structure Guarantees : Prop where
  solver : SolverGuarantees
  provenance : ProvenanceGuarantees
  referenceProvenance : ReferenceProvenanceGuarantees
  composition : CompositionGuarantees
  access : AccessGuarantees
  entry : EntryGuarantees
  callableMatch : CallableMatchGuarantees
  effects : EffectGuarantees
  ctl : CtlGuarantees
  joins : JoinGuarantees
  draft : DraftGuarantees
  scopedClose : ScopedGuarantees
  visibility : VisibilityGuarantees
  stackEscape : StackEscapeGuarantees
  passSoundness : PassSoundnessGuarantees
  layout : LayoutGuarantees

theorem verified : Guarantees where
  solver := by
    constructor
    intro α inst rules
    exact ⟨solve_closed, solve_grounded, solve_nodup, fun _ => solve_least⟩
  provenance := {
    resolved := fun _ _ _ => Provenance.verified_program
    erasedMachine := fun _ _ _ _ => Provenance.verified_machine
    erasedProgress := fun _ _ _ _ _ _ _ => Provenance.machine_progress
  }
  referenceProvenance := ⟨fun _ _ _ _ => provenance_coverage,
    fun _ _ => ProvenanceIdentity.trace_invariant, fun _ _ _ => ProvenanceIdentity.cfg_entry_can_freeze⟩
  composition := {
    entryFootprint := fun _ _ _ _ => Provenance.prepared_outside_roots
    summary := fun _ _ _ _ _ _ => Provenance.summarize_sound
    cleanupOrder := Provenance.cleanupRoute_lifo
    cleanupContinuation := fun _ _ _ _ _ _ _ => Provenance.cleanupRoute_call_continuation
    cleanupHandler := Provenance.later_handler_does_not_replace_saved_cleanup
    draftHeap := fun _ _ _ _ _ => Draft.stored_reference_in_physical_heap
    transfer := fun _ _ _ _ _ _ _ => Provenance.handoff_subgraph_isolated
  }
  access := ⟨fun _ _ _ _ => Calls.every_prefix_authorized, fun _ _ => Calls.source_progress,
    fun _ _ _ _ => Integrated.handoff_preserves_identity,
    fun _ _ _ _ _ _ _ _ => Integrated.handoff_ends_derived_access,
    fun _ _ _ h hr => Calls.check_reachable_uses h hr,
    fun _ _ _ h hm => Calls.retained_mode_needs_survival h hm,
    fun _ _ _ _ _ _ _ hr hd => GraphAuthority.detachMember_severs_link hr hd,
    fun _ _ _ _ _ hd hnew => GraphAuthority.detachMember_mut_restores_unique_new hd hnew,
    fun _ _ _ _ _ _ _ _ hr hf hs hd => GraphAuthority.detachMember_shared_stays_shared hr hf hs hd,
    fun _ _ _ _ _ _ _ _ hr hf hro hd => GraphAuthority.detachMember_ref_cannot_escalate hr hf hro hd,
    fun _ _ _ _ _ _ hr hno => GraphAuthority.detachMember_requires_writable_container hr hno⟩
  entry := ⟨fun _ _ _ => CoreEntry.snapshot_objects,
    fun _ _ _ _ _ _ _ => CoreSummary.checked_at_entry_parameter_is_reachable,
    fun _ _ _ _ h => ⟨CoreSummary.checked_facts h, (CoreSummary.checked_valid h).2⟩⟩
  callableMatch := ⟨summary_subsumes_refl, fun _ _ _ _ => summary_subsumes_trans,
    fun _ _ expected hp => pure_summary_subsumes_iff hp expected,
    fun _ _ _ _ => retained_not_subsumed_by_write_only,
    fun _ _ _ call h => CoreSummary.template_subsumes_instantiate h call,
    fun _ _ _ _ hdecl hnoW => exactSignature_rejects_excess_write hdecl hnoW,
    fun _ _ _ _ hdecl hnoR => exactSignature_rejects_excess_retained hdecl hnoR,
    fun _ _ _ _ hlive hactual hmissing => exactSignature_rejects_missing_environment hlive hactual hmissing,
    fun _ _ _ _ hlive hactual hmissing => exactSignature_rejects_missing_live_read hlive hactual hmissing,
    fun _ _ h hw => callableParamModeFits_no_write_forgery h hw,
    linear_cannot_satisfy_reusable,
    fun _ h => live_borrow_cannot_satisfy_plain_detach h,
    fun _ _ _ hp hc => pure_captures_never_require_env hp hc,
    fun _ _ _ hl hc => non_escaping_closures_never_require_env hl hc,
    fun _ _ _ _ _ hc ho hlive hesc => escaping_live_closure_requires_env hc ho hlive hesc,
    fun _ _ _ hmem => callee_env_propagates hmem,
    env_subtyping_rejects_env_into_pure,
    validNamedFnPrefix_iff,
    fun _ hf => not_writable_sound hf,
    fun _ => refUnionReturn_no_writes,
    fun _ h => refUnionReturn_preserves_immutable h,
    fun _ _ hm hne => refUnionReturn_live_attenuates_to_ref hm hne,
    fun _ _ => viaReturnCoercion_via_to_plain_iff,
    fun _ _ _ _ _ _ hdom hpure => viaDomain_pure_instantiation_sound hdom hpure⟩
  effects := ⟨CoreBoundary.handled_effects_exact,
    fun _ _ _ _ => CoreBoundary.outer_environment_blocks_containment,
    fun _ _ _ _ _ _ h hr hi hd => CoreBoundary.complete_fn_op_revokes_call_binding h hr hi hd,
    fun _ _ _ _ h hl hi => CoreBoundary.complete_fn_op_ends_dependent_hold h hl hi,
    fun _ _ _ _ _ h hlook hnonTemp => CoreBoundary.complete_fn_op_preserves_non_scoped h hlook hnonTemp,
    CoreBoundary.valid_handler_arm_iff,
    fun _ _ _ _ _ h => CoreBoundary.absorb_panic_isolated h,
    CoreBoundary.derive_rejects_outer_ctl⟩
  ctl := ⟨fun _ _ => CoreCtl.projected_ctl_invocation_rejected,
    fun _ _ _ _ h => CoreCtl.double_ctl_consumption_rejected h,
    fun _ _ hm hunc hunarmed => CoreCtl.unarmed_must_consume_blocks_unhandled_ctl hm hunc hunarmed,
    fun _ _ hm hunc => CoreCtl.unconsumed_linear_blocks_exit hm hunc,
    fun _ hcross => CoreCtl.armed_entries_discharged_on_exit hcross,
    fun _ hmode => CoreCtl.shared_writer_forbids_downgrade_across_unhandled_effect hmode,
    fun _ _ hmem => CoreCtl.no_ctl_param_rejects_ctl_callback hmem,
    fun _ _ => CoreCtl.ctl_forbids_scoped_borrow,
    fun _ => CoreCtl.user_linear_forbids_shared_borrow,
    fun _ _ _ => CoreCtl.non_consuming_defer_cannot_arm,
    fun _ _ _ _ h => CoreCtl.return_after_defer_consume_rejected h,
    fun _ _ h => CoreCtl.conditional_target_exact h,
    fun _ _ _ h => CoreCtl.transfer_disarms_cleanup h,
    fun _ _ _ _ h => CoreCtl.member_transfer_exact h⟩
  joins := ⟨fun _ => StructuredJoin.all_pairs,
    StructuredJoin.effects_exact,
    fun _ _ => StructuredJoin.collect_ordered,
    fun _ _ _ h => StructuredJoin.transfer_once h,
    StructuredJoin.pending_sibling_blocks_propagation⟩
  draft := ⟨fun _ _ _ _ => Draft.prepared_root_sound, fun _ _ _ => Draft.checked_path_recipe_prefixes,
    fun _ _ _ _ _ => Draft.publication_ends_privilege,
    fun _ _ _ _ _ _ _ _ _ _ => Draft.conforming_outside_cannot_escape⟩
  scopedClose := ⟨fun _ _ _ _ hres hmode => Integrated.resource_rejects_plain_and_shared_receiving hres hmode,
    fun _ h hr => Integrated.resource_cannot_retain h hr,
    fun _ _ _ _ _ h hr => Integrated.resource_handoff_transfers_exclusively h hr,
    fun _ _ _ _ hsc => Integrated.scoped_rejects_escape hsc,
    fun _ h hr => Integrated.scoped_cannot_retain h hr,
    fun _ _ _ _ hlook hsc => Integrated.scoped_rejects_reassignment hlook hsc,
    fun _ _ _ _ h hf hp hinner => Integrated.leaveScope_deactivates_inner_binding h hf hp hinner,
    Integrated.defer_body_contract_iff,
    fun _ _ _ _ _ _ hu hm hr => Integrated.singleCapturerExitUnique_no_second_writer hu hm hr,
    fun _ _ _ _ _ _ hu hm hout hd => Integrated.singleCapturerExitUnique_zero_outside_refs hu hm hout hd,
    fun _ _ _ _ _ _ _ hm2 hid2 hne hr2 => Integrated.two_capturers_reject_unique_promotion hm2 hid2 hne hr2⟩
  visibility := ⟨VisibilityModel.subScope_and_pkgScope_boundary,
    VisibilityModel.signature_visibility_iff,
    VisibilityModel.topLevel_rejects_mutable_and_live_state,
    fun _ _ _ => VisibilityModel.closed_sum_exhaustiveness,
    fun _ _ _ _ hrep hout => VisibilityModel.subScope_sum_blocks_outside_scope_match hrep hout,
    VisibilityModel.pkg_anchor_isolates_package_visibility,
    fun _ _ _ _ hmem => VisibilityModel.enclosing_sub_caps_pathVisibility hmem⟩
  stackEscape := ⟨StackEscape.memDomain_stack_join_any_masks,
    StackEscape.memDomain_stack_join_non_scalar_masks,
    StackEscape.naive_domain_check_unsound_witness,
    StackEscape.liveBlocks_iff_cfgReach,
    StackEscape.mayBeStack_sound_and_complete,
    StackEscape.mayBeStack_least,
    fun _ _ _ _ hver hsret hentry hret => StackEscape.verifyStackEscape_sound hver hsret hentry hret,
    fun _ _ _ _ _ _ _ _ _ hver hpol hsret hentry hsteps hblk hsplit =>
      StackEscape.verifyManagedGcStores_sound hver hpol hsret hentry hsteps hblk hsplit,
    fun _ _ _ _ _ _ _ _ _ hr hb ht hm hp hs =>
      StackEscape.branch_merge_propagates_stack hr hb ht hm hp hs,
    fun _ _ _ _ _ _ _ _ _ _ hrS hbS hst hrL hbL hld hv =>
      StackEscape.stack_slot_store_load_propagates_stack hrS hbS hst hrL hbL hld hv,
    fun _ _ _ _ _ _ _ _ _ _ _ hr hb ht hcs hl hn hh hbuf =>
      StackEscape.sret_invoke_propagates_stack hr hb ht hcs hl hn hh hbuf,
    StackEscape.sret_nonzero_permits_stack_return,
    fun _ _ _ _ _ hs hr hb hi => StackEscape.strict_boxF64_taints_reg hs hr hb hi,
    fun _ _ _ _ _ hv hp hr hb hi => StackEscape.strictArena_forbids_stack_insts hv hp hr hb hi⟩
  passSoundness := ⟨PassSoundness.sroa_sound,
    PassSoundness.sroa_redline_escaping_alias_diverges,
    PassSoundness.sroa_redline_merged_origin_diverges,
    PassSoundness.specialize_ctl_prune_and_demote_sound,
    PassSoundness.specialize_ctl_redline_used_arm_pruned_diverges,
    PassSoundness.specialize_ctl_redline_stackful_arm_demoted_diverges,
    PassSoundness.specialize_ctl_redline_non_orthogonal_inner_handler_diverges,
    PassSoundness.derive_tier1_inplace_sound,
    PassSoundness.derive_tier2_shallow_copy_sound,
    PassSoundness.derive_redline_unwind_live_base_corrupted,
    PassSoundness.derive_redline_shared_child_mutated_corrupted,
    PassSoundness.derive_redline_loop_outer_base_corrupted⟩
  layout := ⟨Layout.alignUp_divisible,
    Layout.alignUp_minimal,
    Layout.alignUpChecked_no_overflow,
    fun hk pos hno => Layout.bvAlignUpMask_eq_alignUp hk pos hno,
    Layout.layoutFields_aligned,
    Layout.layoutFields_non_overlapping,
    Layout.layoutFields_in_bounds,
    Layout.layoutFields_totalSize_aligned,
    Layout.layoutFields_packed_le_natural,
    Layout.layoutFieldsChecked_sound,
    Layout.wrapAdd_sub_cancel,
    Layout.pageAlign_bounds,
    Layout.fixedArray_element_bounds,
    Layout.redline_non_pow2_bitmask_mismatch,
    Layout.redline_unchecked_u32_alignUp_wraps,
    Layout.redline_unaligned_field_breaks_alignment⟩

end AccessModel.CoreVerification
