import AccessModel.Model

namespace AccessModel

/-- These executable boundary judgments consume facts, never manufacture them. -/
def pathAccess (root : Access) (members : List Access) : Access :=
  members.foldl attenuate root

theorem path_write_requires_root (hw : (pathAccess root members).writes = true) :
    root.writes = true := by
  induction members generalizing root with
  | nil => exact hw
  | cons member rest ih =>
    exact (attenuate_write (ih hw)).1

theorem path_write_requires_members (hw : (pathAccess root members).writes = true) :
    ∀ m ∈ members, m.writes = true := by
  induction members generalizing root with
  | nil => simp
  | cons member rest ih =>
    have hfirst := attenuate_write (path_write_requires_root hw)
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hfirst.2
    · exact ih hw m hm

structure Footprint where
  roots : List SourceInstance
  environments : List SourceInstance
  escaping : List SourceInstance
  deriving Repr, DecidableEq

def allocatedIn (activation scope : Nat) (o : SourceInstance) : Bool :=
  decide (o.source.kind = .allocation) && decide (o.activation = activation) &&
    decide (o.scope = scope)

def confined (activation scope : Nat) (f : Footprint) : Bool :=
  (f.roots ++ f.environments).all (allocatedIn activation scope) && f.escaping.isEmpty

def localEvent : EventKind → Bool
  | .read | .write => true
  | _ => false

def discharge (activation scope : Nat) (f : Footprint) (events : List Event) : List Event :=
  events.filter fun e =>
    !(localEvent e.kind && allocatedIn activation scope e.srcInst && confined activation scope f)

theorem discharge_only_confined (he : e ∈ events)
    (hn : e ∉ discharge activation scope f events) :
    localEvent e.kind = true ∧ allocatedIn activation scope e.srcInst = true ∧
      confined activation scope f = true := by
  simp only [discharge, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
    not_and, he, true_implies] at hn
  simp_all

theorem retained_event_survives (he : e ∈ events) (hk : localEvent e.kind = false) :
    e ∈ discharge activation scope f events := by
  simp [discharge, he, hk]

theorem confined_roots (h : confined activation scope f = true)
    (ho : o ∈ f.roots ++ f.environments) : allocatedIn activation scope o = true := by
  have hall : (f.roots ++ f.environments).all (allocatedIn activation scope) = true :=
    (by simpa only [confined, Bool.and_eq_true] using h :
      (f.roots ++ f.environments).all (allocatedIn activation scope) = true ∧
        f.escaping.isEmpty = true).1
  exact List.all_eq_true.mp hall o ho

theorem escaping_prevents_discharge (he : f.escaping ≠ []) :
    confined activation scope f = false := by
  cases h : f.escaping <;> simp_all [confined]

def FootprintCovers (abstract concrete : Footprint) : Prop :=
  (∀ o ∈ concrete.roots, o ∈ abstract.roots) ∧
  (∀ o ∈ concrete.environments, o ∈ abstract.environments) ∧
  (∀ o ∈ concrete.escaping, o ∈ abstract.escaping)

theorem confinement_from_overapproximation (cover : FootprintCovers abstract concrete)
    (h : confined activation scope abstract = true) :
    confined activation scope concrete = true := by
  have ha := h
  simp only [confined, Bool.and_eq_true, List.isEmpty_iff] at ha
  simp only [confined, Bool.and_eq_true, List.isEmpty_iff]
  refine ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro o ho
    apply confined_roots h
    rcases List.mem_append.mp ho with hr | he
    · exact List.mem_append_left _ (cover.1 o hr)
    · exact List.mem_append_right _ (cover.2.1 o he)
  · cases he : concrete.escaping with
    | nil => rfl
    | cons o rest =>
      have hm := cover.2.2 o (by simp [he])
      simp [ha.2] at hm

theorem static_discharge_safe (cover : FootprintCovers abstract concrete)
    (he : e ∈ events) (hn : e ∉ discharge activation scope abstract events) :
    e ∉ discharge activation scope concrete events := by
  obtain ⟨hk, ho, hf⟩ := discharge_only_confined he hn
  simp [discharge, hk, ho, confinement_from_overapproximation cover hf]

structure SummaryOf (Reference : Type) where
  rootReturn : List Reference := []
  contained : List Reference := []
  writes : List Reference := []
  retained : List Reference := []
  createdEnvironments : List Reference := []
  namedReads : List Reference := []
  effects : List Nat := []
  deriving Repr, DecidableEq

abbrev Summary := SummaryOf SourceInstance

def SummaryOf.references (s : SummaryOf α) : List α :=
  s.rootReturn ++ s.contained ++ s.writes ++ s.retained ++ s.createdEnvironments ++ s.namedReads

def SummaryOf.map (f : α → β) (s : SummaryOf α) : SummaryOf β :=
  ⟨s.rootReturn.map f, s.contained.map f, s.writes.map f, s.retained.map f,
    s.createdEnvironments.map f, s.namedReads.map f, s.effects⟩

def Summary.combine (a b : Summary) : Summary :=
  ⟨a.rootReturn ++ b.rootReturn, a.contained ++ b.contained, a.writes ++ b.writes,
    a.retained ++ b.retained, a.createdEnvironments ++ b.createdEnvironments,
    a.namedReads ++ b.namedReads, a.effects ++ b.effects⟩

/-- Effect handling does not erase any state/provenance component. -/
def Summary.handle (s : Summary) (effect : Nat) : Summary :=
  { s with effects := s.effects.filter (fun e => e != effect) }

/-- Deeply immutable return origins incur no outward state obligation. -/
def Summary.isPure (pureSources : List Source) (s : Summary) : Bool :=
  s.effects.isEmpty &&
  s.rootReturn.all (isPureInstance pureSources) &&
  s.contained.all (isPureInstance pureSources) &&
  s.writes.isEmpty &&
  s.retained.isEmpty &&
  s.namedReads.all (isPureInstance pureSources) &&
  s.createdEnvironments.all (isPureInstance pureSources)

/-- CallableType upper-bound compatibility matching after pure-origin reduction (`actual ⊑ expected`). -/
def SummaryOf.subsumesBy [DecidableEq α] (pure : α → Bool) (expected actual : SummaryOf α) : Bool :=
  actual.effects.all (fun e => decide (e ∈ expected.effects)) &&
  actual.rootReturn.all (fun o => decide (o ∈ expected.rootReturn)) &&
  actual.contained.all (fun o => decide (o ∈ expected.contained)) &&
  actual.retained.all (fun o => decide (o ∈ expected.retained)) &&
  actual.writes.all (fun o => decide (o ∈ expected.writes ∨ o ∈ expected.retained)) &&
  actual.namedReads.all (fun o =>
    pure o ||
    decide (o ∈ expected.namedReads ∨ o ∈ expected.writes ∨ o ∈ expected.retained)) &&
  actual.createdEnvironments.all (fun o =>
    pure o || decide (o ∈ expected.createdEnvironments))

/-- A published mode domain keeps all its previous inputs. At each such input,
the revised signature must still satisfy the baseline's guarantees. -/
def viaDomainSubsumes [DecidableEq Mode] (subsumes : Sig → Sig → Bool)
    (baseline revision : List (Mode × Sig)) : Bool :=
  baseline.all fun old =>
    (revision.find? (fun current => decide (current.1 = old.1))).any (fun current =>
      subsumes old.2 current.2)

inductive InvocationMode where
  | input (mode : String)
  | formal (index : Nat)
  deriving Repr, DecidableEq

structure CallbackInvocation where
  receiver : Nat
  parameter : Nat
  mode : InvocationMode
  preservesInput : Bool
  deriving Repr, DecidableEq

def CallbackInvocation.permits (baseline revision : CallbackInvocation) : Bool :=
  decide (baseline.receiver = revision.receiver ∧ baseline.parameter = revision.parameter ∧
    baseline.mode = revision.mode) && (!revision.preservesInput || baseline.preservesInput)

/-- A revision may relax a callback requirement. Requiring another input mode
or newly demanding that its source survive the call narrows the caller domain. -/
def callbackInvocationsSubsumed (baseline revision : List CallbackInvocation) : Bool :=
  revision.all (fun call => baseline.any (·.permits call))

theorem callbackInvocationsSubsumed_iff {baseline revision : List CallbackInvocation} :
    callbackInvocationsSubsumed baseline revision = true ↔
      ∀ call ∈ revision, ∃ old ∈ baseline, old.permits call = true := by
  simp [callbackInvocationsSubsumed, List.all_eq_true, List.any_eq_true]

structure CallbackModeCall (Axis Mode : Type) where
  receiver : Axis
  arguments : List (Axis × Option Mode)
  recursivePath : Option (List String)
  deriving Repr, DecidableEq

def CallbackModeCall.permits [DecidableEq Axis] [DecidableEq Mode]
    (baseline revision : CallbackModeCall Axis Mode) : Bool :=
  decide (baseline.receiver = revision.receiver) &&
    decide (baseline.recursivePath = revision.recursivePath) &&
    baseline.arguments.length == revision.arguments.length &&
    (baseline.arguments.zip revision.arguments).all fun (old, current) =>
      decide (old.1 = current.1) && (old.2.isNone || decide (old.2 = current.2))

/-- Every offered mode assignment in the revision must have been permitted
by one baseline invocation, including the correlation among its arguments. -/
def callbackModeCallsSubsumed [DecidableEq Axis] [DecidableEq Mode]
    (baseline revision : List (CallbackModeCall Axis Mode)) : Bool :=
  revision.all (fun call => baseline.any (·.permits call))

theorem callbackModeCallsSubsumed_iff [DecidableEq Axis] [DecidableEq Mode]
    {baseline revision : List (CallbackModeCall Axis Mode)} :
    callbackModeCallsSubsumed baseline revision = true ↔
      ∀ call ∈ revision, ∃ old ∈ baseline, old.permits call = true := by
  simp [callbackModeCallsSubsumed, List.all_eq_true, List.any_eq_true]

/-- Each returned callback expression in the revision must be covered by the
baseline relation, including the arguments that supply its return sources. -/
structure SnapshotInput (Coordinate : Type) where
  formal : Nat
  path : List Coordinate
  replaced : List (List Coordinate)

def snapshotInputsSubsumed [DecidableEq Coordinate]
    (baseline revision : List (SnapshotInput Coordinate)) : Bool :=
  let startsWith := fun (right left : List Coordinate) => decide (right.take left.length = left)
  revision.all fun required => baseline.any fun old =>
    if old.formal != required.formal || !startsWith required.path old.path then false else
    let relative := required.path.drop old.path.length
    old.replaced.all fun hole =>
      !startsWith relative hole &&
        (!startsWith hole relative || required.replaced.any fun replacement =>
          startsWith (hole.drop relative.length) replacement)

def callbackReturnsSubsumed [DecidableEq α] (baseline revision : List α) : Bool :=
  revision.all (fun result => decide (result ∈ baseline))

theorem callbackReturnsSubsumed_iff [DecidableEq α] {baseline revision : List α} :
    callbackReturnsSubsumed baseline revision = true ↔
      ∀ result ∈ revision, result ∈ baseline := by
  simp [callbackReturnsSubsumed, List.all_eq_true]

structure StorageUpdate (Target StoredOrigin : Type) where
  target : Target
  sources : List StoredOrigin
  callbacks : List String
  allocations : List String
  definite : Bool
  constructs : Bool

def StorageUpdate.permits [DecidableEq Target] [DecidableEq StoredOrigin]
    (baseline revision : StorageUpdate Target StoredOrigin) : Bool :=
  decide (baseline.target = revision.target) &&
  (!baseline.constructs || revision.constructs) &&
  revision.sources.all (fun source => decide (source ∈ baseline.sources)) &&
  callbackReturnsSubsumed baseline.callbacks revision.callbacks &&
  decide (baseline.allocations = revision.allocations)

/-- A published update bounds the written locations and their replacement
origins. Revisions preserve stores guaranteed at every normal exit. -/
def storageUpdatesSubsumed [DecidableEq Target] [DecidableEq StoredOrigin]
    (baseline revision : List (StorageUpdate Target StoredOrigin)) : Bool :=
  revision.all (fun update => baseline.any (·.permits update)) &&
  baseline.all (fun old =>
    !old.definite || revision.any (fun update => decide (update.target = old.target) && update.definite))

theorem storageUpdatesSubsumed_preserves_definite [DecidableEq Target] [DecidableEq StoredOrigin]
    {baseline revision : List (StorageUpdate Target StoredOrigin)}
    {old : StorageUpdate Target StoredOrigin}
    (h : storageUpdatesSubsumed baseline revision = true)
    (member : old ∈ baseline) (definite : old.definite = true) :
    ∃ current ∈ revision, current.target = old.target ∧ current.definite = true := by
  simp only [storageUpdatesSubsumed, Bool.and_eq_true] at h
  have preserved := List.all_eq_true.mp h.2 old member
  simpa [definite, List.any_eq_true, Bool.and_eq_true] using preserved

theorem viaDomainSubsumes_preserves_row [DecidableEq Mode] {subsumes : Sig → Sig → Bool}
    {baseline revision : List (Mode × Sig)} {mode : Mode} {old : Sig}
    (h : viaDomainSubsumes subsumes baseline revision = true)
    (row : (mode, old) ∈ baseline) :
    ∃ current, (mode, current) ∈ revision ∧ subsumes old current = true := by
  have admitted := List.all_eq_true.mp h (mode, old) row
  dsimp at admitted
  cases found : revision.find? (fun current => decide (current.1 = mode)) with
  | none => simp [found] at admitted
  | some actual =>
    have matched : decide (actual.1 = mode) = true :=
      List.find?_some (p := fun current : Mode × Sig => decide (current.1 = mode)) found
    have sameMode : actual.1 = mode := of_decide_eq_true matched
    obtain ⟨key, current⟩ := actual
    dsimp at sameMode
    subst key
    exact ⟨current, List.mem_of_find?_eq_some found, by simpa [found] using admitted⟩

def Summary.subsumes (pureSources : List Source) (expected actual : Summary) : Bool :=
  SummaryOf.subsumesBy (isPureInstance pureSources) expected actual

structure SummarySubsumes (pureSources : List Source) (expected actual : Summary) : Prop where
  effects : ∀ e ∈ actual.effects, e ∈ expected.effects
  rootReturn : ∀ o ∈ actual.rootReturn, o ∈ expected.rootReturn
  contained : ∀ o ∈ actual.contained, o ∈ expected.contained
  retained : ∀ o ∈ actual.retained, o ∈ expected.retained
  writes : ∀ o ∈ actual.writes, o ∈ expected.writes ∨ o ∈ expected.retained
  namedReads : ∀ o ∈ actual.namedReads,
    isPureInstance pureSources o = true ∨ o ∈ expected.namedReads ∨ o ∈ expected.writes ∨ o ∈ expected.retained
  createdEnvironments : ∀ o ∈ actual.createdEnvironments,
    isPureInstance pureSources o = true ∨ o ∈ expected.createdEnvironments

theorem summary_subsumes_iff {pureSources : List Source} {expected actual : Summary} :
    expected.subsumes pureSources actual = true ↔ SummarySubsumes pureSources expected actual := by
  constructor
  · intro h
    simp only [Summary.subsumes, SummaryOf.subsumesBy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    simp only [Summary.subsumes, SummaryOf.subsumesBy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨h.effects, h.rootReturn⟩, h.contained⟩, h.retained⟩, h.writes⟩, h.namedReads⟩,
      h.createdEnvironments⟩

theorem summary_subsumes_refl (pureSources : List Source) (s : Summary) :
    s.subsumes pureSources s = true := by
  rw [summary_subsumes_iff]
  exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => Or.inl h, fun _ h => Or.inr (Or.inl h), fun _ h => Or.inr h⟩

theorem summary_subsumes_trans {pureSources : List Source} {a b c : Summary}
    (hab : b.subsumes pureSources a = true) (hbc : c.subsumes pureSources b = true) :
    c.subsumes pureSources a = true := by
  have hab' := summary_subsumes_iff.mp hab
  have hbc' := summary_subsumes_iff.mp hbc
  rw [summary_subsumes_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; exact hbc'.effects e (hab'.effects e he)
  · intro o ho; exact hbc'.rootReturn o (hab'.rootReturn o ho)
  · intro o ho; exact hbc'.contained o (hab'.contained o ho)
  · intro o ho; exact hbc'.retained o (hab'.retained o ho)
  · intro o ho
    rcases hab'.writes o ho with hw | hr
    · exact hbc'.writes o hw
    · exact Or.inr (hbc'.retained o hr)
  · intro o ho
    rcases hab'.namedReads o ho with hp | hn | hw | hr
    · exact Or.inl hp
    · exact hbc'.namedReads o hn
    · rcases hbc'.writes o hw with hw' | hr'
      · exact Or.inr (Or.inr (Or.inl hw'))
      · exact Or.inr (Or.inr (Or.inr hr'))
    · exact Or.inr (Or.inr (Or.inr (hbc'.retained o hr)))
  · intro o ho
    rcases hab'.createdEnvironments o ho with hp | hc
    · exact Or.inl hp
    · exact hbc'.createdEnvironments o hc

theorem pure_summary_subsumes_iff {pureSources : List Source} {actual : Summary}
    (hp : actual.isPure pureSources = true) (expected : Summary) :
    expected.subsumes pureSources actual = true ↔
      (∀ o ∈ actual.rootReturn, o ∈ expected.rootReturn) ∧
      (∀ o ∈ actual.contained, o ∈ expected.contained) := by
  simp only [Summary.isPure, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨heff, _⟩, _⟩, hwr⟩, hret⟩, hreads⟩, henv⟩
  rw [summary_subsumes_iff]
  refine ⟨fun h => ⟨h.rootReturn, h.contained⟩, ?_⟩
  rintro ⟨hroot, hcont⟩
  refine ⟨?_, hroot, hcont, ?_, ?_, ?_, ?_⟩
  · intro _ h; simp [heff] at h
  · intro _ h; simp [hret] at h
  · intro _ h; simp [hwr] at h
  · intro o h; exact Or.inl (hreads o h)
  · intro o h; exact Or.inl (henv o h)

theorem retained_not_subsumed_by_write_only {pureSources : List Source} {expected actual : Summary} {o : SourceInstance}
    (hr : o ∈ actual.retained) (hsub : expected.subsumes pureSources actual = true) :
    o ∈ expected.retained :=
  (summary_subsumes_iff.mp hsub).retained o hr

/-- Rows compare as sets: order and repeated provenance explanations are irrelevant. -/
def sameMembers [DecidableEq α] (left right : List α) : Bool :=
  left.all (fun item => decide (item ∈ right)) &&
    right.all (fun item => decide (item ∈ left))

theorem sameMembers_iff [DecidableEq α] {left right : List α} :
    sameMembers left right = true ↔ ∀ item, item ∈ left ↔ item ∈ right := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨forward, backward⟩ item
    exact ⟨forward item, backward item⟩
  · intro h
    exact ⟨fun item hi => (h item).mp hi, fun item hi => (h item).mpr hi⟩

/-- Only live reads require `&up`. -/
def Summary.requiredNamedReads (pureSources : List Source) (summary : Summary) : List SourceInstance :=
  summary.namedReads.filter (fun srcInst => !isPureInstance pureSources srcInst)

/-- Only live environment captures require an explicit `&env` state clause; pure immutable
factories need no `&env` clause. -/
def Summary.requiredEnvironments (pureSources : List Source) (summary : Summary) : List SourceInstance :=
  summary.createdEnvironments.filter (fun srcInst => !isPureInstance pureSources srcInst)

/-- Only live contained sources belong in `-> new(...)` on named signatures; deeply
immutable plain parameters are omitted from `-> new(...)` while remaining in the summary. -/
def Summary.requiredContained (pureSources : List Source) (summary : Summary) : List SourceInstance :=
  summary.contained.filter (fun srcInst => !isPureInstance pureSources srcInst)

/-- Named definitions spell exact exercised obligations (`E0510`, `E0529`,
`E0612`, `E0626`). Callable upper-bound matching and pure-capture reduction are separate. -/
def Summary.exactSignature (pureSources : List Source) (declared actual : Summary) : Bool :=
  sameMembers declared.effects actual.effects &&
  sameMembers declared.rootReturn actual.rootReturn &&
  sameMembers declared.contained (actual.requiredContained pureSources) &&
  sameMembers declared.writes actual.writes &&
  sameMembers declared.retained actual.retained &&
  sameMembers declared.createdEnvironments (actual.requiredEnvironments pureSources) &&
  sameMembers declared.namedReads (actual.requiredNamedReads pureSources)

structure SummaryExactSignature (pureSources : List Source) (declared actual : Summary) : Prop where
  effects : ∀ effect, effect ∈ declared.effects ↔ effect ∈ actual.effects
  rootReturn : ∀ srcInst, srcInst ∈ declared.rootReturn ↔ srcInst ∈ actual.rootReturn
  contained : ∀ srcInst,
    srcInst ∈ declared.contained ↔ srcInst ∈ actual.requiredContained pureSources
  writes : ∀ srcInst, srcInst ∈ declared.writes ↔ srcInst ∈ actual.writes
  retained : ∀ srcInst, srcInst ∈ declared.retained ↔ srcInst ∈ actual.retained
  createdEnvironments : ∀ srcInst,
    srcInst ∈ declared.createdEnvironments ↔ srcInst ∈ actual.requiredEnvironments pureSources
  namedReads : ∀ srcInst,
    srcInst ∈ declared.namedReads ↔ srcInst ∈ actual.requiredNamedReads pureSources

theorem summary_exactSignature_iff {pureSources : List Source} {declared actual : Summary} :
    Summary.exactSignature pureSources declared actual = true ↔
      SummaryExactSignature pureSources declared actual := by
  simp only [Summary.exactSignature, Bool.and_eq_true, sameMembers_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨effects, roots⟩, contained⟩, writes⟩, retained⟩, environments⟩, reads⟩
    exact ⟨effects, roots, contained, writes, retained, environments, reads⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.effects, h.rootReturn⟩, h.contained⟩, h.writes⟩,
      h.retained⟩, h.createdEnvironments⟩, h.namedReads⟩

theorem exactSignature_rejects_pure_contained {pureSources : List Source}
    {declared actual : Summary} {o : SourceInstance}
    (hpure : isPureInstance pureSources o = true)
    (hdecl : o ∈ declared.contained) :
    Summary.exactSignature pureSources declared actual = false := by
  cases hex : Summary.exactSignature pureSources declared actual with
  | false => rfl
  | true =>
    have hmem := ((summary_exactSignature_iff.mp hex).contained o).mp hdecl
    simp [Summary.requiredContained, hpure] at hmem

theorem exactSignature_rejects_excess_write {pureSources : List Source}
    {declared actual : Summary} {o : SourceInstance}
    (hdecl : o ∈ declared.writes)
    (hnoWrite : o ∉ actual.writes) :
    Summary.exactSignature pureSources declared actual = false := by
  cases hex : Summary.exactSignature pureSources declared actual with
  | false => rfl
  | true =>
    exact False.elim (hnoWrite (((summary_exactSignature_iff.mp hex).writes o).mp hdecl))

theorem exactSignature_rejects_excess_retained {pureSources : List Source}
    {declared actual : Summary} {o : SourceInstance}
    (hdecl : o ∈ declared.retained) (hnoRetain : o ∉ actual.retained) :
    Summary.exactSignature pureSources declared actual = false := by
  cases hex : Summary.exactSignature pureSources declared actual with
  | false => rfl
  | true =>
    exact False.elim (hnoRetain (((summary_exactSignature_iff.mp hex).retained o).mp hdecl))

theorem exactSignature_rejects_missing_environment {pureSources : List Source}
    {declared actual : Summary} {o : SourceInstance}
    (hlive : isPureInstance pureSources o = false)
    (hactual : o ∈ actual.createdEnvironments) (hmissing : o ∉ declared.createdEnvironments) :
    Summary.exactSignature pureSources declared actual = false := by
  cases hex : Summary.exactSignature pureSources declared actual with
  | false => rfl
  | true =>
    have required : o ∈ actual.requiredEnvironments pureSources := by
      simp [Summary.requiredEnvironments, hlive, hactual]
    exact False.elim (hmissing
      (((summary_exactSignature_iff.mp hex).createdEnvironments o).mpr required))

theorem exactSignature_rejects_missing_live_read {pureSources : List Source}
    {declared actual : Summary} {o : SourceInstance}
    (hlive : isPureInstance pureSources o = false) (hactual : o ∈ actual.namedReads)
    (hmissing : o ∉ declared.namedReads) :
    Summary.exactSignature pureSources declared actual = false := by
  cases hex : Summary.exactSignature pureSources declared actual with
  | false => rfl
  | true =>
    have required : o ∈ actual.requiredNamedReads pureSources := by
      simp [Summary.requiredNamedReads, hlive, hactual]
    exact False.elim (hmissing (((summary_exactSignature_iff.mp hex).namedReads o).mpr required))

def allocationBound : List Nat → Nat
  | [] => 0
  | x :: xs => max (x + 1) (allocationBound xs)

theorem below_allocation_bound (h : x ∈ objects) : x < allocationBound objects := by
  induction objects with
  | nil => simp at h
  | cons y ys ih =>
    have left := Nat.le_max_left (y + 1) (allocationBound ys)
    have right := Nat.le_max_right (y + 1) (allocationBound ys)
    rcases List.mem_cons.mp h with rfl | hm
    · simp only [allocationBound]
      omega
    · have hi := ih hm
      simp only [allocationBound]
      omega

def allocatedObject (old : List Nat) (object : Nat) : Nat := allocationBound old + object

theorem allocated_object_injective : Function.Injective (allocatedObject old) := by
  intro a b h
  unfold allocatedObject at h
  omega

/-- Alternatives retain joint output assignments instead of independent unions. -/
def correlatedSeparated (alternatives : List (List Nat × List Nat)) : Bool :=
  alternatives.all fun (a, b) => a.all fun x => decide (x ∉ b)

theorem correlated_separation_sound (h : correlatedSeparated alternatives = true)
    (ha : pair ∈ alternatives) : Separated pair.1 pair.2 := by
  have hp := List.all_eq_true.mp h pair ha
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp hp x hx)

theorem join_preserves_common_relation (hleft : correlatedSeparated left = true)
    (hright : correlatedSeparated right = true) :
    correlatedSeparated (left ++ right) = true := by
  simp only [correlatedSeparated, List.all_append, Bool.and_eq_true]
  exact ⟨hleft, hright⟩

def disjointUnknownSelections (left right : List Nat) : Bool :=
  left.all fun x => decide (x ∉ right)

theorem disjoint_check_sound (h : disjointUnknownSelections left right = true) :
    Separated left right := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- Provider equivalence pairs computed by greatest-fixpoint refinement across
mutually-recursive snapshot provider graphs. -/
abbrev ProviderPairs := List (Nat × Nat)

structure SnapshotOriginContract where
  shape : String
  provider : Option Nat
  deriving Repr, DecidableEq

def snapshotOriginPermits (pairs : ProviderPairs)
    (offered required : SnapshotOriginContract) : Bool :=
  offered.shape == required.shape &&
    match offered.provider, required.provider with
    | none, none => true
    | some i, some j => pairs.contains (i, j)
    | _, _ => false

def snapshotOriginsSubsumed (pairs : ProviderPairs)
    (baseline revision : List SnapshotOriginContract) : Bool :=
  revision.all fun required => baseline.any fun offered =>
    snapshotOriginPermits pairs offered required

theorem snapshotOriginsSubsumed_iff {pairs : ProviderPairs}
    {baseline revision : List SnapshotOriginContract} :
    snapshotOriginsSubsumed pairs baseline revision = true ↔
      ∀ required ∈ revision, ∃ offered ∈ baseline,
        snapshotOriginPermits pairs offered required = true := by
  simp [snapshotOriginsSubsumed, List.all_eq_true, List.any_eq_true]

structure SnapshotProjectionContract where
  shape : String
  liveCallableState : Bool
  origin : SnapshotOriginContract
  deriving Repr, DecidableEq

def snapshotProjectionsSubsumed (pairs : ProviderPairs)
    (baseline revision : List SnapshotProjectionContract) : Bool :=
  revision.all fun required => baseline.any fun offered =>
    offered.shape == required.shape &&
      (offered.liveCallableState || !required.liveCallableState) &&
      snapshotOriginPermits pairs offered.origin required.origin

theorem snapshotProjectionsSubsumed_iff {pairs : ProviderPairs}
    {baseline revision : List SnapshotProjectionContract} :
    snapshotProjectionsSubsumed pairs baseline revision = true ↔
      ∀ required ∈ revision, ∃ offered ∈ baseline,
        offered.shape == required.shape ∧
          (offered.liveCallableState || !required.liveCallableState) = true ∧
          snapshotOriginPermits pairs offered.origin required.origin = true := by
  simp [snapshotProjectionsSubsumed, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    and_assoc]

/-- Storage-transfer flow subsumption parameterized by a step-level subsumption
relation. Interleaved baseline flows allow any step set covered by the flattened
baseline; ordered baseline flows require every revision path to match a baseline
path step-by-step. -/
structure StorageFlowContract (Step : Type) where
  interleaved : Bool
  paths : List (List Step)

def storageFlowsSubsumed (stepSubsumed : Step → Step → Bool)
    (baseline revision : Option (StorageFlowContract Step)) : Bool :=
  match baseline, revision with
  | none, none => true
  | some left, some right =>
      if left.interleaved then
        right.paths.flatten.all fun required => left.paths.flatten.any fun allowed =>
          stepSubsumed allowed required
      else
        !right.interleaved && right.paths.all fun path => left.paths.any fun allowed =>
          allowed.length == path.length && (allowed.zip path).all fun (a, b) =>
            stepSubsumed a b
  | _, _ => false

theorem storageFlowsSubsumed_interleaved_iff {stepSubsumed : Step → Step → Bool}
    {left right : StorageFlowContract Step} (h : left.interleaved = true) :
    storageFlowsSubsumed stepSubsumed (some left) (some right) = true ↔
      ∀ required ∈ right.paths.flatten, ∃ allowed ∈ left.paths.flatten,
        stepSubsumed allowed required = true := by
  simp only [storageFlowsSubsumed, h, ↓reduceIte, List.all_eq_true, List.any_eq_true]

theorem storageFlowsSubsumed_ordered_iff {stepSubsumed : Step → Step → Bool}
    {left right : StorageFlowContract Step} (h : left.interleaved = false) :
    storageFlowsSubsumed stepSubsumed (some left) (some right) = true ↔
      right.interleaved = false ∧
        ∀ path ∈ right.paths, ∃ allowed ∈ left.paths,
          allowed.length = path.length ∧
            ∀ pair ∈ allowed.zip path, stepSubsumed pair.1 pair.2 = true := by
  simp only [storageFlowsSubsumed, h, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.any_eq_true, beq_iff_eq]

/-- Call-site mode subtyping (`Plain <: Ref`) and contravariant callable parameter fitting:
an expected `ref` parameter accepts unmarked immutable (`plain`) values, while a callable
taking `ref T` satisfies an expected `fn(T) -> U` target. Live authorities (`mut`, `^mut`,
`ref`, `new`) never silently coerce to `plain`. -/
def callableParamModeFits (actual expected : ParameterMode) : Bool :=
  actual == expected || (actual == .observe && expected == .immutable)

theorem callableParamModeFits_refl (m : ParameterMode) :
    callableParamModeFits m m = true := by
  cases m <;> rfl

theorem callableParamModeFits_trans {a b c : ParameterMode}
    (hab : callableParamModeFits a b = true) (hbc : callableParamModeFits b c = true) :
    callableParamModeFits a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [callableParamModeFits]

theorem callableParamModeFits_no_write_forgery {actual expected : ParameterMode}
    (h : callableParamModeFits actual expected = true)
    (hw : actual.access.writes = true) :
    expected.access.writes = true := by
  cases actual <;> cases expected <;>
    simp_all [callableParamModeFits, ParameterMode.access, Access.writes]

/-- One-shot callable linearity (`fn <: linear fn`, while `linear fn </: fn`). -/
inductive CallableLinearity where
  | reusable | linear
  deriving Repr, DecidableEq

def CallableLinearity.fits (actual expected : CallableLinearity) : Bool :=
  actual == .reusable || expected == .linear

theorem callableLinearity_fits_refl (l : CallableLinearity) :
    l.fits l = true := by
  cases l <;> rfl

theorem callableLinearity_fits_trans {a b c : CallableLinearity}
    (hab : a.fits b = true) (hbc : b.fits c = true) :
    a.fits c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [CallableLinearity.fits]

theorem linear_cannot_satisfy_reusable :
    CallableLinearity.linear.fits .reusable = false := rfl

/-- Minimal 5-level callable capture lattice (`&no(up) < [] < &up(ref) < &up(mut) < &up / &`)
paired with orthogonal `&detach` thread-isolation qualification. -/
inductive CaptureLevel where
  | noUp | pure | upRef | upMut | up
  deriving Repr, DecidableEq

def CaptureLevel.rank : CaptureLevel → Nat
  | .noUp => 0
  | .pure => 1
  | .upRef => 2
  | .upMut => 3
  | .up => 4

structure CallableStateSpec where
  level : CaptureLevel
  detach : Bool
  deriving Repr, DecidableEq

def CallableStateSpec.fits (actual expected : CallableStateSpec) : Bool :=
  (!expected.detach || actual.level == .noUp || actual.detach) &&
    decide (actual.level.rank ≤ expected.level.rank)

theorem callableStateSpec_fits_refl (s : CallableStateSpec) :
    s.fits s = true := by
  cases s with
  | mk l d => cases l <;> cases d <;> rfl

theorem callableStateSpec_fits_trans {a b c : CallableStateSpec}
    (hab : a.fits b = true) (hbc : b.fits c = true) :
    a.fits c = true := by
  cases a with
  | mk la da =>
    cases b with
    | mk lb db =>
      cases c with
      | mk lc dc =>
        cases la <;> cases da <;> cases lb <;> cases db <;> cases lc <;> cases dc <;>
          simp_all [CallableStateSpec.fits, CaptureLevel.rank]

theorem live_borrow_cannot_satisfy_plain_detach {actual : CallableStateSpec}
    (hlevel : actual.level = .upRef ∨ actual.level = .upMut ∨ actual.level = .up) :
    actual.fits ⟨.pure, true⟩ = false := by
  rcases hlevel with h | h | h <;> cases actual <;> simp_all [CallableStateSpec.fits, CaptureLevel.rank]

end AccessModel
