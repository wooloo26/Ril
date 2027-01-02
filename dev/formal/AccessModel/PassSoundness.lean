/-! Formal soundness theorems and mandatory paired red-line counterexamples for the three
high-leverage Ril MIR optimization passes:
1. `stack_promote` — SROA / read-only aggregate scalarization (`crates/lang-mir/src/stack_promote.rs`,
   `crates/lang-mir/src/stack_promote_interproc.rs`);
2. `specialize_ctl` — unused `@ctl` arm pruning & `WithCtl` -> `WithCtlFast` demotion
   (`crates/lang-mir/src/specialize_ctl.rs`);
3. `opt_derive` — Tier 1 static uniqueness in-place reuse & Tier 2 shallow root copy
   (`crates/lang-mir/src/opt_derive.rs`).

Every positive equivalence theorem is paired with non-vacuous red-line counterexample theorems
showing that dropping any single soundness precondition causes observable divergence. -/
namespace AccessModel.PassSoundness

/-! ============================================================================
    Pass 1: `stack_promote` (SROA & Interprocedural Aggregate Scalarization)
    ============================================================================ -/

section StackPromote

/-- Abstract memory-access step over a single target aggregate `r` with 2 scalar fields `(f0, f1)`
plus an external heap cell `ext` (representing caller/escaped heap state). -/
inductive SroaOp where
  /-- Read field `idx` (`0` or `1`) of the aggregate and add to accumulator. -/
  | readField (idx : Bool)
  /-- Write `delta` added to field `idx` of the aggregate. -/
  | writeField (idx : Bool) (val : Int)
  /-- Pure external step that does not touch the aggregate. -/
  | pureStep (delta : Int)
  /-- Escaping call: if the aggregate is heap-aliased with `ext`, mutates field `0` of the
      heap object by `+k` and adds the observed field `0` to the accumulator. -/
  | escapeCall (k : Int)
  deriving Repr, DecidableEq

/-- Origin of the candidate aggregate entering the region:
- `.fresh a b`: uniquely allocated local aggregate initialized to `(a, b)`;
- `.mergedWithExternal a b`: branch-merged origin that may alias the caller's external object. -/
inductive AggOrigin where
  | fresh (a b : Int)
  | mergedWithExternal (a b : Int)
  deriving Repr, DecidableEq

structure SroaState where
  f0 : Int
  f1 : Int
  extF0 : Int
  acc : Int
  deriving Repr, DecidableEq

/-- Precondition 1: no escaping call accesses the aggregate through a heap alias. -/
def opsNoEscape : List SroaOp → Bool
  | [] => true
  | .escapeCall _ :: _ => false
  | _ :: rest => opsNoEscape rest

/-- Precondition 2: candidate aggregate has a single fresh local origin. -/
def originIsFresh : AggOrigin → Bool
  | .fresh _ _ => true
  | .mergedWithExternal _ _ => false

/-- Reference heap-backed execution: when the aggregate aliases `ext` (either via
`mergedWithExternal` or an `escapeCall`), external mutations and observations hit the same
underlying object. -/
def evalHeapStep (aliased : Bool) (st : SroaState) : SroaOp → SroaState
  | .readField false => { st with acc := st.acc + (if aliased then st.extF0 else st.f0) }
  | .readField true => { st with acc := st.acc + st.f1 }
  | .writeField false v =>
      if aliased then { st with f0 := v, extF0 := v } else { st with f0 := v }
  | .writeField true v => { st with f1 := v }
  | .pureStep d => { st with acc := st.acc + d }
  | .escapeCall k =>
      -- In heap semantics, passing the object pointer to an escaping callee mutates its heap
      -- slot `f0` in place and observes the mutated value.
      let newF0 := (if aliased then st.extF0 else st.f0) + k
      { st with f0 := newF0, extF0 := newF0, acc := st.acc + newF0 }

def evalHeap (origin : AggOrigin) (extInit : Int) (ops : List SroaOp) : Int × Int :=
  let (aliased, initSt) := match origin with
    | .fresh a b => (false, { f0 := a, f1 := b, extF0 := extInit, acc := 0 })
    | .mergedWithExternal a b => (true, { f0 := a, f1 := b, extF0 := extInit, acc := 0 })
  let final := ops.foldl (evalHeapStep aliased) initSt
  (final.acc, final.extF0)

/-- SROA scalar-replaced execution: keeps `(f0, f1)` strictly in private local scalar registers;
`escapeCall` only sees `extF0` (it can neither observe nor mutate the scalarized registers). -/
def evalSroaStep (st : SroaState) : SroaOp → SroaState
  | .readField false => { st with acc := st.acc + st.f0 }
  | .readField true => { st with acc := st.acc + st.f1 }
  | .writeField false v => { st with f0 := v }
  | .writeField true v => { st with f1 := v }
  | .pureStep d => { st with acc := st.acc + d }
  | .escapeCall k =>
      let newExt := st.extF0 + k
      { st with extF0 := newExt, acc := st.acc + newExt }

def evalSroa (origin : AggOrigin) (extInit : Int) (ops : List SroaOp) : Int × Int :=
  let (a, b) := match origin with
    | .fresh a b => (a, b)
    | .mergedWithExternal a b => (a, b)
  let initSt : SroaState := { f0 := a, f1 := b, extF0 := extInit, acc := 0 }
  let final := ops.foldl evalSroaStep initSt
  (final.acc, final.extF0)

theorem evalHeap_foldl_eq_sroa (ops : List SroaOp) (hno : opsNoEscape ops = true) (st : SroaState) :
    ops.foldl (evalHeapStep false) st = ops.foldl evalSroaStep st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | readField idx =>
      cases idx <;> exact ih hno _
    | writeField idx v =>
      cases idx <;> exact ih hno _
    | pureStep d =>
      exact ih hno _
    | escapeCall k =>
      simp [opsNoEscape] at hno

/-- Positive soundness theorem for `stack_promote` SROA: whenever the candidate aggregate has a
fresh single origin and no escaping calls touch it, scalar replacement preserves BOTH the
returned accumulator AND external heap state identically. -/
theorem sroa_sound (origin : AggOrigin) (extInit : Int) (ops : List SroaOp)
    (hfresh : originIsFresh origin = true)
    (hno : opsNoEscape ops = true) :
    evalSroa origin extInit ops = evalHeap origin extInit ops := by
  cases origin with
  | fresh a b =>
    unfold evalSroa evalHeap
    simp only
    rw [evalHeap_foldl_eq_sroa ops hno]
  | mergedWithExternal _ _ =>
    simp [originIsFresh] at hfresh

/-- Red-line counterexample 1a: dropping `opsNoEscape` causes SROA to diverge from heap
execution when an escaping callee mutates the aggregate in place. -/
theorem sroa_redline_escaping_alias_diverges :
    ∃ (origin : AggOrigin) (extInit : Int) (ops : List SroaOp),
      originIsFresh origin = true ∧
      opsNoEscape ops = false ∧
      evalSroa origin extInit ops ≠ evalHeap origin extInit ops := by
  refine ⟨.fresh 10 0, 100, [.escapeCall 5, .readField false], rfl, rfl, ?_⟩
  decide

/-- Red-line counterexample 1b: dropping `originIsFresh` (branch-merging a local aggregate with
a caller parameter) causes SROA to lose writes to the caller's object and read stale state. -/
theorem sroa_redline_merged_origin_diverges :
    ∃ (origin : AggOrigin) (extInit : Int) (ops : List SroaOp),
      originIsFresh origin = false ∧
      opsNoEscape ops = true ∧
      evalSroa origin extInit ops ≠ evalHeap origin extInit ops := by
  refine ⟨.mergedWithExternal 10 0, 99, [.writeField false 7, .readField false], rfl, rfl, ?_⟩
  decide

end StackPromote

/-! ============================================================================
    Pass 2: `specialize_ctl` (Unused Arm Pruning & `WithCtl` -> `WithCtlFast`)
    ============================================================================ -/

section SpecializeCtl

/-- Effect operation identifier (`0`, `1`, ...). -/
abbrev OpId := Nat

/-- Handler implementation tier matching `crates/lang-mir/src/specialize_ctl.rs`:
- `.elided`: `WithCtl*` eliminated completely;
- `.fast`: `WithCtlFast` (tail-resuming / abort-only, zero stackful fiber);
- `.stackful`: full `WithCtl` (one-shot stackful fiber supporting post-resume continuation). -/
inductive CtlTier where
  | elided
  | fast
  | stackful
  deriving Repr, DecidableEq

/-- A `@ctl` handler arm for `op`:
- `isStackful = false`: tail-resuming `k(v + delta)` (or aborting when `aborts = true`);
- `isStackful = true`: non-tail-resuming `let r = k(v + delta); r + postAdd`. -/
structure CtlArm where
  op : OpId
  isStackful : Bool
  delta : Int
  postAdd : Int
  aborts : Bool := false
  deriving Repr, DecidableEq

structure CtlHandler where
  tier : CtlTier
  arms : List CtlArm
  deriving Repr, DecidableEq

/-- Abstract body expression performing `@ctl` ops, optionally wrapped in an inner handler. -/
inductive CtlBody where
  | val (n : Int)
  | perform (op : OpId) (arg : Int) (kAdd : Int)
  | seqPerform (op : OpId) (arg : Int) (rest : CtlBody)
  | withInner (inner : CtlHandler) (body : CtlBody)
  deriving Repr, DecidableEq

def lookupArm (arms : List CtlArm) (op : OpId) : Option CtlArm :=
  arms.find? (fun a => a.op == op)

/-- Operational evaluation of `body` under an explicit handler stack (innermost first).
Critically, when a `.fast` tier runs an arm with `isStackful = true`, it CANNOT execute the
post-resume continuation (`postAdd` is dropped!), faithfully modeling why demoting a live
stackful arm to `WithCtlFast` is unsound. -/
def dispatchOp (stack : List CtlHandler) (op : OpId) (arg : Int) (cont : Int → Int) : Int :=
  match stack with
  | [] => cont arg
  | h :: outer =>
    match h.tier with
    | .elided => dispatchOp outer op arg cont
    | .fast =>
      match lookupArm h.arms op with
      | some arm =>
        if arm.aborts then arm.delta
        else cont (arg + arm.delta)
      | none => dispatchOp outer op arg cont
    | .stackful =>
      match lookupArm h.arms op with
      | some arm =>
        if arm.aborts then arm.delta
        else
          let resumed := cont (arg + arm.delta)
          if arm.isStackful then resumed + arm.postAdd else resumed
      | none => dispatchOp outer op arg cont

def evalCtl (stack : List CtlHandler) : CtlBody → Int
  | .val n => n
  | .perform op arg kAdd => dispatchOp stack op arg (fun r => r + kAdd)
  | .seqPerform op arg rest => dispatchOp stack op arg (fun r => r + evalCtl stack rest)
  | .withInner inner body => evalCtl (inner :: stack) body

/-- Collects all ops that `body` may perform which are NOT intercepted by an inner handler. -/
def exposedBodyOps : CtlBody → List OpId
  | .val _ => []
  | .perform op _ _ => [op]
  | .seqPerform op _ rest => op :: exposedBodyOps rest
  | .withInner inner body =>
      let handledByInner (op : OpId) : Bool :=
        inner.tier != .elided && (lookupArm inner.arms op).isSome
      (exposedBodyOps body).filter (fun op => !handledByInner op)

/-- Phase 0 transformation (`prune_and_demote_with_ctl` in `specialize_ctl.rs`):
1. Prune arms whose `op` is not in `usedOps`;
2. If no arm survives, elide the handler (`.elided`);
3. Else if no surviving arm has `isStackful = true`, demote `.stackful` -> `.fast`. -/
def pruneAndDemote (h : CtlHandler) (usedOps : List OpId) : CtlHandler :=
  let kept := h.arms.filter (fun a => usedOps.contains a.op)
  if kept.isEmpty then
    { tier := .elided, arms := [] }
  else if kept.all (fun a => !a.isStackful) then
    { tier := .fast, arms := kept }
  else
    { tier := h.tier, arms := kept }

/-- Exact soundness precondition: `usedOps` over-approximates all ops exposed by `body`
(matching `compute_transitive_effect_ops` in `specialize_ctl.rs`). -/
def coversExposed (usedOps : List OpId) (body : CtlBody) : Prop :=
  ∀ op ∈ exposedBodyOps body, op ∈ usedOps

private theorem lookupArm_filter_of_mem (arms : List CtlArm) (p : CtlArm → Bool) (op : OpId)
    (hp : ∀ a, a.op = op → p a = true) :
    lookupArm (arms.filter p) op = lookupArm arms op := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    unfold lookupArm
    by_cases heq : (a.op == op) = true
    · have hop : a.op = op := by simpa using heq
      have hpa : p a = true := hp a hop
      simp only [List.filter, hpa, List.find?, heq]
    · have hne : (a.op == op) = false := by cases h : (a.op == op) <;> simp_all
      cases hpa : p a
      · simp only [List.filter, hpa, List.find?, hne]
        exact ih
      · simp only [List.filter, hpa, List.find?, hne]
        exact ih

/-- Helper preserving `.elided` when already elided (matching `specialize_ctl.rs`, which only
runs on active `WithCtl` / `WithCtlFast` handlers). -/
def pruneAndDemoteActive (h : CtlHandler) (usedOps : List OpId) : CtlHandler :=
  match h.tier with
  | .elided => h
  | _ => pruneAndDemote h usedOps

private theorem dispatchOp_pruneAndDemoteActive_eq (h : CtlHandler) (usedOps : List OpId)
    (outer : List CtlHandler) (op : OpId) (arg : Int) (cont : Int → Int)
    (hcov : op ∈ usedOps) :
    dispatchOp (pruneAndDemoteActive h usedOps :: outer) op arg cont =
      dispatchOp (h :: outer) op arg cont := by
  cases ht : h.tier with
  | elided =>
    simp only [pruneAndDemoteActive, ht]
  | fast =>
    have hkeep : lookupArm (h.arms.filter fun a => usedOps.contains a.op) op = lookupArm h.arms op := by
      apply lookupArm_filter_of_mem
      intro a ha; subst ha; exact List.contains_iff_mem.mpr hcov
    unfold pruneAndDemoteActive pruneAndDemote
    simp only [ht]
    split
    · next hempty =>
      have hnone : lookupArm h.arms op = none := by
        rw [← hkeep, List.isEmpty_iff.mp hempty]; rfl
      simp only [dispatchOp, ht, hnone]
    · split <;> simp only [dispatchOp, ht, hkeep]
  | stackful =>
    have hkeep : lookupArm (h.arms.filter fun a => usedOps.contains a.op) op = lookupArm h.arms op := by
      apply lookupArm_filter_of_mem
      intro a ha; subst ha; exact List.contains_iff_mem.mpr hcov
    unfold pruneAndDemoteActive pruneAndDemote
    simp only [ht]
    split
    · next hempty =>
      have hnone : lookupArm h.arms op = none := by
        rw [← hkeep, List.isEmpty_iff.mp hempty]; rfl
      simp only [dispatchOp, ht, hnone]
    · split
      · next hall =>
        simp only [dispatchOp, ht, hkeep]
        cases hlu : lookupArm h.arms op with
        | none => rfl
        | some arm =>
          have hmem_filt : arm ∈ h.arms.filter (fun a => usedOps.contains a.op) := by
            rw [← hkeep] at hlu
            exact List.mem_of_find?_eq_some hlu
          have hsf : arm.isStackful = false := by
            have := List.all_eq_true.mp hall arm hmem_filt
            simpa using this
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      · simp only [dispatchOp, ht, hkeep]

private theorem dispatchOp_prefix_eq (pref : List CtlHandler) (h1 h2 : CtlHandler)
    (outer : List CtlHandler) (op : OpId) (arg : Int) (cont : Int → Int)
    (hstep : (∀ h ∈ pref, h.tier = .elided ∨ lookupArm h.arms op = none) →
      dispatchOp (h1 :: outer) op arg cont = dispatchOp (h2 :: outer) op arg cont) :
    dispatchOp (pref ++ h1 :: outer) op arg cont = dispatchOp (pref ++ h2 :: outer) op arg cont := by
  induction pref with
  | nil => exact hstep (fun _ hm => by cases hm)
  | cons p rest ih =>
    simp only [List.cons_append]
    cases hp : p.tier with
    | elided =>
      simp only [dispatchOp, hp]
      apply ih
      intro hm
      exact hstep (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact Or.inl hp
        · exact hm x hrest)
    | fast =>
      simp only [dispatchOp, hp]
      cases hlu : lookupArm p.arms op with
      | some arm => rfl
      | none =>
        apply ih
        intro hm
        exact hstep (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inr hlu
          · exact hm x hrest)
    | stackful =>
      simp only [dispatchOp, hp]
      cases hlu : lookupArm p.arms op with
      | some arm => rfl
      | none =>
        apply ih
        intro hm
        exact hstep (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inr hlu
          · exact hm x hrest)

private theorem evalCtl_pruneAndDemote_aux (body : CtlBody) (pref : List CtlHandler)
    (h : CtlHandler) (usedOps : List OpId) (outer : List CtlHandler)
    (hcov : ∀ op ∈ exposedBodyOps body,
      (∀ p ∈ pref, p.tier = .elided ∨ lookupArm p.arms op = none) → op ∈ usedOps) :
    evalCtl (pref ++ pruneAndDemoteActive h usedOps :: outer) body =
      evalCtl (pref ++ h :: outer) body := by
  induction body generalizing pref with
  | val n => rfl
  | perform op arg kAdd =>
    unfold evalCtl
    apply dispatchOp_prefix_eq
    intro hpass
    exact dispatchOp_pruneAndDemoteActive_eq h usedOps outer op arg _ (hcov op (by simp [exposedBodyOps]) hpass)
  | seqPerform op arg rest ih =>
    unfold evalCtl
    have hrest : evalCtl (pref ++ pruneAndDemoteActive h usedOps :: outer) rest =
        evalCtl (pref ++ h :: outer) rest := by
      apply ih
      intro op' hop' hpass
      exact hcov op' (by simp [exposedBodyOps, hop']) hpass
    rw [hrest]
    apply dispatchOp_prefix_eq
    intro hpass
    exact dispatchOp_pruneAndDemoteActive_eq h usedOps outer op arg _ (hcov op (by simp [exposedBodyOps]) hpass)
  | withInner inner innerBody ih =>
    unfold evalCtl
    change evalCtl ((inner :: pref) ++ pruneAndDemoteActive h usedOps :: outer) innerBody =
      evalCtl ((inner :: pref) ++ h :: outer) innerBody
    apply ih
    intro op hop hpass
    have hinner : inner.tier = .elided ∨ lookupArm inner.arms op = none :=
      hpass inner (List.mem_cons_self)
    have hexp : op ∈ exposedBodyOps (.withInner inner innerBody) := by
      simp [exposedBodyOps]
      exact ⟨hop, hinner⟩
    exact hcov op hexp (fun p hp => hpass p (List.mem_cons_of_mem inner hp))

/-- Positive soundness theorem for `specialize_ctl` Phase 0 (unused arm pruning & stackful->fast
demotion): whenever `usedOps` over-approximates every exposed op of `body`, pruning dead arms
and demoting `WithCtl` -> `WithCtlFast` (or `.elided`) produces the EXACT same runtime result
for every outer handler stack. -/
theorem specialize_ctl_prune_and_demote_sound (h : CtlHandler) (usedOps : List OpId)
    (outer : List CtlHandler) (body : CtlBody)
    (hcov : coversExposed usedOps body) :
    evalCtl (pruneAndDemoteActive h usedOps :: outer) body =
      evalCtl (h :: outer) body :=
  evalCtl_pruneAndDemote_aux body [] h usedOps outer (fun op hop _ => hcov op hop)

/-- Red-line counterexample 2a: dropping `coversExposed` (pruning an arm that `body` actually
invokes, e.g. via an opaque or concurrently spawned callee) causes observable divergence. -/
theorem specialize_ctl_redline_used_arm_pruned_diverges :
    ∃ (h : CtlHandler) (usedOps : List OpId) (body : CtlBody),
      ¬ coversExposed usedOps body ∧
      evalCtl [pruneAndDemoteActive h usedOps] body ≠ evalCtl [h] body := by
  let arm : CtlArm := { op := 0, isStackful := false, delta := 10, postAdd := 0 }
  let h : CtlHandler := { tier := .stackful, arms := [arm] }
  let body : CtlBody := .perform 0 5 1
  refine ⟨h, [], body, ?_, ?_⟩
  · intro hcov
    have : 0 ∈ ([] : List OpId) := hcov 0 List.mem_cons_self
    cases this
  · decide

/-- Red-line counterexample 2b: demoting a genuinely non-tail-resuming (`isStackful = true`)
arm to `.fast` drops the post-resume continuation (`+100`) and diverges from `.stackful`. -/
theorem specialize_ctl_redline_stackful_arm_demoted_diverges :
    ∃ (arm : CtlArm) (body : CtlBody),
      arm.isStackful = true ∧
      evalCtl [{ tier := .fast, arms := [arm] }] body ≠
        evalCtl [{ tier := .stackful, arms := [arm] }] body := by
  let arm : CtlArm := { op := 0, isStackful := true, delta := 10, postAdd := 100 }
  let body : CtlBody := .perform 0 5 1
  refine ⟨arm, body, rfl, ?_⟩
  decide

/-- Red-line counterexample 2c: specializing an outer handler directly to a `body` operation
WITHOUT checking inner-handler orthogonality (`inner` shadows `op = 0`) causes divergence. -/
theorem specialize_ctl_redline_non_orthogonal_inner_handler_diverges :
    ∃ (outerH innerH : CtlHandler) (body : CtlBody),
      (lookupArm innerH.arms 0).isSome = true ∧
      evalCtl [outerH] body ≠ evalCtl [innerH, outerH] body := by
  let outerH : CtlHandler :=
    { tier := .fast, arms := [{ op := 0, isStackful := false, delta := 10, postAdd := 0 }] }
  let innerH : CtlHandler :=
    { tier := .fast, arms := [{ op := 0, isStackful := false, delta := 99, postAdd := 0 }] }
  let body : CtlBody := .perform 0 5 0
  refine ⟨outerH, innerH, body, rfl, ?_⟩
  decide

end SpecializeCtl

/-! ============================================================================
    Pass 3: `opt_derive` (Tier 1 Static Uniqueness In-Place Reuse & Tier 2 Bypass)
    ============================================================================ -/

section DeriveReuse

/-- Snapshot heap containing a root record `(rootField, childPtr)` and a shared child object
`childField` (modeling `Outer.{ inner: Inner.{ v }, tag }`). -/
structure DeriveHeap where
  rootVal : Int
  childVal : Int
  deriving Repr, DecidableEq

/-- A `derive(d)` update body:
- `newRootVal`: value written to `d.rootVal`;
- `mutatesChild`: `true` iff the body also mutates `d.inner.v := newChildVal`;
- `panics`: `true` iff the body panics before `DraftCommit` (caught by `Panic::recover`). -/
structure DeriveBody where
  newRootVal : Int
  mutatesChild : Bool
  newChildVal : Int
  panics : Bool
  deriving Repr, DecidableEq

/-- Caller observation context after `derive`:
- `observeBaseNormal`: caller reads `base.rootVal` on normal exit (`!baseDeadNormal`);
- `observeBaseUnwind`: `Panic::recover` / `defer` reads `base.rootVal` on panic (`!baseDeadUnwind`);
- `observeBaseChild`: caller reads `base.inner.v` after `derive` (always possible if child is shared!). -/
structure DeriveObserver where
  observeBaseNormal : Bool
  observeBaseUnwind : Bool
  observeBaseChild : Bool
  deriving Repr, DecidableEq

/-- Observable program output: `(normalResultOrRecovered, observedBaseRoot, observedBaseChild)`. -/
structure DeriveOutcome where
  resultRoot : Int
  resultChild : Int
  seenBaseRoot : Int
  seenBaseChild : Int
  deriving Repr, DecidableEq

/-- Reference copy-on-write `derive` semantics:
- Normal exit: `base` stays completely untouched; result reflects both root and child edits.
- Panic exit (under `Panic::recover`): draft is aborted; `base` and `base.child` stay untouched! -/
def evalDeriveCoW (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver) : DeriveOutcome :=
  if b.panics then
    { resultRoot := 0
    , resultChild := 0
    , seenBaseRoot := if obs.observeBaseUnwind then h.rootVal else 0
    , seenBaseChild := if obs.observeBaseChild then h.childVal else 0 }
  else
    { resultRoot := b.newRootVal
    , resultChild := if b.mutatesChild then b.newChildVal else h.childVal
    , seenBaseRoot := if obs.observeBaseNormal then h.rootVal else 0
    , seenBaseChild := if obs.observeBaseChild then h.childVal else 0 }

/-- Tier 1 static uniqueness in-place reuse (`opt_derive.rs` Tier 1):
Mutates `base` directly in place BEFORE any panic, and mutates `child` directly if
`mutatesChild = true`! -/
def evalDeriveInPlace (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver) : DeriveOutcome :=
  let hMut : DeriveHeap :=
    { rootVal := b.newRootVal
    , childVal := if b.mutatesChild then b.newChildVal else h.childVal }
  if b.panics then
    { resultRoot := 0
    , resultChild := 0
    , seenBaseRoot := if obs.observeBaseUnwind then hMut.rootVal else 0
    , seenBaseChild := if obs.observeBaseChild then hMut.childVal else 0 }
  else
    { resultRoot := hMut.rootVal
    , resultChild := hMut.childVal
    , seenBaseRoot := if obs.observeBaseNormal then hMut.rootVal else 0
    , seenBaseChild := if obs.observeBaseChild then hMut.childVal else 0 }

/-- Tier 2 draft-table bypass (`opt_derive.rs` Tier 2):
Allocates a fresh shallow copy of the root record (leaving `base.rootVal` untouched on both
normal and unwind paths), while sharing `base.child`! -/
def evalDeriveShallowCopy (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver) : DeriveOutcome :=
  let childAfter := if b.mutatesChild then b.newChildVal else h.childVal
  if b.panics then
    { resultRoot := 0
    , resultChild := 0
    , seenBaseRoot := if obs.observeBaseUnwind then h.rootVal else 0
    , seenBaseChild := if obs.observeBaseChild then childAfter else 0 }
  else
    { resultRoot := b.newRootVal
    , resultChild := childAfter
    , seenBaseRoot := if obs.observeBaseNormal then h.rootVal else 0
    , seenBaseChild := if obs.observeBaseChild then childAfter else 0 }

/-- Positive soundness theorem 3a (`opt_derive` Tier 1): when `base` is dead on BOTH normal
AND unwind paths (`observeBaseNormal = false ∧ observeBaseUnwind = false`) and mutations are
strictly root-only (`mutatesChild = false`), in-place reuse is observationally identical to
copy-on-write `derive` even across panics and shared children! -/
theorem derive_tier1_inplace_sound (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver)
    (hdeadNorm : obs.observeBaseNormal = false)
    (hdeadUnw : obs.observeBaseUnwind = false)
    (hrootOnly : b.mutatesChild = false) :
    evalDeriveInPlace h b obs = evalDeriveCoW h b obs := by
  unfold evalDeriveInPlace evalDeriveCoW
  cases b.panics <;> simp [hdeadNorm, hdeadUnw, hrootOnly]

/-- Positive soundness theorem 3b (`opt_derive` Tier 2): even when `base` is LIVE on normal
AND/OR unwind paths (e.g., function parameter or `Panic::recover`), if mutations are strictly
root-only (`mutatesChild = false`), shallow root copy bypassing the runtime draft table is
observationally identical to copy-on-write `derive`! -/
theorem derive_tier2_shallow_copy_sound (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver)
    (hrootOnly : b.mutatesChild = false) :
    evalDeriveShallowCopy h b obs = evalDeriveCoW h b obs := by
  unfold evalDeriveShallowCopy evalDeriveCoW
  cases b.panics <;> simp [hrootOnly]

/-- Red-line counterexample 3a: dropping `observeBaseUnwind = false` (base observed in
`Panic::recover` / `defer`) causes Tier 1 in-place reuse to return corrupted `999` instead of `42`. -/
theorem derive_redline_unwind_live_base_corrupted :
    ∃ (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver),
      obs.observeBaseNormal = false ∧
      obs.observeBaseUnwind = true ∧
      b.mutatesChild = false ∧
      evalDeriveInPlace h b obs ≠ evalDeriveCoW h b obs := by
  refine ⟨{ rootVal := 42, childVal := 10 },
          { newRootVal := 999, mutatesChild := false, newChildVal := 10, panics := true },
          { observeBaseNormal := false, observeBaseUnwind := true, observeBaseChild := false },
          rfl, rfl, rfl, ?_⟩
  decide

/-- Red-line counterexample 3b: dropping `mutatesChild = false` (allowing nested `d.inner.v = 99`)
corrupts `base.inner.v` under BOTH Tier 1 in-place reuse AND Tier 2 shallow root copy! -/
theorem derive_redline_shared_child_mutated_corrupted :
    ∃ (h : DeriveHeap) (b : DeriveBody) (obs : DeriveObserver),
      obs.observeBaseNormal = false ∧
      obs.observeBaseUnwind = false ∧
      b.mutatesChild = true ∧
      evalDeriveInPlace h b obs ≠ evalDeriveCoW h b obs ∧
      evalDeriveShallowCopy h b obs ≠ evalDeriveCoW h b obs := by
  refine ⟨{ rootVal := 1, childVal := 10 },
          { newRootVal := 1, mutatesChild := true, newChildVal := 99, panics := false },
          { observeBaseNormal := false, observeBaseUnwind := false, observeBaseChild := true },
          rfl, rfl, rfl, ?_, ?_⟩ <;> decide

/-- Red-line counterexample 3c: dropping per-iteration freshness (reusing a loop-outer `base`
in place across 2 loop iterations) corrupts iteration 2's base input (`3 -> 4 -> 5` instead of
`3 + 0 = 3` and `3 + 1 = 4`). -/
def loopOuterDeriveCoW (baseInit : Int) : Int :=
  let iter0 := baseInit + 0
  let iter1 := baseInit + 1
  iter0 + iter1 + baseInit

def loopOuterDeriveInPlace (baseInit : Int) : Int :=
  let base1 := baseInit + 0
  let base2 := base1 + 1
  base1 + base2 + base2

theorem derive_redline_loop_outer_base_corrupted :
    ∃ (baseInit : Int), loopOuterDeriveInPlace baseInit ≠ loopOuterDeriveCoW baseInit := by
  refine ⟨3, ?_⟩
  decide

end DeriveReuse

end AccessModel.PassSoundness
