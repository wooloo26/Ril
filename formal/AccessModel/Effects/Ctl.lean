import AccessModel.Access.Scoped

/-! One-shot algebraic `ctl(...)` continuations, must-consume linearity (`E0625`),
projected/double invocation rejection (`E0553` / `E0549`), `^mut` downgrade
prohibition across unhandled effects (`E0523` / `E0524`), and `K-IFACE`
`no_ctl_params` (`E0616`). -/
namespace AccessModel.CoreCtl

open Integrated

inductive LinearKind where
  | ctlContinuation | opaqueMustConsume | userLinear
  deriving Repr, DecidableEq

structure LinearEntry where
  id : Nat
  kind : LinearKind
  consumed : Bool := false
  armedDefer : Option Nat := none
  deriving Repr, DecidableEq

structure LinearState where
  boundary : Nat
  entries : List LinearEntry := []
  deriving Repr, DecidableEq

/-- Direct root consumption of a linear value (`k(...)`, `abort(new k)`, or
`close(new h)`). Projected paths (`obj.k()`) are rejected (`E0553`), and
already-consumed entries cannot be used a second time (`E0549`). -/
def consumeLinear (st : LinearState) (targetId : Nat) (projected : Bool) : Option LinearState :=
  if projected then none
  else
    match st.entries.find? (fun e => decide (e.id = targetId)) with
    | none => none
    | some entry =>
      if entry.consumed then none
      else
        some { st with
          entries := st.entries.map fun e =>
            if e.id = targetId then { e with consumed := true } else e }

/-- Arm a lexical `defer` at `deferScope` to manage a live must-consume value. -/
def armDefer (st : LinearState) (targetId deferScope : Nat) : Option LinearState :=
  match st.entries.find? (fun e => decide (e.id = targetId)) with
  | none => none
  | some entry =>
    if !entry.consumed && decide (st.boundary ≤ deferScope) then
      some { st with
        entries := st.entries.map fun e =>
          if e.id = targetId then { e with armedDefer := some deferScope } else e }
    else none

/-- Crossing an unhandled `ctl` operation requires every unconsumed must-consume
value to be managed by an armed `defer` inside the current `ctl` boundary (`E0625`). -/
def canCrossUnhandledCtl (st : LinearState) : Bool :=
  st.entries.all fun entry =>
    entry.consumed || entry.armedDefer.any (fun s => decide (st.boundary ≤ s))

/-- Executing armed `defer` actions at scope exit discharges their managed entries. -/
def runArmedDefers (st : LinearState) : LinearState :=
  { st with
    entries := st.entries.map fun e =>
      if e.armedDefer.isSome then { e with consumed := true } else e }

/-- Normal or unwinding scope exit requires all must-consume entries to be consumed (`E0625`). -/
def canExitLinearScope (st : LinearState) : Bool :=
  st.entries.all LinearEntry.consumed

theorem projected_ctl_invocation_rejected {st : LinearState} {targetId : Nat} :
    consumeLinear st targetId true = none := rfl

theorem double_ctl_consumption_rejected
    {st next : LinearState} {targetId : Nat} {anyProjected : Bool}
    (h : consumeLinear st targetId false = some next) :
    consumeLinear next targetId anyProjected = none := by
  unfold consumeLinear at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hf : st.entries.find? (fun e => decide (e.id = targetId)) with
  | none => simp [hf] at h
  | some entry =>
    have hid : entry.id = targetId := of_decide_eq_true
      (List.find?_some (p := fun candidate : LinearEntry => decide (candidate.id = targetId)) hf)
    simp only [hf] at h
    cases hc : entry.consumed with
    | true => simp [hc] at h
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst next
      cases anyProjected with
      | true => rfl
      | false =>
        unfold consumeLinear
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfindNext :
            ((st.entries.map fun e => if e.id = targetId then { e with consumed := true } else e).find?
              (fun e => decide (e.id = targetId))) = some { entry with consumed := true } := by
          rw [List.find?_map]
          have keepId : ∀ candidate : LinearEntry,
              (if candidate.id = targetId then { candidate with consumed := true } else candidate).id =
                candidate.id := by
            intro candidate; split <;> rfl
          simp only [Function.comp_def, keepId, hf, Option.map_some, hid, ↓reduceIte]
        simp [hfindNext]

theorem unarmed_must_consume_blocks_unhandled_ctl
    {st : LinearState} {entry : LinearEntry}
    (hm : entry ∈ st.entries) (hunc : entry.consumed = false) (hunarmed : entry.armedDefer = none) :
    canCrossUnhandledCtl st = false := by
  cases hc : canCrossUnhandledCtl st with
  | false => rfl
  | true =>
    have hall := List.all_eq_true.mp hc entry hm
    simp [hunc, hunarmed] at hall

theorem unconsumed_linear_blocks_exit
    {st : LinearState} {entry : LinearEntry}
    (hm : entry ∈ st.entries) (hunc : entry.consumed = false) :
    canExitLinearScope st = false := by
  cases hc : canExitLinearScope st with
  | false => rfl
  | true =>
    have hall := List.all_eq_true.mp hc entry hm
    simp [hunc] at hall

theorem armed_entries_discharged_on_exit {st : LinearState}
    (hcross : canCrossUnhandledCtl st = true) :
    canExitLinearScope (runArmedDefers st) = true := by
  simp only [canExitLinearScope, runArmedDefers, List.all_map, List.all_eq_true, Function.comp_def]
  intro entry hm
  have hEntry := List.all_eq_true.mp hcross entry hm
  simp only [Bool.or_eq_true] at hEntry
  rcases hEntry with hcons | harm
  · split <;> simp [hcons]
  · cases hd : entry.armedDefer with
    | none => simp [hd] at harm
    | some _ => simp

/-- Across unhandled `ctl`, open `@`, or unhandled `@Eff`, a `^mut` shared writer
cannot downgrade to exclusive `mut` (`E0523`) or read-only `ref` (`E0524`). -/
def canPassSharedAs (argAccess : Access) (paramMode : ParameterMode)
    (mayPerformUnhandledEffect : Bool) : Bool :=
  !(decide (argAccess = .shared) && mayPerformUnhandledEffect &&
    (decide (paramMode = .mutable) || decide (paramMode = .observe)))

theorem shared_writer_forbids_downgrade_across_unhandled_effect
    {paramMode : ParameterMode}
    (hmode : paramMode = .mutable ∨ paramMode = .observe) :
    canPassSharedAs .shared paramMode true = false := by
  rcases hmode with rfl | rfl <;> rfl

/-- `K-IFACE` separate-compilation guard: an open-`@` callback parameter marked in
`no_ctl_params` (invoked inside `defer` or a `fn` handler arm) rejects any
argument that may perform an unhandled `ctl` effect (`E0616`). -/
def checkNoCtlCall (noCtlParams : List Nat) (argIdx : Nat) (argMayPerformCtl : Bool) : Bool :=
  !(noCtlParams.contains argIdx && argMayPerformCtl)

theorem no_ctl_param_rejects_ctl_callback {noCtlParams : List Nat} {argIdx : Nat}
    (hmem : argIdx ∈ noCtlParams) :
    checkNoCtlCall noCtlParams argIdx true = false := by
  simp [checkNoCtlCall, hmem]

/-- Call-scoped `ref`/`mut` access on linear values: `ctl(...)` continuations remain
strictly mode-free (`E0401`), while live user-defined `linear type` / `opaque linear type`
values permit call-scoped `ref` (`.observe`) and `mut` (`.mutable`) without consuming the
binding, and forbid shared `^mut` (`.retained`) and post-consumption access (`E0549`). -/
def canScopedBorrow (kind : LinearKind) (mode : ParameterMode) (entry : LinearEntry) : Bool :=
  match kind with
  | .ctlContinuation => false
  | .opaqueMustConsume | .userLinear =>
    !entry.consumed && (decide (mode = .observe) || decide (mode = .mutable))

/-- Arming a lexical `defer` across unhandled `ctl` requires the `defer` body to actually
consume the linear obligation (a read-only `defer` such as `defer peek(ref f)` does not arm). -/
def armDeferIfConsumes (st : LinearState) (targetId deferScope : Nat)
    (deferBodyConsumes : Bool) : Option LinearState :=
  if !deferBodyConsumes then none
  else armDefer st targetId deferScope

/-- Returning a linear binding after running scope `defer`s requires the entry to remain live
(not consumed by `defer`, `E0549`). -/
def canReturnAfterDefer (st : LinearState) (targetId : Nat) : Bool :=
  match (runArmedDefers st).entries.find? (fun e => decide (e.id = targetId)) with
  | some entry => !entry.consumed
  | none => false

theorem ctl_forbids_scoped_borrow {mode : ParameterMode} {entry : LinearEntry} :
    canScopedBorrow .ctlContinuation mode entry = false := rfl

theorem user_linear_forbids_shared_borrow {entry : LinearEntry} :
    canScopedBorrow .userLinear .retained entry = false := by
  simp [canScopedBorrow]

theorem non_consuming_defer_cannot_arm {st : LinearState} {targetId deferScope : Nat} :
    armDeferIfConsumes st targetId deferScope false = none := rfl

theorem return_after_defer_consume_rejected
    {st armed : LinearState} {targetId deferScope : Nat}
    (h : armDefer st targetId deferScope = some armed) :
    canReturnAfterDefer armed targetId = false := by
  unfold armDefer at h
  cases hf : st.entries.find? (fun e => decide (e.id = targetId)) with
  | none => simp [hf] at h
  | some entry =>
    have hid : entry.id = targetId := of_decide_eq_true
      (List.find?_some (p := fun candidate : LinearEntry => decide (candidate.id = targetId)) hf)
    simp only [hf] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst armed
      unfold canReturnAfterDefer runArmedDefers
      have hfind :
          (((st.entries.map fun e =>
              if e.id = targetId then { e with armedDefer := some deferScope } else e).map fun e =>
              if e.armedDefer.isSome then { e with consumed := true } else e).find?
            (fun e => decide (e.id = targetId))) =
            some { entry with armedDefer := some deferScope, consumed := true } := by
        rw [List.find?_map, List.find?_map]
        have keepId : ∀ candidate : LinearEntry,
            (if (if candidate.id = targetId then { candidate with armedDefer := some deferScope } else candidate).armedDefer.isSome
              then { (if candidate.id = targetId then { candidate with armedDefer := some deferScope } else candidate) with consumed := true }
              else if candidate.id = targetId then { candidate with armedDefer := some deferScope } else candidate).id =
              candidate.id := by
          intro candidate
          by_cases hc : candidate.id = targetId
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            split <;> rfl
        simp only [Function.comp_def, keepId, hf, Option.map_some, hid, ↓reduceIte, Option.isSome_some]
      rw [hfind]
      rfl
    · simp at h

/-- Each normal cleanup path lists the outer bindings it consumes, after
grouping their linear components by binding. Locals and reads do not count. -/
def conditionalTarget (paths : List (List Nat)) : Option Nat :=
  match paths with
  | [owner] :: rest =>
    if rest.all (· == [owner]) then some owner else none
  | _ => none

theorem conditional_target_exact {paths : List (List Nat)} {owner : Nat}
    (h : conditionalTarget paths = some owner) :
    paths ≠ [] ∧ ∀ path ∈ paths, path = [owner] := by
  unfold conditionalTarget at h
  split at h
  · rename_i key rest
    split at h
    · rename_i same
      cases h
      simp only [List.all_eq_true, beq_iff_eq] at same
      exact ⟨List.cons_ne_nil _ _, fun path mem =>
        (List.mem_cons.mp mem).elim id (same path)⟩
    · contradiction
  · contradiction

/-- A guarded action is executed only for a live entry at this exit. -/
def runsConditional (e : LinearEntry) : Bool :=
  e.armedDefer.isSome && !e.consumed

theorem transfer_disarms_cleanup {st next : LinearState} {targetId : Nat}
    (h : consumeLinear st targetId false = some next) :
    ∀ e ∈ next.entries, e.id = targetId → runsConditional e = false := by
  unfold consumeLinear at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      intro e mem he
      obtain ⟨previous, _, rfl⟩ := List.mem_map.mp mem
      by_cases owner : previous.id = targetId
      · simp [runsConditional, owner]
      · simp [owner] at he

/-- The current argument or member list owns these reservations. Only
completion transfers them. An early exit observes the original entries. -/
def finishMembers (st : LinearState) (reserved : List Nat) (complete : Bool) : Option LinearState :=
  if complete then
    reserved.foldlM (fun current id => consumeLinear current id false) st
  else some st

theorem member_transfer_exact {st next : LinearState} {reserved : List Nat} {complete : Bool}
    (h : finishMembers st reserved complete = some next) :
    next.entries = st.entries.map (fun e =>
      if complete && reserved.contains e.id then { e with consumed := true } else e) := by
  cases complete with
  | false =>
    simp [finishMembers] at h
    subst next
    simp
  | true =>
    simp only [finishMembers, ↓reduceIte, Bool.true_and] at *
    induction reserved generalizing st with
    | nil =>
      simp at h
      subst next
      simp
    | cons id rest ih =>
      simp only [List.foldlM_cons] at h
      cases first : consumeLinear st id false with
      | none => simp [first] at h
      | some mid =>
        simp [first] at h
        rw [ih h]
        unfold consumeLinear at first
        simp only [Bool.false_eq_true, ↓reduceIte] at first
        split at first
        · contradiction
        · split at first
          · contradiction
          · cases first
            rw [List.map_map]
            apply List.map_congr_left
            intro e _
            by_cases owner : e.id = id <;> simp [owner]

end AccessModel.CoreCtl
