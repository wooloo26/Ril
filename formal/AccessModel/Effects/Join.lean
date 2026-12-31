import AccessModel.Effects.Ctl
import AccessModel.Effects.Results

/-! Structured joins consume a list of branch inputs in structural order.
The scheduler can regroup adjacent slots into a binary tree. These results
assume that each leaf's summary and capture list have been established by
the access analysis, and that each leaf reports a completion. -/
namespace AccessModel.StructuredJoin

open CoreCtl

inductive Fork (α : Type) where
  | empty
  | leaf (branch : α)
  | pair (left right : Fork α)

def slots : Fork α → List α
  | .empty => []
  | .leaf b => [b]
  | .pair l r => slots l ++ slots r

/-- The relation can include read/write overlap and disjoint view evidence. -/
def compatible (rel : α → α → Prop) : Fork α → Prop
  | .empty | .leaf _ => True
  | .pair l r =>
    compatible rel l ∧ compatible rel r ∧ ∀ a ∈ slots l, ∀ b ∈ slots r, rel a b

theorem all_pairs (rel : α → α → Prop) (tree : Fork α) :
    compatible rel tree ↔ (slots tree).Pairwise rel := by
  induction tree with
  | empty => simp [compatible, slots]
  | leaf => simp [compatible, slots]
  | pair l r hl hr => simp only [compatible, slots, List.pairwise_append, hl, hr]

/-- Includes effects of the activated callbacks, separate from evaluating
the expressions that produce them and the scheduler's own effect row. -/
def activated : Fork Summary → Summary
  | .empty => {}
  | .leaf branch => branch
  | .pair l r => (activated l).combine (activated r)

theorem effects_exact (tree : Fork Summary) :
    (activated tree).effects = (slots tree).flatMap SummaryOf.effects := by
  induction tree with
  | empty => rfl
  | leaf => simp [activated, slots]
  | pair l r hl hr => simp [activated, Summary.combine, slots, hl, hr]

/-- Only a panic interrupts delivery. An ordinary fallible value has type
`α` and follows the same success case as every other branch result. -/
def merge : Except ε (List α) → Except ε (List α) → Except ε (List α)
  | .error first, _ => .error first
  | .ok _, .error later => .error later
  | .ok xs, .ok ys => .ok (xs ++ ys)

def ordered : List (Except ε α) → Except ε (List α)
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok x :: xs => merge (.ok [x]) (ordered xs)

def collect : Fork (Except ε α) → Except ε (List α)
  | .empty => .ok []
  | .leaf (.ok x) => .ok [x]
  | .leaf (.error e) => .error e
  | .pair l r => merge (collect l) (collect r)

private theorem ordered_append (xs ys : List (Except ε α)) :
    ordered (xs ++ ys) = merge (ordered xs) (ordered ys) := by
  induction xs with
  | nil =>
    rw [List.nil_append, ordered]
    cases ordered ys <;> rfl
  | cons x xs ih =>
    cases x with
    | error => rfl
    | ok =>
      rw [List.cons_append, ordered, ih, ordered]
      cases ordered xs <;> cases ordered ys <;> simp [merge]

/-- All parenthesizations deliver the same slots or the same first panic. -/
theorem collect_ordered (tree : Fork (Except ε α)) :
    collect tree = ordered (slots tree) := by
  induction tree with
  | empty => rfl
  | leaf x => cases x <;> rfl
  | pair l r hl hr => simp only [collect, slots, hl, hr, ordered_append]

/-- Each one-shot capture contributes its live owner ID at construction.
Reusable branches can occur repeatedly and contribute no such claim. -/
def transfer : List Nat → LinearState → Option LinearState
  | [], st => some st
  | id :: rest, st => (consumeLinear st id false).bind (transfer rest)

def live (st : LinearState) (id : Nat) : Prop :=
  ∃ e ∈ st.entries, e.id = id ∧ e.consumed = false

private theorem consume_step {before after : LinearState} {id : Nat}
    (h : consumeLinear before id false = some after) :
    live before id ∧ ∀ key, live after key → key ≠ id ∧ live before key := by
  unfold consumeLinear at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · contradiction
  · rename_i found lookup
    split at h
    · contradiction
    · rename_i fresh
      cases h
      have hid : decide (found.id = id) = true := List.find?_some (p := fun e : LinearEntry => decide (e.id = id)) lookup
      refine ⟨⟨found, List.mem_of_find?_eq_some lookup, of_decide_eq_true hid,
        by simpa using fresh⟩, ?_⟩
      intro key active
      obtain ⟨e, mem, he, unused⟩ := active
      obtain ⟨old, inOld, rfl⟩ := List.mem_map.mp mem
      by_cases same : old.id = id
      · simp [same] at unused
      · simp only [same, ↓reduceIte] at he unused
        exact ⟨he ▸ same, old, inOld, he, unused⟩

theorem transfer_once {claims : List Nat} {before after : LinearState}
    (ok : transfer claims before = some after) :
    claims.Nodup ∧ (∀ id ∈ claims, live before id) ∧
      ∀ id, live after id → id ∉ claims ∧ live before id := by
  induction claims generalizing before with
  | nil =>
    simp [transfer] at ok
    subst after
    simp
  | cons id rest ih =>
    rw [transfer] at ok
    cases hc : consumeLinear before id false with
    | none => simp [hc] at ok
    | some mid =>
      rw [hc, Option.bind_some] at ok
      obtain ⟨fresh, previous⟩ := consume_step hc
      obtain ⟨unique, active, outside⟩ := ih ok
      refine ⟨List.nodup_cons.mpr ⟨?_, unique⟩, ?_, ?_⟩
      · intro mem
        exact (previous id (active id mem)).1 rfl
      · intro key mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact fresh
        · exact (previous key (active key tail)).2
      · intro key still
        obtain ⟨absent, earlier⟩ := outside key still
        obtain ⟨other, initial⟩ := previous key earlier
        exact ⟨by simp [other, absent], initial⟩

/-- A propagation exit transfers only the failed slot's graph. A pending
inspection in another slot prevents that exit. -/
theorem pending_sibling_blocks_propagation
    (world : ResultInspection.World) (root : ResultInspection.Constructor) (sibling : Nat)
    (selected : world.constructors.find? (·.path.isEmpty) = some root)
    (failure : root.tag = "Err" ∨ root.tag = "None")
    (pending : sibling ∈ world.pending)
    (separate : sibling ∉ world.constructors.filterMap ResultInspection.Constructor.obligation) :
    ResultInspection.canPropagate world = false := by
  have fails : (root.tag == "Err" || root.tag == "None") = true := by
    rcases failure with h | h <;> simp [h]
  simp only [ResultInspection.canPropagate, selected, fails, ↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact separate (List.contains_iff_mem.mp (List.all_eq_true.mp allowed sibling pending))

end AccessModel.StructuredJoin
