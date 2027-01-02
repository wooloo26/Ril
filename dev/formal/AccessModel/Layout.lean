/-! Formal verification of `--target c --freestanding` memory layout computation and
32-bit / 64-bit unsigned boundary arithmetic, mirroring:
- `crates/lang-ty/src/layout.rs` (`align_up`, `apply_layout_attrs`, `flat_fields_layout`, fixed `[N]T` stride);
- `crates/lang-ty/src/check.rs` (`field_offset_of_ty`);
- `crates/lang-cgen-c/runtime/include/ril_rt_arena.h` (`(pos + mask) & ~mask` with overflow guard).

All proofs are kernel-checked with zero `sorry`, zero `native_decide`, and paired red-line
counterexamples locking down power-of-two alignment, unsigned overflow guards, and field padding. -/
namespace AccessModel.Layout

/-! ### 1. Alignment Arithmetic (`alignUp`, `alignUpChecked`, and Power-of-Two Bitmask Equivalence) -/

def effAlign (align : Nat) : Nat := max align 1

theorem effAlign_pos (align : Nat) : 0 < effAlign align := by
  unfold effAlign; omega

theorem effAlign_ge_one (align : Nat) : 1 ≤ effAlign align := by
  unfold effAlign; omega

/-- Exact model of `TypedProgram::align_up` in `crates/lang-ty/src/layout.rs`. -/
def alignUp (offset align : Nat) : Nat :=
  ((offset + (effAlign align - 1)) / effAlign align) * effAlign align

/-- Overflow-checked `align_up` matching `offset.checked_add(a - 1).map(|v| (v / a) * a)`
against `maxVal` (`2^32 - 1` for 32-bit MCU, `2^64 - 1` for 64-bit host). -/
def alignUpChecked (offset align maxVal : Nat) : Option Nat :=
  if offset + (effAlign align - 1) ≤ maxVal then
    some (((offset + (effAlign align - 1)) / effAlign align) * effAlign align)
  else
    none

theorem alignUp_divisible (offset align : Nat) : effAlign align ∣ alignUp offset align := by
  unfold alignUp
  exact Nat.dvd_mul_left (effAlign align) ((offset + (effAlign align - 1)) / effAlign align)

theorem alignUp_ge (offset align : Nat) : offset ≤ alignUp offset align := by
  unfold alignUp
  have ha : 0 < effAlign align := effAlign_pos align
  have hmod : (offset + (effAlign align - 1)) % effAlign align < effAlign align :=
    Nat.mod_lt _ ha
  have hdiv := Nat.div_add_mod (offset + (effAlign align - 1)) (effAlign align)
  rw [Nat.mul_comm] at hdiv
  omega

theorem alignUp_lt_add (offset align : Nat) : alignUp offset align < offset + effAlign align := by
  unfold alignUp
  have ha : 0 < effAlign align := effAlign_pos align
  have hdiv := Nat.div_add_mod (offset + (effAlign align - 1)) (effAlign align)
  rw [Nat.mul_comm] at hdiv
  omega

theorem alignUp_minimal (offset align m : Nat) (hle : offset ≤ m) (hdvd : effAlign align ∣ m) :
    alignUp offset align ≤ m := by
  unfold alignUp
  rcases hdvd with ⟨q, hq⟩
  subst hq
  have ha : 0 < effAlign align := effAlign_pos align
  have h1 : offset + (effAlign align - 1) < (q + 1) * effAlign align := by
    have : (q + 1) * effAlign align = effAlign align * q + effAlign align := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hdiv_lt : (offset + (effAlign align - 1)) / effAlign align < q + 1 :=
    (Nat.div_lt_iff_lt_mul ha).mpr h1
  have hdiv_le : (offset + (effAlign align - 1)) / effAlign align ≤ q := by omega
  calc
    ((offset + (effAlign align - 1)) / effAlign align) * effAlign align
        ≤ q * effAlign align := Nat.mul_le_mul_right _ hdiv_le
    _ = effAlign align * q := Nat.mul_comm _ _

theorem alignUp_mono {x y : Nat} (h : x ≤ y) (align : Nat) : alignUp x align ≤ alignUp y align := by
  unfold alignUp
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

theorem alignUp_idemp (offset align : Nat) :
    alignUp (alignUp offset align) align = alignUp offset align := by
  have hge := alignUp_ge (alignUp offset align) align
  have hmin := alignUp_minimal (alignUp offset align) align (alignUp offset align)
    (Nat.le_refl _) (alignUp_divisible offset align)
  omega

theorem alignUp_zero (align : Nat) : alignUp 0 align = 0 := by
  unfold alignUp
  have ha : 0 < effAlign align := effAlign_pos align
  have hlt : 0 + (effAlign align - 1) < effAlign align := by omega
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mul]

theorem alignUpChecked_some_iff (offset align maxVal r : Nat) :
    alignUpChecked offset align maxVal = some r ↔
      offset + (effAlign align - 1) ≤ maxVal ∧ r = alignUp offset align := by
  unfold alignUpChecked alignUp
  split
  · next h =>
    simp [h, eq_comm]
  · next h =>
    simp [h]

theorem alignUpChecked_no_overflow (offset align maxVal r : Nat)
    (h : alignUpChecked offset align maxVal = some r) :
    r ≤ maxVal ∧ offset ≤ r ∧ effAlign align ∣ r := by
  rcases (alignUpChecked_some_iff offset align maxVal r).mp h with ⟨hbound, rfl⟩
  have hle_sum : alignUp offset align ≤ offset + (effAlign align - 1) := by
    unfold alignUp
    have ha : 0 < effAlign align := effAlign_pos align
    have hdiv := Nat.div_add_mod (offset + (effAlign align - 1)) (effAlign align)
    rw [Nat.mul_comm] at hdiv
    omega
  exact ⟨Nat.le_trans hle_sum hbound, alignUp_ge offset align, alignUp_divisible offset align⟩

/-- Exact model of `ril_rt_arena.h:73`: `(pos + (a - 1)) & ~(a - 1)` on `w`-bit unsigned integers
(`w = 32` for 32-bit MCU, `w = 64` for 64-bit host). -/
def bvAlignUpMask {w : Nat} (pos a : BitVec w) : BitVec w :=
  (pos + (a - 1#w)) &&& ~~~(a - 1#w)

private theorem testBit_pow2_sub_one (k i : Nat) :
    (2 ^ k - 1).testBit i = decide (i < k) := by
  rw [Nat.testBit_two_pow_sub_one]

private theorem testBit_div_mul_pow2 (y k i : Nat) :
    ((y / 2 ^ k) * 2 ^ k).testBit i = if i < k then false else y.testBit i := by
  have hshift : (y / 2 ^ k) * 2 ^ k = (y >>> k) <<< k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [hshift, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp [hi, hge]
  · have hge : k ≤ i := by omega
    simp only [hi, ↓reduceIte, hge, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    congr 1
    omega

/-- Power-of-two bitmask equivalence theorem (kernel-checked for ALL bit-widths `w`, including
32-bit MCU and 64-bit host!): when `a = 2^k` (`k < w`) and `pos + (2^k - 1) < 2^w` (exact
`ril_rt_arena.h:70` guard `cur->pos <= SIZE_MAX - mask`), `(pos + (a - 1)) &&& ~~~(a - 1)`
equals `alignUp pos.toNat (2^k)` with zero overflow! -/
theorem bvAlignUpMask_eq_alignUp {w k : Nat} (hk : k < w) (pos : BitVec w)
    (hnoWrap : pos.toNat + (2 ^ k - 1) < 2 ^ w) :
    (bvAlignUpMask pos (BitVec.ofNat w (2 ^ k))).toNat = alignUp pos.toNat (2 ^ k) := by
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha_lt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have heff : effAlign (2 ^ k) = 2 ^ k := by unfold effAlign; omega
  have hmask_toNat : (BitVec.ofNat w (2 ^ k) - 1#w).toNat = 2 ^ k - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h1 : 2 ^ k % 2 ^ w = 2 ^ k := Nat.mod_eq_of_lt ha_lt
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    have hsub : 2 ^ w - 1 + 2 ^ k = 2 ^ w + (2 ^ k - 1) := by omega
    rw [hsub, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hsum_toNat : (pos + (BitVec.ofNat w (2 ^ k) - 1#w)).toNat = pos.toNat + (2 ^ k - 1) := by
    rw [BitVec.toNat_add, hmask_toNat]
    exact Nat.mod_eq_of_lt hnoWrap
  have htarget_lt : ((pos.toNat + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k < 2 ^ w := by
    have hle : ((pos.toNat + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k ≤ pos.toNat + (2 ^ k - 1) := by
      have hdiv := Nat.div_add_mod (pos.toNat + (2 ^ k - 1)) (2 ^ k)
      rw [Nat.mul_comm] at hdiv
      omega
    omega
  unfold alignUp
  rw [heff]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_div_mul_pow2]
  by_cases hiw : i < w
  · change (bvAlignUpMask pos (BitVec.ofNat w (2 ^ k))).getLsbD i = _
    unfold bvAlignUpMask
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    simp only [hiw, decide_true, Bool.true_and]
    change ((pos + (BitVec.ofNat w (2 ^ k) - 1#w)).toNat.testBit i &&
      !(BitVec.ofNat w (2 ^ k) - 1#w).toNat.testBit i) = _
    rw [hsum_toNat, hmask_toNat, testBit_pow2_sub_one]
    by_cases hik : i < k
    · simp [hik]
    · simp [hik]
  · have hge : w ≤ i := by omega
    have h1 : (bvAlignUpMask pos (BitVec.ofNat w (2 ^ k))).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hge)
    have h2 : (pos.toNat + (2 ^ k - 1)) < 2 ^ i :=
      Nat.lt_of_lt_of_le hnoWrap (Nat.pow_le_pow_right (by omega) hge)
    have hnotk : ¬ (i < k) := by omega
    simp only [hnotk, ↓reduceIte]
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ### 2. Sequential Struct Layout (`repr(C)`, `packed`, `align(N)`) -/

structure FieldSpec where
  size : Nat
  align : Nat
  deriving Repr, DecidableEq

structure LayoutAttrs where
  isPacked : Bool := false
  minAlign : Option Nat := none
  deriving Repr, DecidableEq

structure StructLayout where
  offsets : List Nat
  totalSize : Nat
  totalAlign : Nat
  deriving Repr, DecidableEq

def fieldEffAlign (attrs : LayoutAttrs) (f : FieldSpec) : Nat :=
  if attrs.isPacked then 1 else effAlign f.align

theorem fieldEffAlign_pos (attrs : LayoutAttrs) (f : FieldSpec) : 0 < fieldEffAlign attrs f := by
  unfold fieldEffAlign
  split
  · omega
  · exact effAlign_pos f.align

def computeFinalAlign (maxAlign : Nat) (attrs : LayoutAttrs) : Nat :=
  let baseAlign := if attrs.isPacked then 1 else effAlign maxAlign
  match attrs.minAlign with
  | some ma => max baseAlign (effAlign ma)
  | none => baseAlign

theorem computeFinalAlign_ge_one (maxAlign : Nat) (attrs : LayoutAttrs) :
    1 ≤ computeFinalAlign maxAlign attrs := by
  unfold computeFinalAlign
  cases hp : attrs.isPacked <;> cases hm : attrs.minAlign with
  | none =>
    simp only [effAlign, ↓reduceIte, Bool.false_eq_true]; omega
  | some ma =>
    simp only [effAlign, ↓reduceIte, Bool.false_eq_true]; omega

def applyLayoutAttrs (size maxAlign : Nat) (attrs : LayoutAttrs) : Nat × Nat :=
  let fa := computeFinalAlign maxAlign attrs
  (alignUp size fa, fa)

private def layoutFieldsAux (attrs : LayoutAttrs) :
    List FieldSpec → Nat → Nat → List Nat × Nat × Nat
  | [], curSize, curMaxAlign => ([], curSize, curMaxAlign)
  | f :: rest, curSize, curMaxAlign =>
    let fa := fieldEffAlign attrs f
    let off := alignUp curSize fa
    let nextSize := off + f.size
    let nextMaxAlign := max curMaxAlign fa
    let (restOffs, endSize, endAlign) := layoutFieldsAux attrs rest nextSize nextMaxAlign
    (off :: restOffs, endSize, endAlign)

/-- Exact model of `TypedProgram::flat_fields_layout` + `field_offset_of_ty`. -/
def layoutFields (fields : List FieldSpec) (attrs : LayoutAttrs) : StructLayout :=
  let (offs, rawSize, rawAlign) := layoutFieldsAux attrs fields 0 1
  let (totalSize, totalAlign) := applyLayoutAttrs rawSize rawAlign attrs
  { offsets := offs, totalSize := totalSize, totalAlign := totalAlign }

/-- Overflow-checked layout bounded by `maxVal` (`2^32 - 1` for 32-bit MCU, `2^64 - 1` for 64-bit). -/
private def layoutFieldsCheckedAux (attrs : LayoutAttrs) (maxVal : Nat) :
    List FieldSpec → Nat → Nat → Option (List Nat × Nat × Nat)
  | [], curSize, curMaxAlign => some ([], curSize, curMaxAlign)
  | f :: rest, curSize, curMaxAlign => do
    let fa := fieldEffAlign attrs f
    let off ← alignUpChecked curSize fa maxVal
    if off + f.size ≤ maxVal then
      let (restOffs, endSize, endAlign) ←
        layoutFieldsCheckedAux attrs maxVal rest (off + f.size) (max curMaxAlign fa)
      some (off :: restOffs, endSize, endAlign)
    else
      none

def layoutFieldsChecked (fields : List FieldSpec) (attrs : LayoutAttrs) (maxVal : Nat) :
    Option StructLayout := do
  let (offs, rawSize, rawAlign) ← layoutFieldsCheckedAux attrs maxVal fields 0 1
  let baseAlign := if attrs.isPacked then 1 else effAlign rawAlign
  let finalAlign := match attrs.minAlign with
    | some ma => max baseAlign (effAlign ma)
    | none => baseAlign
  let totalSize ← alignUpChecked rawSize finalAlign maxVal
  some { offsets := offs, totalSize := totalSize, totalAlign := finalAlign }

private theorem layoutFieldsAux_props (attrs : LayoutAttrs) (fields : List FieldSpec)
    (curSize curMaxAlign : Nat) (halign : 1 ≤ curMaxAlign) :
    let res := layoutFieldsAux attrs fields curSize curMaxAlign
    res.1.length = fields.length ∧
    curSize ≤ res.2.1 ∧
    curMaxAlign ≤ res.2.2 ∧
    (∀ i (hi : i < fields.length),
      let off := res.1[i]!
      let f := fields[i]
      curSize ≤ off ∧
      fieldEffAlign attrs f ∣ off ∧
      off + f.size ≤ res.2.1 ∧
      fieldEffAlign attrs f ≤ res.2.2) ∧
    (∀ i j (_hi : i < fields.length) (_hj : j < fields.length),
      i < j → res.1[i]! + fields[i].size ≤ res.1[j]!) := by
  induction fields generalizing curSize curMaxAlign with
  | nil =>
    simp [layoutFieldsAux]
  | cons f rest ih =>
    simp only [layoutFieldsAux]
    let fa := fieldEffAlign attrs f
    let off := alignUp curSize fa
    let nextSize := off + f.size
    let nextMax := max curMaxAlign fa
    have hfa_pos : 0 < fa := fieldEffAlign_pos attrs f
    have hfa_eff : effAlign fa = fa := by unfold effAlign; omega
    have hnextAlign : 1 ≤ nextMax := by omega
    have hih := ih nextSize nextMax hnextAlign
    rcases hih with ⟨hlen, hsz_le, hal_le, hfield, hnonov⟩
    have hoff_ge : curSize ≤ off := alignUp_ge curSize fa
    have hoff_dvd : fa ∣ off := by
      have := alignUp_divisible curSize fa
      rwa [hfa_eff] at this
    have hcur_le_next : curSize ≤ nextSize := by dsimp only [nextSize]; omega
    refine ⟨by simp only [List.length_cons]; exact congrArg (· + 1) hlen,
      Nat.le_trans hcur_le_next hsz_le,
      Nat.le_trans (Nat.le_max_left curMaxAlign fa) hal_le, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem!_cons_zero, List.getElem_cons_zero]
        exact ⟨hoff_ge, hoff_dvd, hsz_le, Nat.le_trans (Nat.le_max_right _ _) hal_le⟩
      | succ i' =>
        have hi' : i' < rest.length := by simp at hi; omega
        have hrec := hfield i' hi'
        simp only [List.getElem!_cons_succ, List.getElem_cons_succ]
        exact ⟨Nat.le_trans hcur_le_next hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          have hrec := hfield j' hj'
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.getElem_cons_zero]
          exact hrec.1
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < rest.length := by simp at hi; omega
          have hj' : j' < rest.length := by simp at hj; omega
          simp only [List.getElem!_cons_succ, List.getElem_cons_succ]
          exact hnonov i' j' hi' hj' (by omega)

theorem layoutFields_len (fields : List FieldSpec) (attrs : LayoutAttrs) :
    (layoutFields fields attrs).offsets.length = fields.length :=
  (layoutFieldsAux_props attrs fields 0 1 (Nat.le_refl 1)).1

theorem layoutFields_aligned (fields : List FieldSpec) (attrs : LayoutAttrs)
    (i : Nat) (hi : i < fields.length) :
    fieldEffAlign attrs fields[i] ∣ (layoutFields fields attrs).offsets[i]! := by
  exact ((layoutFieldsAux_props attrs fields 0 1 (Nat.le_refl 1)).2.2.2.1 i hi).2.1

theorem layoutFields_non_overlapping (fields : List FieldSpec) (attrs : LayoutAttrs)
    (i j : Nat) (hi : i < fields.length) (hj : j < fields.length) (hij : i < j) :
    (layoutFields fields attrs).offsets[i]! + fields[i].size ≤
      (layoutFields fields attrs).offsets[j]! :=
  (layoutFieldsAux_props attrs fields 0 1 (Nat.le_refl 1)).2.2.2.2 i j hi hj hij

theorem layoutFields_in_bounds (fields : List FieldSpec) (attrs : LayoutAttrs)
    (i : Nat) (hi : i < fields.length) :
    (layoutFields fields attrs).offsets[i]! + fields[i].size ≤
      (layoutFields fields attrs).totalSize := by
  have h1 := ((layoutFieldsAux_props attrs fields 0 1 (Nat.le_refl 1)).2.2.2.1 i hi).2.2.1
  unfold layoutFields applyLayoutAttrs
  dsimp only
  exact Nat.le_trans h1 (alignUp_ge _ _)

theorem layoutFields_totalSize_aligned (fields : List FieldSpec) (attrs : LayoutAttrs) :
    (layoutFields fields attrs).totalAlign ∣ (layoutFields fields attrs).totalSize := by
  unfold layoutFields applyLayoutAttrs
  dsimp only
  have hge1 : 1 ≤ computeFinalAlign (layoutFieldsAux attrs fields 0 1).2.2 attrs :=
    computeFinalAlign_ge_one _ _
  have heff : effAlign (computeFinalAlign (layoutFieldsAux attrs fields 0 1).2.2 attrs) =
      computeFinalAlign (layoutFieldsAux attrs fields 0 1).2.2 attrs := by
    unfold effAlign; omega
  have hdvd := alignUp_divisible (layoutFieldsAux attrs fields 0 1).2.1
    (computeFinalAlign (layoutFieldsAux attrs fields 0 1).2.2 attrs)
  rwa [heff] at hdvd

private theorem layoutFieldsAux_packed_le (fields : List FieldSpec) (s1 s2 a1 a2 : Nat)
    (hs : s1 ≤ s2) :
    (layoutFieldsAux { isPacked := true } fields s1 a1).2.1 ≤
      (layoutFieldsAux {} fields s2 a2).2.1 := by
  induction fields generalizing s1 s2 a1 a2 with
  | nil => exact hs
  | cons f rest ih =>
    simp only [layoutFieldsAux, fieldEffAlign, ↓reduceIte, Bool.false_eq_true]
    have h1 : alignUp s1 1 = s1 := by
      unfold alignUp effAlign; simp
    have h2 : s2 ≤ alignUp s2 (effAlign f.align) := alignUp_ge s2 (effAlign f.align)
    rw [h1]
    exact ih (s1 + f.size) (alignUp s2 (effAlign f.align) + f.size) _ _ (by omega)

theorem layoutFields_packed_le_natural (fields : List FieldSpec) :
    (layoutFields fields { isPacked := true }).totalSize ≤
      (layoutFields fields {}).totalSize := by
  unfold layoutFields applyLayoutAttrs computeFinalAlign
  simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : alignUp (layoutFieldsAux { isPacked := true } fields 0 1).2.1 1 =
      (layoutFieldsAux { isPacked := true } fields 0 1).2.1 := by
    unfold alignUp effAlign; simp
  rw [h1]
  have hraw := layoutFieldsAux_packed_le fields 0 0 1 1 (Nat.le_refl 0)
  exact Nat.le_trans hraw (alignUp_ge _ _)

private theorem layoutFieldsCheckedAux_sound_guarded (attrs : LayoutAttrs) (maxVal : Nat)
    (fields : List FieldSpec) (curSize curMax : Nat) (hcur : curSize ≤ maxVal)
    (offs : List Nat) (endSize endAlign : Nat)
    (h : layoutFieldsCheckedAux attrs maxVal fields curSize curMax = some (offs, endSize, endAlign)) :
    (offs, endSize, endAlign) = layoutFieldsAux attrs fields curSize curMax ∧
    endSize ≤ maxVal := by
  induction fields generalizing curSize curMax offs endSize endAlign with
  | nil =>
    cases h
    exact ⟨rfl, hcur⟩
  | cons f rest ih =>
    simp only [layoutFieldsCheckedAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨off, hoff, hrest⟩
    split at hrest
    · next hfit =>
      simp only [Option.bind_eq_some_iff] at hrest
      rcases hrest with ⟨⟨ro, rs, ra⟩, hrec, hpair⟩
      cases hpair
      have halign := (alignUpChecked_some_iff curSize (fieldEffAlign attrs f) maxVal off).mp hoff
      have hrec_sound := ih (off + f.size) (max curMax (fieldEffAlign attrs f)) hfit ro rs ra hrec
      have hrec_eq := hrec_sound.1
      rw [halign.2] at hrec_eq
      simp only [layoutFieldsAux, halign.2]
      rw [← hrec_eq]
      exact ⟨rfl, hrec_sound.2⟩
    · cases hrest

/-- Overflow-checked layout soundness (for 32-bit MCU `maxVal = 2^32 - 1` and 64-bit host
`maxVal = 2^64 - 1`): whenever `layoutFieldsChecked` succeeds, it agrees identically with
`layoutFields` and guarantees `totalSize ≤ maxVal` (zero address/size wraparound). -/
theorem layoutFieldsChecked_sound (fields : List FieldSpec) (attrs : LayoutAttrs)
    (maxVal : Nat) (L : StructLayout)
    (h : layoutFieldsChecked fields attrs maxVal = some L) :
    L = layoutFields fields attrs ∧ L.totalSize ≤ maxVal := by
  simp only [layoutFieldsChecked, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨offs, rawSize, rawAlign⟩, haux, htot⟩
  rcases htot with ⟨totalSize, hchk, hEq⟩
  cases hEq
  have haux_s := layoutFieldsCheckedAux_sound_guarded attrs maxVal fields 0 1 (Nat.zero_le _)
    offs rawSize rawAlign haux
  have hno := alignUpChecked_no_overflow rawSize _ maxVal totalSize hchk
  have hval := (alignUpChecked_some_iff rawSize _ maxVal totalSize).mp hchk
  refine ⟨?_, hno.1⟩
  unfold layoutFields applyLayoutAttrs computeFinalAlign
  rw [← haux_s.1]
  simp only [hval.2]

/-! ### 3. 32-bit & 64-bit Unsigned Freestanding Arithmetic & Fixed Array Stride -/

def wrapAdd (w a b : Nat) : Nat := (a + b) % 2 ^ w
def wrapSub (w a b : Nat) : Nat := (a + 2 ^ w - b % 2 ^ w) % 2 ^ w
def satAdd (w a b : Nat) : Nat := min (a + b) (2 ^ w - 1)
def satSub (a b : Nat) : Nat := a - b

def pageAlignUp (addr : Nat) : Nat := alignUp addr 4096
def pageAlignDown (addr : Nat) : Nat := (addr / 4096) * 4096

theorem wrapAdd_exact (w a b : Nat) (h : a + b < 2 ^ w) : wrapAdd w a b = a + b :=
  Nat.mod_eq_of_lt h

theorem wrapAdd_sub_cancel (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    wrapSub w (wrapAdd w a b) b = a := by
  unfold wrapSub wrapAdd
  rw [Nat.mod_eq_of_lt hb]
  by_cases hsum : a + b < 2 ^ w
  · rw [Nat.mod_eq_of_lt hsum]
    have hsub : a + b + 2 ^ w - b = a + 2 ^ w := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlt : a + b - 2 ^ w < 2 ^ w := by omega
    have hmod : (a + b) % 2 ^ w = a + b - 2 ^ w := by
      have : a + b = (a + b - 2 ^ w) + 2 ^ w := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hsub : a + b - 2 ^ w + 2 ^ w - b = a := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

theorem satAdd_le_max (w a b : Nat) : satAdd w a b ≤ 2 ^ w - 1 :=
  Nat.min_le_right _ _

theorem satAdd_exact (w a b : Nat) (h : a + b < 2 ^ w) : satAdd w a b = a + b := by
  unfold satAdd; omega

theorem pageAlign_bounds (addr : Nat) :
    pageAlignDown addr ≤ addr ∧
    addr ≤ pageAlignUp addr ∧
    4096 ∣ pageAlignDown addr ∧
    4096 ∣ pageAlignUp addr ∧
    pageAlignUp addr - pageAlignDown addr ≤ 4096 := by
  have hd_le : pageAlignDown addr ≤ addr := by
    unfold pageAlignDown
    have hdiv := Nat.div_add_mod addr 4096
    rw [Nat.mul_comm] at hdiv
    omega
  have hu_ge : addr ≤ pageAlignUp addr := alignUp_ge addr 4096
  have hd_dvd : 4096 ∣ pageAlignDown addr := Nat.dvd_mul_left 4096 (addr / 4096)
  have hu_dvd : 4096 ∣ pageAlignUp addr := alignUp_divisible addr 4096
  have hdiff : pageAlignUp addr - pageAlignDown addr ≤ 4096 := by
    unfold pageAlignUp pageAlignDown alignUp effAlign
    have hm : max 4096 1 = 4096 := by decide
    rw [hm]
    omega
  exact ⟨hd_le, hu_ge, hd_dvd, hu_dvd, hdiff⟩

/-- Fixed `[N]T` array layout (`crates/lang-ty/src/layout.rs:808-824`):
every element `i < count` occupies `[i * stride, i * stride + elemSize)` within `[0, total)`,
is `effAlign elemAlign`-aligned, and does not overlap element `i + 1`. -/
def fixedArrayStride (elemSize elemAlign : Nat) : Nat := alignUp elemSize elemAlign

theorem fixedArray_element_bounds (elemSize elemAlign count i : Nat) (hi : i < count) :
    let stride := fixedArrayStride elemSize elemAlign
    effAlign elemAlign ∣ (i * stride) ∧
    i * stride + elemSize ≤ (i + 1) * stride ∧
    i * stride + elemSize ≤ count * stride := by
  dsimp only
  have hge : elemSize ≤ fixedArrayStride elemSize elemAlign := alignUp_ge elemSize elemAlign
  have hdvd : effAlign elemAlign ∣ fixedArrayStride elemSize elemAlign :=
    alignUp_divisible elemSize elemAlign
  refine ⟨Nat.dvd_trans hdvd (Nat.dvd_mul_left _ i), ?_, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · have h1 : i + 1 ≤ count := by omega
    have h2 : (i + 1) * fixedArrayStride elemSize elemAlign ≤
        count * fixedArrayStride elemSize elemAlign := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

/-! ### 4. Mandatory Paired Red-Line Counterexamples -/

/-- Red-line counterexample 1: non-power-of-two alignment (`align = 3`) breaks the C11 arena
bitmask formula `(pos + (a - 1)) & ~(a - 1)` (witnessing why Ril `E0364` strictly rejects
non-power-of-two `align(N)`). -/
theorem redline_non_pow2_bitmask_mismatch :
    (bvAlignUpMask (4#32) (3#32)).toNat ≠ alignUp 4 3 := by
  decide

/-- Red-line counterexample 2: without the `cur->pos <= SIZE_MAX - mask` overflow guard in
`ril_rt_arena.h`, 32-bit bitmask alignment wraps around to `0 < pos`, whereas `alignUpChecked`
safely returns `none`. -/
theorem redline_unchecked_u32_alignUp_wraps :
    let pos : BitVec 32 := BitVec.ofNat 32 (2 ^ 32 - 3)
    (bvAlignUpMask pos (8#32)).toNat < pos.toNat ∧
    alignUpChecked (2 ^ 32 - 3) 8 (2 ^ 32 - 1) = none := by
  decide

/-- Red-line counterexample 3: omitting padding between a 1-byte `u8` and a 4-byte `u32`
places the `u32` at unaligned offset `1` (`¬ (4 ∣ 1)`), violating C11 struct alignment. -/
theorem redline_unaligned_field_breaks_alignment :
    let f0 : FieldSpec := { size := 1, align := 1 }
    let f1 : FieldSpec := { size := 4, align := 4 }
    let natural := layoutFields [f0, f1] {}
    let packed := layoutFields [f0, f1] { isPacked := true }
    natural.offsets = [0, 4] ∧ packed.offsets = [0, 1] ∧ ¬ (4 ∣ packed.offsets[1]!) := by
  decide

end AccessModel.Layout
