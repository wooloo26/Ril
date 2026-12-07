import AccessModel.Model

/-! Package visibility lattice (`private` < `pkg` < `pub`), contextual package
import anchors (`pkg`, `std`, external dependencies), module representation opacity
(`transparent` vs `opaque`), top-level module purity (`E0906`), exported signature
leak detection (`E0910`), and closed sum exhaustiveness across package and `.rili`
boundaries (`E0303`, `E0304`, `E0308`). -/
namespace AccessModel.VisibilityModel

inductive Visibility where
  | priv
  | pubPkg
  | pubExport
  deriving Repr, DecidableEq

def Visibility.rank : Visibility → Nat
  | .priv => 0
  | .pubPkg => 1
  | .pubExport => 2

def Visibility.le (a b : Visibility) : Bool :=
  decide (a.rank ≤ b.rank)

inductive ObserverContext where
  | sameScope
  | samePkg
  | externalPkg
  deriving Repr, DecidableEq

inductive PackageAnchor where
  | pkg
  | std
  | externalDep
  deriving Repr, DecidableEq

def importContext : PackageAnchor → ObserverContext
  | .pkg => .samePkg
  | .std => .externalPkg
  | .externalDep => .externalPkg

def validDependencyMountName (name : String) : Bool :=
  name != "pkg" && name != "std"

def visibleFrom (vis : Visibility) (ctx : ObserverContext) : Bool :=
  match vis, ctx with
  | _, .sameScope => true
  | .priv, _ => false
  | .pubPkg, .samePkg => true
  | .pubPkg, .externalPkg => false
  | .pubExport, _ => true

inductive RepVisibility where
  | transparent
  | pkgScope
  | subScope
  deriving Repr, DecidableEq

def representationTransparent (vis : Visibility) (rep : RepVisibility) (ctx : ObserverContext) : Bool :=
  visibleFrom vis ctx &&
  match rep with
  | .transparent => true
  | .pkgScope => decide (ctx = .sameScope ∨ ctx = .samePkg)
  | .subScope => decide (ctx = .sameScope)

def fieldAccessible (vis : Visibility) (payloadRep fieldRep : RepVisibility) (ctx : ObserverContext) : Bool :=
  representationTransparent vis payloadRep ctx &&
  match fieldRep with
  | .transparent => true
  | .pkgScope => decide (ctx = .sameScope ∨ ctx = .samePkg)
  | .subScope => decide (ctx = .sameScope)

def fullyAccessible (vis : Visibility) (payloadRep : RepVisibility) (fields : List RepVisibility) (ctx : ObserverContext) : Bool :=
  representationTransparent vis payloadRep ctx &&
  fields.all (fun f => fieldAccessible vis payloadRep f ctx)

/-- A library file with no `pub` items is package-sealed (`pubExport` capped at `pubPkg`). -/
def effectiveVisibility (moduleHasPub : Bool) (declVis : Visibility) : Visibility :=
  match declVis with
  | .priv => .priv
  | .pubPkg => .pubPkg
  | .pubExport => if moduleHasPub then .pubExport else .pubPkg

def Visibility.min (a b : Visibility) : Visibility :=
  if Visibility.le a b then a else b

/-- Effective visibility along an enclosing inline `sub` path caps the declaration's reachability. -/
def pathVisibility (moduleHasPub : Bool) (enclosingSubs : List Visibility) (declVis : Visibility) : Visibility :=
  enclosingSubs.foldl Visibility.min (effectiveVisibility moduleHasPub declVis)

structure DeclarationVisibility where
  moduleHasPub : Bool
  enclosingSubs : List Visibility
  declared : Visibility
  deriving Repr, DecidableEq

def DeclarationVisibility.effective (decl : DeclarationVisibility) : Visibility :=
  pathVisibility decl.moduleHasPub decl.enclosingSubs decl.declared

/-- E0910: Every reference in a public interface must have effective visibility
at least as wide as the declaration. -/
def signatureWellFormed (decl : DeclarationVisibility) (references : List DeclarationVisibility) : Bool :=
  references.all fun item => Visibility.le decl.effective item.effective

inductive TopLevelBindingKind where
  | pureConst
  | metaConst
  | mutableOrLiveState
  deriving Repr, DecidableEq

/-- E0906: Module top-level permits only pure deeply immutable `let` and `meta let`
constants; `var`, `let mut`, `let ^mut`, `let ref`, and scoped `use` bindings are prohibited. -/
def validTopLevelBinding : TopLevelBindingKind → Bool
  | .pureConst | .metaConst => true
  | .mutableOrLiveState => false

structure SumDef where
  vis : Visibility
  rep : RepVisibility
  variants : List Nat
  deriving Repr, DecidableEq

def canMatchVariants (s : SumDef) (ctx : ObserverContext) : Bool :=
  representationTransparent s.vis s.rep ctx

/-- Exhaustiveness and non-redundancy check for closed sum pattern matching:
matching requires either every declared variant without a redundant wildcard,
or a proper subset with a wildcard arm. -/
def exhaustiveMatch (s : SumDef) (ctx : ObserverContext) (covered : List Nat) (hasWildcard : Bool) : Bool :=
  canMatchVariants s ctx &&
  let allDeclaredCovered := s.variants.all (fun v => decide (v ∈ covered))
  if hasWildcard then
    !allDeclaredCovered
  else
    allDeclaredCovered

theorem visibility_le_refl (v : Visibility) : Visibility.le v v = true := by
  cases v <;> decide

theorem visibility_le_trans {a b c : Visibility}
    (hab : Visibility.le a b = true) (hbc : Visibility.le b c = true) :
    Visibility.le a c = true := by
  simp only [Visibility.le, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem subScope_and_pkgScope_boundary :
    visibleFrom .pubExport .samePkg = true ∧
    visibleFrom .pubExport .externalPkg = true ∧
    representationTransparent .pubExport .subScope .sameScope = true ∧
    representationTransparent .pubExport .subScope .samePkg = false ∧
    representationTransparent .pubExport .subScope .externalPkg = false ∧
    representationTransparent .pubExport .pkgScope .sameScope = true ∧
    representationTransparent .pubExport .pkgScope .samePkg = true ∧
    representationTransparent .pubExport .pkgScope .externalPkg = false ∧
    fieldAccessible .pubExport .transparent .transparent .externalPkg = true ∧
    fieldAccessible .pubExport .transparent .subScope .externalPkg = false ∧
    fullyAccessible .pubExport .transparent [.transparent, .subScope] .externalPkg = false := by
  decide

theorem pubPkg_hidden_externally :
    visibleFrom .pubPkg .samePkg = true ∧
    visibleFrom .pubPkg .externalPkg = false := by
  decide

theorem signature_visibility_iff (decl : DeclarationVisibility) (refs : List DeclarationVisibility) :
    signatureWellFormed decl refs = true ↔
      ∀ ref ∈ refs, decl.effective.rank ≤ ref.effective.rank := by
  simp [signatureWellFormed, Visibility.le, List.all_eq_true]

theorem topLevel_rejects_mutable_and_live_state :
    validTopLevelBinding .pureConst = true ∧
    validTopLevelBinding .metaConst = true ∧
    validTopLevelBinding .mutableOrLiveState = false := by
  decide

theorem closed_sum_exhaustiveness {s : SumDef} {ctx : ObserverContext} {covered : List Nat}
    (hcan : canMatchVariants s ctx = true)
    (hall : ∀ v ∈ s.variants, v ∈ covered) :
    exhaustiveMatch s ctx covered false = true ∧
      exhaustiveMatch s ctx covered true = false := by
  have hallBool : (s.variants.all fun v => decide (v ∈ covered)) = true :=
    List.all_eq_true.mpr (fun v hv => decide_eq_true (hall v hv))
  simp [exhaustiveMatch, hcan, hallBool]

theorem subScope_sum_blocks_outside_scope_match {s : SumDef} {ctx : ObserverContext}
    {covered : List Nat} {hasWildcard : Bool}
    (hrep : s.rep = .subScope) (hout : ctx ≠ .sameScope) :
    exhaustiveMatch s ctx covered hasWildcard = false := by
  cases ctx <;> simp_all [exhaustiveMatch, canMatchVariants, representationTransparent]

theorem pkg_anchor_isolates_package_visibility :
    visibleFrom .pubPkg (importContext .pkg) = true ∧
    visibleFrom .pubPkg (importContext .std) = false ∧
    visibleFrom .pubPkg (importContext .externalDep) = false ∧
    validDependencyMountName "pkg" = false ∧
    validDependencyMountName "std" = false := by
  decide

theorem foldl_min_le_init (xs : List Visibility) (init : Visibility) :
    (xs.foldl Visibility.min init).rank ≤ init.rank := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    have hstep := ih (Visibility.min init hd)
    have hmin : (Visibility.min init hd).rank ≤ init.rank := by
      cases init <;> cases hd <;> decide
    exact Nat.le_trans hstep hmin

theorem foldl_min_le_mem {xs : List Visibility} {init v : Visibility} (hv : v ∈ xs) :
    (xs.foldl Visibility.min init).rank ≤ v.rank := by
  induction xs generalizing init with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · have hstep := foldl_min_le_init tl (Visibility.min init v)
      have hmin : (Visibility.min init v).rank ≤ v.rank := by
        cases init <;> cases v <;> decide
      exact Nat.le_trans hstep hmin
    · exact ih htl

theorem enclosing_sub_caps_pathVisibility {moduleHasPub : Bool}
    {enclosingSubs : List Visibility} {declVis subVis : Visibility}
    (hmem : subVis ∈ enclosingSubs) :
    Visibility.le (pathVisibility moduleHasPub enclosingSubs declVis) subVis = true := by
  unfold Visibility.le pathVisibility
  exact decide_eq_true (foldl_min_le_mem hmem)

end AccessModel.VisibilityModel
