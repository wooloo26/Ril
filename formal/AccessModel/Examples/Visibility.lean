import AccessModel.Visibility

namespace AccessModel.Examples.VisibilityExamples

open VisibilityModel

def pubSumColor : SumDef := ⟨.pubExport, .transparent, [0, 1]⟩
def subScopeSecret : SumDef := ⟨.pubExport, .subScope, [0, 1]⟩

def publicRoot : DeclarationVisibility := ⟨true, [], .pubExport⟩
def packageRoot : DeclarationVisibility := ⟨true, [], .pubPkg⟩
def underPackageSub : DeclarationVisibility := ⟨true, [.pubExport, .pubPkg], .pubExport⟩

def examples : List (String × Bool) :=
  [("visibility: pub(pkg) visible across defining package", visibleFrom .pubPkg .samePkg),
   ("visibility: pub(pkg) hidden from external packages", !visibleFrom .pubPkg .externalPkg),
   ("visibility: pub sub-sealed type visible across package and externally while representation stays file-scoped",
      visibleFrom .pubExport .samePkg &&
      visibleFrom .pubExport .externalPkg &&
      representationTransparent .pubExport .subScope .sameScope &&
      !representationTransparent .pubExport .subScope .samePkg &&
      !representationTransparent .pubExport .subScope .externalPkg &&
      representationTransparent .pubExport .pkgScope .samePkg &&
      !representationTransparent .pubExport .pkgScope .externalPkg),
   ("visibility: pub signature or use cleanup clause referencing pub(pkg) item rejected (E0910)",
      !signatureWellFormed publicRoot [publicRoot, packageRoot]),
   ("visibility: pub signature referencing pub item accepted",
      signatureWellFormed publicRoot [publicRoot]),
   ("visibility: pub(pkg) signature referencing pub(pkg) item accepted",
      signatureWellFormed packageRoot [packageRoot]),
   ("visibility: E0910 uses the effective sub path of the declaration and each reference",
      !signatureWellFormed publicRoot [underPackageSub] &&
      !signatureWellFormed publicRoot [⟨true, [.priv], .pubExport⟩] &&
      !signatureWellFormed publicRoot [⟨false, [], .pubExport⟩] &&
      signatureWellFormed underPackageSub [packageRoot] &&
      signatureWellFormed packageRoot [underPackageSub]),
   ("visibility: pub-less library file caps effective visibility at pub(pkg)",
      decide (effectiveVisibility false .pubExport = .pubPkg)),
   ("visibility: module top-level accepts pure/meta constants and rejects mutable or live state (E0906)",
      validTopLevelBinding .pureConst &&
      validTopLevelBinding .metaConst &&
      !validTopLevelBinding .mutableOrLiveState),
   ("sum: public closed sum is exhaustive without wildcard and rejects redundant wildcard (E0304)",
      exhaustiveMatch pubSumColor .samePkg [0, 1] false &&
      !exhaustiveMatch pubSumColor .samePkg [0, 1] true &&
      exhaustiveMatch pubSumColor .externalPkg [0, 1] false &&
      !exhaustiveMatch pubSumColor .externalPkg [0, 1] true &&
      exhaustiveMatch pubSumColor .externalPkg [0] true &&
      !exhaustiveMatch pubSumColor .externalPkg [0] false),
   ("sum: pub sub-sealed sum permits matching within its defining scope (E0308)",
      exhaustiveMatch subScopeSecret .sameScope [0, 1] false &&
      !exhaustiveMatch subScopeSecret .samePkg [0, 1] false &&
      !exhaustiveMatch subScopeSecret .externalPkg [0] true),
   ("anchor: pkg/... sees pub(pkg) while std/... and external deps do not",
      visibleFrom .pubPkg (importContext .pkg) &&
      !visibleFrom .pubPkg (importContext .std) &&
      !visibleFrom .pubPkg (importContext .externalDep)),
   ("anchor: dependency mount names pkg and std rejected",
      !validDependencyMountName "pkg" &&
      !validDependencyMountName "std" &&
      validDependencyMountName "crypto"),
   ("sub: enclosing private or pub(pkg) inline sub caps effective path visibility",
      decide (pathVisibility true [.pubExport] .pubExport = .pubExport) &&
      decide (pathVisibility true [.pubPkg] .pubExport = .pubPkg) &&
      decide (pathVisibility true [.priv] .pubExport = .priv))]

theorem examples_all_pass : examples.all Prod.snd = true := by decide +kernel

end AccessModel.Examples.VisibilityExamples
