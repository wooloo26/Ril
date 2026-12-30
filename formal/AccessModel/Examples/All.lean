import AccessModel.Examples.Provenance
import AccessModel.Examples.Access
import AccessModel.Examples.Call
import AccessModel.Examples.Graph
import AccessModel.Examples.Boundary
import AccessModel.Examples.Summary
import AccessModel.Examples.Draft
import AccessModel.Examples.Scoped
import AccessModel.Examples.Visibility
import AccessModel.Examples.Ctl
import AccessModel.Examples.ResolvedProvenance
import AccessModel.Examples.RecursiveStorage
import AccessModel.Examples.Results
import AccessModel.Examples.Composition
import AccessModel.Examples.StackEscape
import AccessModel.Examples.PassSoundness
import AccessModel.Examples.Layout

namespace AccessModel.Examples

def allExamples : List (String × Bool) :=
  examples ++ Integrated.Examples.examples ++ Calls.Examples.examples ++
    GraphAuthority.Examples.examples ++ CoreBoundary.Examples.examples ++
    CoreSummary.Examples.examples ++ RecursiveStorage.Examples.examples ++ Draft.Examples.examples ++
    Draft.Examples.loweringExamples ++
    ScopedExamples.examples ++ VisibilityExamples.examples ++
    CoreCtl.Examples.examples ++ ResultInspection.Examples.examples ++
    Provenance.Examples.examples ++ Provenance.Examples.compositionExamples ++
    StackEscapeExamples.examples ++ PassSoundnessExamples.examples ++ LayoutExamples.examples

end AccessModel.Examples
