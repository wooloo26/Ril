import AccessModel.PassSoundness

namespace AccessModel.Examples.PassSoundnessExamples

open AccessModel.PassSoundness

def examples : List (String × Bool) :=
  [("pass-soundness: SROA preserves accumulator and external state on fresh non-escaping aggregate",
      evalSroa (.fresh 10 20) 99 [.writeField false 5, .readField false, .readField true] ==
        evalHeap (.fresh 10 20) 99 [.writeField false 5, .readField false, .readField true]),
   ("pass-soundness: SROA red-line counterexample diverges when aggregate escapes via call",
      evalSroa (.fresh 10 0) 100 [.escapeCall 5, .readField false] !=
        evalHeap (.fresh 10 0) 100 [.escapeCall 5, .readField false]),
   ("pass-soundness: SROA red-line counterexample diverges on branch-merged external origin",
      evalSroa (.mergedWithExternal 10 0) 99 [.writeField false 7, .readField false] !=
        evalHeap (.mergedWithExternal 10 0) 99 [.writeField false 7, .readField false]),
   ("pass-soundness: specialize_ctl prunes unused stackful arm and demotes WithCtl -> WithCtlFast",
      let h : CtlHandler :=
        { tier := .stackful
        , arms :=
            [ { op := 0, isStackful := false, delta := 2, postAdd := 0 }
            , { op := 1, isStackful := true, delta := 10, postAdd := 100 } ] }
      let body : CtlBody := .perform 0 5 1
      let h' := pruneAndDemoteActive h (exposedBodyOps body)
      h'.tier == .fast && evalCtl [h'] body == evalCtl [h] body),
   ("pass-soundness: specialize_ctl elides completely unused stackful handler",
      let h : CtlHandler :=
        { tier := .stackful
        , arms := [{ op := 1, isStackful := true, delta := 10, postAdd := 100 }] }
      let body : CtlBody := .val 21
      let h' := pruneAndDemoteActive h (exposedBodyOps body)
      h'.tier == .elided && evalCtl [h'] body == evalCtl [h] body),
   ("pass-soundness: specialize_ctl red-line counterexamples catch pruned used arm, demoted stackful arm, and shadowed inner handler",
      let armFast : CtlArm := { op := 0, isStackful := false, delta := 10, postAdd := 0 }
      let armSlow : CtlArm := { op := 0, isStackful := true, delta := 10, postAdd := 100 }
      let armInner : CtlArm := { op := 0, isStackful := false, delta := 99, postAdd := 0 }
      let b : CtlBody := .perform 0 5 1
      evalCtl [pruneAndDemoteActive { tier := .stackful, arms := [armFast] } []] b !=
        evalCtl [{ tier := .stackful, arms := [armFast] }] b &&
      evalCtl [{ tier := .fast, arms := [armSlow] }] b !=
        evalCtl [{ tier := .stackful, arms := [armSlow] }] b &&
      evalCtl [{ tier := .fast, arms := [armFast] }] b !=
        evalCtl [{ tier := .fast, arms := [armInner] }, { tier := .fast, arms := [armFast] }] b),
   ("pass-soundness: derive Tier 1 in-place reuse and Tier 2 shallow copy match CoW when guards hold",
      let h : DeriveHeap := { rootVal := 42, childVal := 10 }
      let b : DeriveBody := { newRootVal := 52, mutatesChild := false, newChildVal := 10, panics := false }
      let obsDead : DeriveObserver := { observeBaseNormal := false, observeBaseUnwind := false, observeBaseChild := true }
      let obsLive : DeriveObserver := { observeBaseNormal := true, observeBaseUnwind := true, observeBaseChild := true }
      evalDeriveInPlace h b obsDead == evalDeriveCoW h b obsDead &&
      evalDeriveShallowCopy h b obsLive == evalDeriveCoW h b obsLive &&
      evalDeriveShallowCopy h { b with panics := true } obsLive == evalDeriveCoW h { b with panics := true } obsLive),
   ("pass-soundness: derive red-line counterexamples catch unwind-live base, shared-child mutation, and loop-outer reuse",
      let h : DeriveHeap := { rootVal := 42, childVal := 10 }
      let bPanic : DeriveBody := { newRootVal := 999, mutatesChild := false, newChildVal := 10, panics := true }
      let bChild : DeriveBody := { newRootVal := 42, mutatesChild := true, newChildVal := 99, panics := false }
      let obsUnw : DeriveObserver := { observeBaseNormal := false, observeBaseUnwind := true, observeBaseChild := false }
      let obsChild : DeriveObserver := { observeBaseNormal := false, observeBaseUnwind := false, observeBaseChild := true }
      evalDeriveInPlace h bPanic obsUnw != evalDeriveCoW h bPanic obsUnw &&
      evalDeriveInPlace h bChild obsChild != evalDeriveCoW h bChild obsChild &&
      evalDeriveShallowCopy h bChild obsChild != evalDeriveCoW h bChild obsChild &&
      loopOuterDeriveInPlace 3 != loopOuterDeriveCoW 3)]

theorem examples_all_pass : examples.all Prod.snd = true := by decide +kernel

end AccessModel.Examples.PassSoundnessExamples
