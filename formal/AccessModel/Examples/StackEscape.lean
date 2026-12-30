import AccessModel.StackEscape

namespace AccessModel.Examples.StackEscapeExamples

open AccessModel.StackEscape

def directStackCompositeFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack]
  blocks := [{ params := [], insts := [(0, .stackCompositeInit)], term := .ret 0 }]

def directStackArrayFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack]
  blocks := [{ params := [], insts := [(0, .stackArrayInit)], term := .ret 0 }]

def directStackSretBufFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack]
  blocks := [{ params := [], insts := [(0, .stackSretBuf)], term := .ret 0 }]

def slotIndirectEscapeFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack, .any, .any]
  blocks :=
    [ { params := [], insts := [(0, .stackCompositeInit), (1, .stackStore 0 0)], term := .jump 1 [] }
    , { params := [], insts := [(2, .stackLoad 0)], term := .ret 2 } ]

def deepReverseSlotChainFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack, .any, .any, .any, .any, .any]
  blocks :=
    [ { params := []
      , insts :=
          [ (5, .stackLoad 3)
          , (4, .stackStore 3 3)
          , (3, .stackLoad 2)
          , (4, .stackStore 2 2)
          , (2, .stackLoad 1)
          , (4, .stackStore 1 1)
          , (1, .stackLoad 0)
          , (0, .stackCompositeInit)
          , (4, .stackStore 0 0) ]
      , term := .ret 5 } ]

def sretInvokeProg : MirProg where
  calleeSretBytes := [0, 40, 0]

def sretInvokeEscapeFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack, .any]
  blocks :=
    [ { params := [], insts := [(0, .stackSretBuf)], term := .invoke (.fnCall 1) [0] 1 1 true }
    , { params := [1], insts := [], term := .ret 1 } ]

def strictBoxF64EscapeFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack]
  blocks := [{ params := [], insts := [(0, .boxF64)], term := .ret 0 }]

def runtimeSplitViewEscapeFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.any]
  blocks :=
    [ { params := [], insts := [], term := .invoke (.runtime .arraySplitView) [] 1 1 true }
    , { params := [0], insts := [], term := .ret 0 } ]

def managedMergedGcStoreFn : MirFn where
  policy := .managed
  sretBytes := 0
  regDomains := [.scalar, .any, .stack, .any, .gcHeap]
  blocks :=
    [ { params := [0, 1], insts := [], term := .branch 0 1 2 }
    , { params := [], insts := [(2, .stackCompositeInit)], term := .jump 3 [2] }
    , { params := [], insts := [], term := .jump 3 [1] }
    , { params := [3], insts := [(4, .gcStore 3)], term := .ret 4 } ]

def strictArenaBoxF64Fn : MirFn where
  policy := .strictArena
  sretBytes := 0
  regDomains := [.stack]
  blocks := [{ params := [], insts := [(0, .boxF64)], term := .ret 0 }]

def strictFlatSretAllowedFn : MirFn where
  policy := .strictFlat
  sretBytes := 40
  regDomains := [.stack]
  blocks := [{ params := [], insts := [(0, .stackCompositeInit)], term := .ret 0 }]

def localStackReturnScalarFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack, .scalar]
  blocks := [{ params := [], insts := [(0, .stackCompositeInit), (1, .other)], term := .ret 1 }]

def sretInvokeNonStackArgFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.any, .any]
  blocks :=
    [ { params := [0], insts := [], term := .invoke (.fnCall 1) [0] 1 1 true }
    , { params := [1], insts := [], term := .ret 1 } ]

def nonSretInvokeStackArgFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.stack, .any]
  blocks :=
    [ { params := [], insts := [(0, .stackSretBuf)], term := .invoke (.fnCall 2) [0] 1 1 true }
    , { params := [1], insts := [], term := .ret 1 } ]

def managedBoxF64OkFn : MirFn where
  policy := .managed
  sretBytes := 0
  regDomains := [.gcHeap]
  blocks := [{ params := [], insts := [(0, .boxF64)], term := .ret 0 }]

def deadBlockStackEscapeOkFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.scalar, .stack]
  blocks :=
    [ { params := [], insts := [(0, .other)], term := .ret 0 }
    , { params := [], insts := [(1, .stackCompositeInit)], term := .ret 1 } ]

def examples : List (String × Bool) :=
  [("stack-escape: MemDomain.join masks Stack with Any and GcHeap while preserving Scalar identity",
      decide (MemDomain.stack.join .any = .any) &&
      decide (MemDomain.stack.join .gcHeap = .any) &&
      decide (MemDomain.stack.join .scalar = .stack) &&
      MemDomain.stack.isDefinitelyNonGc &&
      !MemDomain.any.isDefinitelyNonGc),
   ("stack-escape: StrictFlat sret=0 rejects direct StackCompositeInit, StackArrayInit, and StackSretBuf returns",
      !verifyStackEscape {} directStackCompositeFn &&
      !verifyStackEscape {} directStackArrayFn &&
      !verifyStackEscape {} directStackSretBufFn),
   ("stack-escape: StrictFlat sret=0 rejects conditional Any+Stack merge despite naive domainOf == Any",
      decide (mergedStackFn.domainOf 3 = .any) &&
      !verifyStackEscape {} mergedStackFn),
   ("stack-escape: StrictFlat sret=0 rejects multi-block StackStore/StackLoad escape",
      !verifyStackEscape {} slotIndirectEscapeFn),
   ("stack-escape: StrictFlat sret=0 rejects single-block deep reverse-ordered slot chain",
      !verifyStackEscape {} deepReverseSlotChainFn),
   ("stack-escape: StrictFlat sret=0 rejects sret>0 callee Invoke returning StackSretBuf",
      !verifyStackEscape sretInvokeProg sretInvokeEscapeFn),
   ("stack-escape: StrictFlat sret=0 rejects BoxF64 and stack-view RuntimeOp returns",
      !verifyStackEscape {} strictBoxF64EscapeFn &&
      !verifyStackEscape {} runtimeSplitViewEscapeFn),
   ("stack-escape: Managed and InferredUnmanaged sret=0 reject storing conditional Any+Stack merged register into GC container",
      !verifyManagedGcStores {} managedMergedGcStoreFn &&
      !verifyManagedGcStores {} { managedMergedGcStoreFn with policy := .inferredUnmanaged }),
   ("stack-escape: StrictArena forbids BoxF64 and StackCompositeInit in live blocks",
      !verifyStrictArenaInsts strictArenaBoxF64Fn &&
      !verifyStrictArenaInsts { directStackCompositeFn with policy := .strictArena }),
   ("stack-escape: StrictFlat sret>0 permits returning StackCompositeInit via caller sret slot",
      verifyStackEscape {} strictFlatSretAllowedFn),
   ("stack-escape: StrictFlat sret=0 permits local StackCompositeInit when returning non-stack scalar",
      verifyStackEscape {} localStackReturnScalarFn),
   ("stack-escape: Invoke with non-stack last arg or sret=0 callee does not taint result",
      verifyStackEscape sretInvokeProg sretInvokeNonStackArgFn &&
      verifyStackEscape sretInvokeProg nonSretInvokeStackArgFn),
   ("stack-escape: Managed sret=0 permits returning GC-boxed BoxF64",
      verifyStackEscape {} managedBoxF64OkFn),
   ("stack-escape: unreachable dead block returning StackCompositeInit does not fail verification",
      verifyStackEscape {} deadBlockStackEscapeOkFn)]

theorem examples_all_pass : examples.all Prod.snd = true := by decide +kernel

end AccessModel.Examples.StackEscapeExamples
