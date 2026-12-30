import AccessModel.Solver

/-! Formal model of `@no(gc)` / MIR stack-escape contracts (`crates/lang-mir/src/verify.rs`):
- `MemDomain` flat lattice and `Stack.join Any = Any` masking witness;
- Exact CFG reachability (`liveBlocks`) and forward OR-fixpoint (`mayBeStackFacts`)
  built on the verified finite Horn solver (`AccessModel.solve`);
- Dynamic operational semantics (`execInsts`, `BlockStep`, `Returns`) proving that
  when `sretBytes = 0` and `verifyStackEscape` accepts, no reachable execution can
  return a `.stackFrame` pointer, and when `verifyManagedGcStores` accepts, no
  reachable execution can store a `.stackFrame` pointer into a GC container. -/
namespace AccessModel.StackEscape

inductive MemPolicy where
  | strictFlat
  | strictArena
  | inferredUnmanaged
  | managed
  deriving Repr, DecidableEq

def MemPolicy.isStrict : MemPolicy → Bool
  | .strictFlat | .strictArena => true
  | .inferredUnmanaged | .managed => false

inductive MemDomain where
  | scalar
  | stack
  | arena
  | manualBuf
  | staticData
  | gcHeap
  | any
  deriving Repr, DecidableEq

def MemDomain.isDefinitelyNonGc : MemDomain → Bool
  | .scalar | .stack | .arena | .manualBuf => true
  | .staticData | .gcHeap | .any => false

def MemDomain.join (a b : MemDomain) : MemDomain :=
  if a = b then a
  else match a, b with
  | .scalar, other | other, .scalar => other
  | _, _ => .any

theorem memDomain_join_comm (a b : MemDomain) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem memDomain_join_assoc (a b c : MemDomain) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem memDomain_join_idem (a : MemDomain) : a.join a = a := by
  cases a <;> rfl

theorem memDomain_join_scalar_left (a : MemDomain) : MemDomain.scalar.join a = a := by
  cases a <;> rfl

theorem memDomain_join_scalar_right (a : MemDomain) : a.join MemDomain.scalar = a := by
  cases a <;> rfl

theorem memDomain_stack_join_any_masks :
    MemDomain.stack.join .any = .any ∧ MemDomain.any.join .stack = .any :=
  ⟨rfl, rfl⟩

theorem memDomain_stack_join_non_scalar_masks (d : MemDomain)
    (h1 : d ≠ .stack) (h2 : d ≠ .scalar) : MemDomain.stack.join d = .any := by
  cases d <;> simp_all [MemDomain.join]

inductive StackRuntimeOp where
  | sretCopy
  | arraySplitView
  | sliceViewFromBytes
  | sliceViewFromSysBuf
  | other
  deriving Repr, DecidableEq

def StackRuntimeOp.isStack : StackRuntimeOp → Bool
  | .other => false
  | _ => true

inductive Inst where
  | stackCompositeInit
  | stackArrayInit
  | stackSretBuf
  | boxF64
  | runtimeCall (op : StackRuntimeOp)
  | stackLoad (slot : Nat)
  | stackStore (slot : Nat) (value : Nat)
  | gcStore (value : Nat)
  | other
  deriving Repr, DecidableEq

inductive CallTarget where
  | runtime (op : StackRuntimeOp)
  | fnCall (callee : Nat)
  | other
  deriving Repr, DecidableEq

inductive Terminator where
  | jump (target : Nat) (args : List Nat)
  | branch (cond : Nat) (yes : Nat) (no : Nat)
  | invoke (target : CallTarget) (args : List Nat) (normal : Nat) (unwind : Nat) (keepResult : Bool)
  | ret (reg : Nat)
  | unreachable
  deriving Repr, DecidableEq

def Terminator.successors : Terminator → List Nat
  | .jump target _ => [target]
  | .branch _ yes no => [yes, no]
  | .invoke _ _ normal unwind _ => [normal, unwind]
  | .ret _ | .unreachable => []

structure Block where
  params : List Nat := []
  insts : List (Nat × Inst) := []
  term : Terminator := .unreachable
  deriving Repr, DecidableEq, Inhabited

structure MirFn where
  policy : MemPolicy
  sretBytes : Nat := 0
  regDomains : List MemDomain := []
  blocks : List Block := []
  deriving Repr, DecidableEq

def MirFn.domainOf (fn : MirFn) (r : Nat) : MemDomain :=
  fn.regDomains[r]?.getD .any

structure MirProg where
  calleeSretBytes : List Nat := []
  deriving Repr, DecidableEq

def MirProg.calleeHasSret (prog : MirProg) (fid : Nat) : Bool :=
  (prog.calleeSretBytes[fid]?.getD 0) > 0

/-! ### CFG Reachability via `AccessModel.solve` -/

def cfgRules (fn : MirFn) : List (Rule Nat) :=
  let entry : List (Rule Nat) := if fn.blocks[0]?.isSome then [⟨[], 0⟩] else []
  let edges : List (Rule Nat) := (List.range fn.blocks.length).flatMap fun bid =>
    match fn.blocks[bid]? with
    | none => []
    | some blk =>
      blk.term.successors.filterMap fun succ =>
        if fn.blocks[succ]?.isSome then some ⟨[bid], succ⟩ else none
  entry ++ edges

def liveBlocks (fn : MirFn) : List Nat :=
  solve (cfgRules fn)

inductive CfgReach (fn : MirFn) : Nat → Prop where
  | entry : fn.blocks[0]?.isSome = true → CfgReach fn 0
  | step {b succ : Nat} {blk : Block} :
      CfgReach fn b →
      fn.blocks[b]? = some blk →
      succ ∈ blk.term.successors →
      fn.blocks[succ]?.isSome = true →
      CfgReach fn succ

theorem cfgReach_valid_block {fn : MirFn} {b : Nat} (h : CfgReach fn b) :
    fn.blocks[b]?.isSome = true := by
  cases h with
  | entry h0 => exact h0
  | step _ _ _ hs => exact hs

theorem mem_cfgRules_entry {fn : MirFn} (h0 : fn.blocks[0]?.isSome = true) :
    (⟨[], 0⟩ : Rule Nat) ∈ cfgRules fn := by
  simp [cfgRules, h0]

theorem mem_cfgRules_edge {fn : MirFn} {b succ : Nat} {blk : Block}
    (hb : fn.blocks[b]? = some blk)
    (hs : succ ∈ blk.term.successors)
    (hvalid : fn.blocks[succ]?.isSome = true) :
    (⟨[b], succ⟩ : Rule Nat) ∈ cfgRules fn := by
  have hlt : b < fn.blocks.length := (List.getElem?_eq_some_iff.mp hb).1
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hlt, ?_⟩
  rw [hb]
  exact List.mem_filterMap.mpr ⟨succ, hs, by simp [hvalid]⟩

theorem liveBlocks_iff_cfgReach (fn : MirFn) (b : Nat) :
    b ∈ liveBlocks fn ↔ CfgReach fn b := by
  constructor
  · intro hm
    have hd : Derives (cfgRules fn) b := solve_grounded b hm
    clear hm
    induction hd with
    | rule r hr _ ih =>
      unfold cfgRules at hr
      rcases List.mem_append.mp hr with he | hed
      · split at he
        · next h0 =>
          simp only [List.mem_singleton] at he
          subst he
          exact CfgReach.entry h0
        · simp at he
      · obtain ⟨bid, _, hbid⟩ := List.mem_flatMap.mp hed
        cases hblk : fn.blocks[bid]? with
        | none => rw [hblk] at hbid; simp at hbid
        | some blk =>
          rw [hblk] at hbid
          obtain ⟨succ, hsucc, hfilt⟩ := List.mem_filterMap.mp hbid
          split at hfilt
          · next hvalid =>
            simp only [Option.some.injEq] at hfilt
            subst hfilt
            have hreach : CfgReach fn bid := ih bid (by simp)
            exact CfgReach.step hreach hblk hsucc hvalid
          · simp at hfilt
  · intro hreach
    unfold liveBlocks
    induction hreach with
    | entry h0 =>
      exact solve_closed ⟨[], 0⟩ (mem_cfgRules_entry h0) (by simp)
    | step _ hb hs hvalid ih =>
      exact solve_closed ⟨[_], _⟩ (mem_cfgRules_edge hb hs hvalid) (by simpa using ih)

/-! ### Stack-Taint Forward OR-Fixpoint via `AccessModel.solve` -/

inductive StackFact where
  | reg (r : Nat)
  | slot (s : Nat)
  deriving Repr, DecidableEq

def instRules (policy : MemPolicy) (dst : Nat) : Inst → List (Rule StackFact)
  | .stackCompositeInit | .stackArrayInit | .stackSretBuf => [⟨[], .reg dst⟩]
  | .boxF64 => if policy.isStrict then [⟨[], .reg dst⟩] else []
  | .runtimeCall op => if op.isStack then [⟨[], .reg dst⟩] else []
  | .stackLoad s => [⟨[.slot s], .reg dst⟩]
  | .stackStore s v => [⟨[.reg v], .slot s⟩]
  | .gcStore _ | .other => []

def termRules (prog : MirProg) (fn : MirFn) : Terminator → List (Rule StackFact)
  | .jump target args =>
    match fn.blocks[target]? with
    | some tblk => (args.zip tblk.params).map fun (a, p) => ⟨[.reg a], .reg p⟩
    | none => []
  | .invoke target args normal _ true =>
    match fn.blocks[normal]? with
    | some nblk =>
      match nblk.params.head? with
      | some res =>
        match target with
        | .runtime op => if op.isStack then [⟨[], .reg res⟩] else []
        | .fnCall cid =>
          if prog.calleeHasSret cid then
            match args.getLast? with
            | some buf => [⟨[.reg buf], .reg res⟩]
            | none => []
          else []
        | .other => []
      | none => []
    | none => []
  | _ => []

def stackRules (prog : MirProg) (fn : MirFn) : List (Rule StackFact) :=
  let domSeeds : List (Rule StackFact) :=
    (List.range fn.regDomains.length).filterMap fun r =>
      match fn.regDomains[r]? with
      | some MemDomain.stack => some ⟨[], .reg r⟩
      | _ => none
  let blockRules : List (Rule StackFact) :=
    (liveBlocks fn).flatMap fun bid =>
      match fn.blocks[bid]? with
      | none => []
      | some blk =>
        (blk.insts.flatMap fun (dst, inst) => instRules fn.policy dst inst) ++
        termRules prog fn blk.term
  domSeeds ++ blockRules

def mayBeStackFacts (prog : MirProg) (fn : MirFn) : List StackFact :=
  solve (stackRules prog fn)

theorem mayBeStack_closed {prog : MirProg} {fn : MirFn}
    (r : Rule StackFact) (hr : r ∈ stackRules prog fn)
    (hp : ∀ x ∈ r.premises, x ∈ mayBeStackFacts prog fn) :
    r.conclusion ∈ mayBeStackFacts prog fn :=
  solve_closed r hr hp

theorem mayBeStack_sound_and_complete (prog : MirProg) (fn : MirFn) (f : StackFact) :
    f ∈ mayBeStackFacts prog fn ↔ Derives (stackRules prog fn) f :=
  solve_exact

theorem mayBeStack_least (prog : MirProg) (fn : MirFn) (facts : List StackFact)
    (hc : Closed (stackRules prog fn) facts) :
    ∀ f ∈ mayBeStackFacts prog fn, f ∈ facts :=
  solve_least hc

def verifyStackEscape (prog : MirProg) (fn : MirFn) : Bool :=
  if fn.sretBytes > 0 then true
  else
    let facts := mayBeStackFacts prog fn
    (liveBlocks fn).all fun bid =>
      match fn.blocks[bid]? with
      | some blk =>
        match blk.term with
        | .ret r => !(facts.contains (.reg r))
        | _ => true
      | none => true

def verifyManagedGcStores (prog : MirProg) (fn : MirFn) : Bool :=
  if fn.policy.isStrict || fn.sretBytes > 0 then true
  else
    let facts := mayBeStackFacts prog fn
    (liveBlocks fn).all fun bid =>
      match fn.blocks[bid]? with
      | some blk =>
        blk.insts.all fun (_, inst) =>
          match inst with
          | .gcStore val => !(facts.contains (.reg val)) && fn.domainOf val != .stack
          | _ => true
      | none => true

def verifyStrictArenaInsts (fn : MirFn) : Bool :=
  if fn.policy != .strictArena then true
  else
    (liveBlocks fn).all fun bid =>
      match fn.blocks[bid]? with
      | some blk =>
        blk.insts.all fun (_, inst) =>
          match inst with
          | .boxF64 | .stackCompositeInit => false
          | _ => true
      | none => true

/-! ### Rule-membership helpers -/

theorem mem_stackRules_dom {prog : MirProg} {fn : MirFn} {r : Nat}
    (hd : fn.domainOf r = .stack) :
    (⟨[], .reg r⟩ : Rule StackFact) ∈ stackRules prog fn := by
  unfold MirFn.domainOf at hd
  cases hget : fn.regDomains[r]? with
  | none => rw [hget] at hd; simp at hd
  | some dom =>
    rw [hget] at hd
    simp only [Option.getD_some] at hd
    subst hd
    have hlt : r < fn.regDomains.length := (List.getElem?_eq_some_iff.mp hget).1
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨r, List.mem_range.mpr hlt, by simp [hget]⟩

theorem mem_stackRules_inst {prog : MirProg} {fn : MirFn} {bid : Nat} {blk : Block}
    {dst : Nat} {inst : Inst} {rule : Rule StackFact}
    (hreach : CfgReach fn bid)
    (hblk : fn.blocks[bid]? = some blk)
    (hinst : (dst, inst) ∈ blk.insts)
    (hr : rule ∈ instRules fn.policy dst inst) :
    rule ∈ stackRules prog fn := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bid, (liveBlocks_iff_cfgReach fn bid).mpr hreach, ?_⟩
  rw [hblk]
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨(dst, inst), hinst, hr⟩

theorem mem_stackRules_term {prog : MirProg} {fn : MirFn} {bid : Nat} {blk : Block}
    {rule : Rule StackFact}
    (hreach : CfgReach fn bid)
    (hblk : fn.blocks[bid]? = some blk)
    (hr : rule ∈ termRules prog fn blk.term) :
    rule ∈ stackRules prog fn := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bid, (liveBlocks_iff_cfgReach fn bid).mpr hreach, ?_⟩
  rw [hblk]
  exact List.mem_append_right _ hr

/-! ### Structural propagation theorems -/

theorem sret_nonzero_permits_stack_return (prog : MirProg) (fn : MirFn)
    (h : fn.sretBytes > 0) : verifyStackEscape prog fn = true := by
  simp [verifyStackEscape, h]

theorem strict_boxF64_taints_reg {prog : MirProg} {fn : MirFn} {bid dst : Nat} {blk : Block}
    (hstrict : fn.policy.isStrict = true)
    (hreach : CfgReach fn bid)
    (hblk : fn.blocks[bid]? = some blk)
    (hinst : (dst, .boxF64) ∈ blk.insts) :
    .reg dst ∈ mayBeStackFacts prog fn := by
  have hr : (⟨[], .reg dst⟩ : Rule StackFact) ∈ instRules fn.policy dst .boxF64 := by
    simp [instRules, hstrict]
  exact mayBeStack_closed ⟨[], .reg dst⟩ (mem_stackRules_inst hreach hblk hinst hr) (by simp)

theorem stack_slot_store_load_propagates_stack {prog : MirProg} {fn : MirFn}
    {bStore bLoad s v dst dStore : Nat} {blkStore blkLoad : Block}
    (hreachS : CfgReach fn bStore)
    (hblkS : fn.blocks[bStore]? = some blkStore)
    (hstore : (dStore, .stackStore s v) ∈ blkStore.insts)
    (hreachL : CfgReach fn bLoad)
    (hblkL : fn.blocks[bLoad]? = some blkLoad)
    (hload : (dst, .stackLoad s) ∈ blkLoad.insts)
    (hv : .reg v ∈ mayBeStackFacts prog fn) :
    .slot s ∈ mayBeStackFacts prog fn ∧ .reg dst ∈ mayBeStackFacts prog fn := by
  have hslot : .slot s ∈ mayBeStackFacts prog fn := by
    have hr : (⟨[.reg v], .slot s⟩ : Rule StackFact) ∈ instRules fn.policy dStore (.stackStore s v) := by
      simp [instRules]
    exact mayBeStack_closed ⟨[.reg v], .slot s⟩ (mem_stackRules_inst hreachS hblkS hstore hr) (by simpa using hv)
  have hreg : .reg dst ∈ mayBeStackFacts prog fn := by
    have hr : (⟨[.slot s], .reg dst⟩ : Rule StackFact) ∈ instRules fn.policy dst (.stackLoad s) := by
      simp [instRules]
    exact mayBeStack_closed ⟨[.slot s], .reg dst⟩ (mem_stackRules_inst hreachL hblkL hload hr) (by simpa using hslot)
  exact ⟨hslot, hreg⟩

theorem branch_merge_propagates_stack {prog : MirProg} {fn : MirFn}
    {bFrom bMerge rStack pMerge : Nat} {blkFrom blkMerge : Block} {args : List Nat}
    (hreach : CfgReach fn bFrom)
    (hblkFrom : fn.blocks[bFrom]? = some blkFrom)
    (hterm : blkFrom.term = .jump bMerge args)
    (hblkMerge : fn.blocks[bMerge]? = some blkMerge)
    (hpair : (rStack, pMerge) ∈ args.zip blkMerge.params)
    (hstack : .reg rStack ∈ mayBeStackFacts prog fn) :
    .reg pMerge ∈ mayBeStackFacts prog fn := by
  have hr : (⟨[.reg rStack], .reg pMerge⟩ : Rule StackFact) ∈ termRules prog fn blkFrom.term := by
    rw [hterm]
    simp only [termRules, hblkMerge]
    exact List.mem_map.mpr ⟨(rStack, pMerge), hpair, rfl⟩
  exact mayBeStack_closed ⟨[.reg rStack], .reg pMerge⟩ (mem_stackRules_term hreach hblkFrom hr)
    (by simpa using hstack)

theorem sret_invoke_propagates_stack {prog : MirProg} {fn : MirFn}
    {bCall cid normal unwind bufReg resReg : Nat} {blkCall blkNormal : Block} {args : List Nat}
    (hreach : CfgReach fn bCall)
    (hblkCall : fn.blocks[bCall]? = some blkCall)
    (hterm : blkCall.term = .invoke (.fnCall cid) args normal unwind true)
    (hsret : prog.calleeHasSret cid = true)
    (hlast : args.getLast? = some bufReg)
    (hblkNormal : fn.blocks[normal]? = some blkNormal)
    (hhead : blkNormal.params.head? = some resReg)
    (hbuf : .reg bufReg ∈ mayBeStackFacts prog fn) :
    .reg resReg ∈ mayBeStackFacts prog fn := by
  have hr : (⟨[.reg bufReg], .reg resReg⟩ : Rule StackFact) ∈ termRules prog fn blkCall.term := by
    rw [hterm]
    simp [termRules, hblkNormal, hhead, hsret, hlast]
  exact mayBeStack_closed ⟨[.reg bufReg], .reg resReg⟩ (mem_stackRules_term hreach hblkCall hr)
    (by simpa using hbuf)

theorem strictArena_forbids_stack_insts {fn : MirFn} {bid dst : Nat} {blk : Block} {inst : Inst}
    (hver : verifyStrictArenaInsts fn = true)
    (hpol : fn.policy = .strictArena)
    (hreach : CfgReach fn bid)
    (hblk : fn.blocks[bid]? = some blk)
    (hinst : (dst, inst) ∈ blk.insts) :
    inst ≠ .boxF64 ∧ inst ≠ .stackCompositeInit := by
  unfold verifyStrictArenaInsts at hver
  simp only [hpol, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hver
  have hlive : bid ∈ liveBlocks fn := (liveBlocks_iff_cfgReach fn bid).mpr hreach
  have h1 := hver bid hlive
  rw [hblk] at h1
  have h2 := List.all_eq_true.mp h1 (dst, inst) hinst
  cases inst <;> simp at h2 ⊢

/-! ### Dynamic Operational Semantics & Trace Soundness -/

inductive ValOrigin where
  | nonStack
  | stackFrame
  deriving Repr, DecidableEq

structure MachineState where
  pc : Nat
  regs : Nat → ValOrigin
  slots : Nat → ValOrigin

def update (f : Nat → ValOrigin) (k : Nat) (v : ValOrigin) : Nat → ValOrigin :=
  fun x => if x = k then v else f x

def bindParams (params args : List Nat) (origRegs curRegs : Nat → ValOrigin) : Nat → ValOrigin :=
  match params, args with
  | p :: ps, a :: as => bindParams ps as origRegs (update curRegs p (origRegs a))
  | _, _ => curRegs

def execInst (policy : MemPolicy) (dst : Nat) (inst : Inst)
    (regs slots : Nat → ValOrigin) : (Nat → ValOrigin) × (Nat → ValOrigin) :=
  match inst with
  | .stackCompositeInit | .stackArrayInit | .stackSretBuf =>
    (update regs dst .stackFrame, slots)
  | .boxF64 =>
    (update regs dst (if policy.isStrict then .stackFrame else .nonStack), slots)
  | .runtimeCall op =>
    (update regs dst (if op.isStack then .stackFrame else .nonStack), slots)
  | .stackLoad s =>
    (update regs dst (slots s), slots)
  | .stackStore s v =>
    (regs, update slots s (regs v))
  | .gcStore _ | .other =>
    (update regs dst .nonStack, slots)

def execInsts (policy : MemPolicy) :
    List (Nat × Inst) → (Nat → ValOrigin) → (Nat → ValOrigin) →
    (Nat → ValOrigin) × (Nat → ValOrigin)
  | [], regs, slots => (regs, slots)
  | (dst, inst) :: rest, regs, slots =>
    let (regs', slots') := execInst policy dst inst regs slots
    execInsts policy rest regs' slots'

def invokeResultOrigin (prog : MirProg) (target : CallTarget) (args : List Nat)
    (regs : Nat → ValOrigin) : ValOrigin :=
  match target with
  | .runtime op => if op.isStack then .stackFrame else .nonStack
  | .fnCall cid =>
    if prog.calleeHasSret cid then
      match args.getLast? with
      | some buf => regs buf
      | none => .nonStack
    else .nonStack
  | .other => .nonStack

inductive BlockStep (prog : MirProg) (fn : MirFn) : MachineState → MachineState → Prop where
  | jump {st blk tblk target args} :
      fn.blocks[st.pc]? = some blk →
      blk.term = .jump target args →
      fn.blocks[target]? = some tblk →
      BlockStep prog fn st
        ⟨target,
         bindParams tblk.params args
           (execInsts fn.policy blk.insts st.regs st.slots).1
           (execInsts fn.policy blk.insts st.regs st.slots).1,
         (execInsts fn.policy blk.insts st.regs st.slots).2⟩
  | branchYes {st blk cond yes no} :
      fn.blocks[st.pc]? = some blk →
      blk.term = .branch cond yes no →
      fn.blocks[yes]?.isSome = true →
      BlockStep prog fn st
        ⟨yes,
         (execInsts fn.policy blk.insts st.regs st.slots).1,
         (execInsts fn.policy blk.insts st.regs st.slots).2⟩
  | branchNo {st blk cond yes no} :
      fn.blocks[st.pc]? = some blk →
      blk.term = .branch cond yes no →
      fn.blocks[no]?.isSome = true →
      BlockStep prog fn st
        ⟨no,
         (execInsts fn.policy blk.insts st.regs st.slots).1,
         (execInsts fn.policy blk.insts st.regs st.slots).2⟩
  | invokeNormal {st blk nblk target args normal unwind keepResult} :
      fn.blocks[st.pc]? = some blk →
      blk.term = .invoke target args normal unwind keepResult →
      fn.blocks[normal]? = some nblk →
      BlockStep prog fn st
        ⟨normal,
         if keepResult then
           match nblk.params.head? with
           | some res =>
             update (execInsts fn.policy blk.insts st.regs st.slots).1 res
               (invokeResultOrigin prog target args (execInsts fn.policy blk.insts st.regs st.slots).1)
           | none => (execInsts fn.policy blk.insts st.regs st.slots).1
         else (execInsts fn.policy blk.insts st.regs st.slots).1,
         (execInsts fn.policy blk.insts st.regs st.slots).2⟩
  | invokeUnwind {st blk target args normal unwind keepResult} :
      fn.blocks[st.pc]? = some blk →
      blk.term = .invoke target args normal unwind keepResult →
      fn.blocks[unwind]?.isSome = true →
      BlockStep prog fn st
        ⟨unwind,
         (execInsts fn.policy blk.insts st.regs st.slots).1,
         (execInsts fn.policy blk.insts st.regs st.slots).2⟩

inductive ReachState (prog : MirProg) (fn : MirFn) : MachineState → MachineState → Prop where
  | refl (st) : ReachState prog fn st st
  | step {s1 s2 s3} : BlockStep prog fn s1 s2 → ReachState prog fn s2 s3 → ReachState prog fn s1 s3

inductive Returns (prog : MirProg) (fn : MirFn) : MachineState → ValOrigin → Prop where
  | ret {st blk r} :
      fn.blocks[st.pc]? = some blk →
      blk.term = .ret r →
      Returns prog fn st ((execInsts fn.policy blk.insts st.regs st.slots).1 r)
  | step {s1 s2 v} :
      BlockStep prog fn s1 s2 →
      Returns prog fn s2 v →
      Returns prog fn s1 v

def ValidEntryState (fn : MirFn) (st : MachineState) : Prop :=
  st.pc = 0 ∧
  fn.blocks[0]?.isSome = true ∧
  (∀ r, st.regs r = .stackFrame → fn.domainOf r = .stack) ∧
  (∀ s, st.slots s = .nonStack)

def EnvSafe (prog : MirProg) (fn : MirFn) (regs slots : Nat → ValOrigin) : Prop :=
  (∀ r, regs r = .stackFrame → .reg r ∈ mayBeStackFacts prog fn) ∧
  (∀ s, slots s = .stackFrame → .slot s ∈ mayBeStackFacts prog fn)

def StateSafe (prog : MirProg) (fn : MirFn) (st : MachineState) : Prop :=
  CfgReach fn st.pc ∧ EnvSafe prog fn st.regs st.slots

theorem validEntry_safe {prog : MirProg} {fn : MirFn} {st : MachineState}
    (he : ValidEntryState fn st) : StateSafe prog fn st := by
  rcases he with ⟨hpc, h0, hregs, hslots⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hpc]; exact CfgReach.entry h0
  · intro r hr
    exact mayBeStack_closed ⟨[], StackFact.reg r⟩ (mem_stackRules_dom (hregs r hr)) (by simp)
  · intro s hs
    rw [hslots s] at hs
    cases hs

theorem execInst_preserves {prog : MirProg} {fn : MirFn} {bid dst : Nat} {blk : Block} {inst : Inst}
    {regs slots : Nat → ValOrigin}
    (hreach : CfgReach fn bid)
    (hblk : fn.blocks[bid]? = some blk)
    (hinst : (dst, inst) ∈ blk.insts)
    (hsafe : EnvSafe prog fn regs slots) :
    let (regs', slots') := execInst fn.policy dst inst regs slots
    EnvSafe prog fn regs' slots' := by
  rcases hsafe with ⟨hregs, hslots⟩
  cases inst with
  | stackCompositeInit =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq
      exact solve_closed ⟨[], .reg r⟩ (mem_stackRules_inst hreach hblk hinst (by simp [instRules])) (by simp)
    · simp only [heq, ↓reduceIte] at hr
      exact hregs r hr
  | stackArrayInit =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq
      exact solve_closed ⟨[], .reg r⟩ (mem_stackRules_inst hreach hblk hinst (by simp [instRules])) (by simp)
    · simp only [heq, ↓reduceIte] at hr
      exact hregs r hr
  | stackSretBuf =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq
      exact solve_closed ⟨[], .reg r⟩ (mem_stackRules_inst hreach hblk hinst (by simp [instRules])) (by simp)
    · simp only [heq, ↓reduceIte] at hr
      exact hregs r hr
  | boxF64 =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq
      simp only [↓reduceIte] at hr
      cases hp : fn.policy.isStrict
      · rw [hp] at hr; simp at hr
      · exact strict_boxF64_taints_reg hp hreach hblk hinst
    · simp only [heq, ↓reduceIte] at hr
      exact hregs r hr
  | runtimeCall op =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq
      simp only [↓reduceIte] at hr
      cases hop : op.isStack
      · rw [hop] at hr; simp at hr
      · have hrule : (⟨[], .reg r⟩ : Rule StackFact) ∈ instRules fn.policy r (.runtimeCall op) := by
          simp [instRules, hop]
        exact solve_closed ⟨[], .reg r⟩ (mem_stackRules_inst hreach hblk hinst hrule) (by simp)
    · simp only [heq, ↓reduceIte] at hr
      exact hregs r hr
  | stackLoad s =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq
      simp only [↓reduceIte] at hr
      have hslot := hslots s hr
      have hrule : (⟨[.slot s], .reg r⟩ : Rule StackFact) ∈ instRules fn.policy r (.stackLoad s) := by
        simp [instRules]
      exact mayBeStack_closed ⟨[.slot s], .reg r⟩ (mem_stackRules_inst hreach hblk hinst hrule) (by simpa using hslot)
    · simp only [heq, ↓reduceIte] at hr
      exact hregs r hr
  | stackStore s v =>
    refine ⟨hregs, fun sl hsl => ?_⟩
    unfold update at hsl
    by_cases heq : sl = s
    · subst heq
      simp only [↓reduceIte] at hsl
      have hv := hregs v hsl
      have hrule : (⟨[.reg v], .slot sl⟩ : Rule StackFact) ∈ instRules fn.policy dst (.stackStore sl v) := by
        simp [instRules]
      exact mayBeStack_closed ⟨[.reg v], .slot sl⟩ (mem_stackRules_inst hreach hblk hinst hrule) (by simpa using hv)
    · simp only [heq, ↓reduceIte] at hsl
      exact hslots sl hsl
  | gcStore val =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq; simp at hr
    · simp only [heq, ↓reduceIte] at hr; exact hregs r hr
  | other =>
    refine ⟨fun r hr => ?_, hslots⟩
    unfold update at hr
    by_cases heq : r = dst
    · subst heq; simp at hr
    · simp only [heq, ↓reduceIte] at hr; exact hregs r hr

theorem execInsts_preserves {prog : MirProg} {fn : MirFn} {bid : Nat} {blk : Block}
    (hreach : CfgReach fn bid)
    (hblk : fn.blocks[bid]? = some blk) :
    ∀ (xs : List (Nat × Inst)), (∀ pair ∈ xs, pair ∈ blk.insts) →
    ∀ regs slots, EnvSafe prog fn regs slots →
    let (regs', slots') := execInsts fn.policy xs regs slots
    EnvSafe prog fn regs' slots'
  | [], _, regs, slots, hsafe => hsafe
  | (dst, inst) :: rest, hsub, regs, slots, hsafe => by
    have hhead : (dst, inst) ∈ blk.insts := hsub (dst, inst) (by simp)
    have htail : ∀ pair ∈ rest, pair ∈ blk.insts := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
    have hnext := execInst_preserves hreach hblk hhead hsafe
    exact execInsts_preserves hreach hblk rest htail _ _ hnext

theorem bindParams_preserves {prog : MirProg} {fn : MirFn}
    (origRegs : Nat → ValOrigin)
    (horig : ∀ r, origRegs r = .stackFrame → .reg r ∈ mayBeStackFacts prog fn) :
    ∀ (params args : List Nat) (curRegs : Nat → ValOrigin),
      (∀ r, curRegs r = .stackFrame → .reg r ∈ mayBeStackFacts prog fn) →
      (∀ a p, (a, p) ∈ args.zip params →
        .reg a ∈ mayBeStackFacts prog fn → .reg p ∈ mayBeStackFacts prog fn) →
      ∀ r, bindParams params args origRegs curRegs r = .stackFrame →
        .reg r ∈ mayBeStackFacts prog fn
  | [], _, curRegs, hcur, _, r, hr => hcur r hr
  | _ :: _, [], curRegs, hcur, _, r, hr => hcur r hr
  | p :: ps, a :: as, curRegs, hcur, hprop, r, hr => by
    apply bindParams_preserves origRegs horig ps as (update curRegs p (origRegs a))
    · intro x hx
      unfold update at hx
      by_cases heq : x = p
      · subst heq
        simp only [↓reduceIte] at hx
        exact hprop a x (by simp) (horig a hx)
      · simp only [heq, ↓reduceIte] at hx
        exact hcur x hx
    · intro a' p' hmem ha'
      exact hprop a' p' (List.mem_cons_of_mem _ hmem) ha'
    · exact hr

theorem blockStep_preserves {prog : MirProg} {fn : MirFn} {s1 s2 : MachineState}
    (hstep : BlockStep prog fn s1 s2) (hsafe : StateSafe prog fn s1) :
    StateSafe prog fn s2 := by
  rcases hsafe with ⟨hreach, henv⟩
  cases hstep with
  | @jump blk tblk target args hblk hterm htblk =>
    have hnextEnv := execInsts_preserves hreach hblk blk.insts (fun _ h => h) s1.regs s1.slots henv
    have hsucc : target ∈ blk.term.successors := by simp [hterm, Terminator.successors]
    have hvalid : fn.blocks[target]?.isSome = true := by simp [htblk]
    refine ⟨CfgReach.step hreach hblk hsucc hvalid, ?_, hnextEnv.2⟩
    intro r hr
    exact bindParams_preserves _ hnextEnv.1 tblk.params args _ hnextEnv.1
      (fun a p hp ha => branch_merge_propagates_stack hreach hblk hterm htblk hp ha) r hr
  | @branchYes blk cond yes no hblk hterm hvalid =>
    have hnextEnv := execInsts_preserves hreach hblk blk.insts (fun _ h => h) s1.regs s1.slots henv
    have hsucc : yes ∈ blk.term.successors := by simp [hterm, Terminator.successors]
    exact ⟨CfgReach.step hreach hblk hsucc hvalid, hnextEnv⟩
  | @branchNo blk cond yes no hblk hterm hvalid =>
    have hnextEnv := execInsts_preserves hreach hblk blk.insts (fun _ h => h) s1.regs s1.slots henv
    have hsucc : no ∈ blk.term.successors := by simp [hterm, Terminator.successors]
    exact ⟨CfgReach.step hreach hblk hsucc hvalid, hnextEnv⟩
  | @invokeNormal blk nblk target args normal unwind keepResult hblk hterm hnblk =>
    have hnextEnv := execInsts_preserves hreach hblk blk.insts (fun _ h => h) s1.regs s1.slots henv
    have hsucc : normal ∈ blk.term.successors := by simp [hterm, Terminator.successors]
    have hvalid : fn.blocks[normal]?.isSome = true := by simp [hnblk]
    refine ⟨CfgReach.step hreach hblk hsucc hvalid, ?_, hnextEnv.2⟩
    intro r hr
    cases keepResult with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      exact hnextEnv.1 r hr
    | true =>
      simp only [↓reduceIte] at hr
      cases hhead : nblk.params.head? with
      | none =>
        rw [hhead] at hr
        exact hnextEnv.1 r hr
      | some res =>
        rw [hhead] at hr
        unfold update at hr
        by_cases heq : r = res
        · subst heq
          simp only [↓reduceIte] at hr
          cases target with
          | runtime op =>
            simp only [invokeResultOrigin] at hr
            cases hop : op.isStack
            · simp [hop] at hr
            · have hrule : (⟨[], .reg r⟩ : Rule StackFact) ∈ termRules prog fn blk.term := by
                rw [hterm]
                simp [termRules, hnblk, hhead, hop]
              exact mayBeStack_closed ⟨[], .reg r⟩ (mem_stackRules_term hreach hblk hrule) (by simp)
          | fnCall cid =>
            simp only [invokeResultOrigin] at hr
            cases hcs : prog.calleeHasSret cid
            · simp [hcs] at hr
            · simp only [hcs, ↓reduceIte] at hr
              cases hlast : args.getLast? with
              | none => rw [hlast] at hr; cases hr
              | some buf =>
                rw [hlast] at hr
                have hbuf := hnextEnv.1 buf hr
                exact sret_invoke_propagates_stack hreach hblk hterm hcs hlast hnblk hhead hbuf
          | other =>
            simp only [invokeResultOrigin] at hr
            cases hr
        · simp only [heq, ↓reduceIte] at hr
          exact hnextEnv.1 r hr
  | @invokeUnwind blk target args normal unwind keepResult hblk hterm hvalid =>
    have hnextEnv := execInsts_preserves hreach hblk blk.insts (fun _ h => h) s1.regs s1.slots henv
    have hsucc : unwind ∈ blk.term.successors := by simp [hterm, Terminator.successors]
    exact ⟨CfgReach.step hreach hblk hsucc hvalid, hnextEnv⟩

theorem reachState_preserves {prog : MirProg} {fn : MirFn} {s1 s2 : MachineState}
    (hreach : ReachState prog fn s1 s2) (hsafe : StateSafe prog fn s1) :
    StateSafe prog fn s2 := by
  induction hreach with
  | refl => exact hsafe
  | step hstep _ ih => exact ih (blockStep_preserves hstep hsafe)

theorem verifyStackEscape_sound_aux {prog : MirProg} {fn : MirFn} {st : MachineState} {v : ValOrigin}
    (hver : verifyStackEscape prog fn = true)
    (hsret : fn.sretBytes = 0)
    (hret : Returns prog fn st v)
    (hsafe : StateSafe prog fn st) :
    v = .nonStack := by
  induction hret with
  | @ret st blk r hblk hterm =>
    rcases hsafe with ⟨hreach, henv⟩
    have hnext := execInsts_preserves hreach hblk blk.insts (fun _ h => h) st.regs st.slots henv
    cases hv : (execInsts fn.policy blk.insts st.regs st.slots).1 r with
    | nonStack => rfl
    | stackFrame =>
      have hm : .reg r ∈ mayBeStackFacts prog fn := hnext.1 r hv
      unfold verifyStackEscape at hver
      simp only [hsret, Nat.lt_irrefl, ↓reduceIte, List.all_eq_true] at hver
      have hlive : st.pc ∈ liveBlocks fn := (liveBlocks_iff_cfgReach fn st.pc).mpr hreach
      have hcheck := hver st.pc hlive
      simp only [hblk, hterm, Bool.not_eq_true'] at hcheck
      have hmem : (mayBeStackFacts prog fn).contains (StackFact.reg r) = true :=
        List.contains_iff_mem.mpr hm
      rw [hmem] at hcheck
      cases hcheck
  | step hstep _ ih =>
    exact ih (blockStep_preserves hstep hsafe)

theorem verifyStackEscape_sound {prog : MirProg} {fn : MirFn} {st0 : MachineState} {v : ValOrigin}
    (hver : verifyStackEscape prog fn = true)
    (hsret : fn.sretBytes = 0)
    (hentry : ValidEntryState fn st0)
    (hret : Returns prog fn st0 v) :
    v = .nonStack :=
  verifyStackEscape_sound_aux hver hsret hret (validEntry_safe hentry)

/-- If a non-strict (`Managed` or `InferredUnmanaged`, `sretBytes = 0`) function passes
`verifyManagedGcStores`, any reachable `.gcStore val` instruction receives a `.nonStack`
runtime value. -/
theorem verifyManagedGcStores_sound {prog : MirProg} {fn : MirFn}
    {st0 st : MachineState} {blk : Block} {prefixInsts suffixInsts : List (Nat × Inst)}
    {dst val : Nat}
    (hver : verifyManagedGcStores prog fn = true)
    (hpol : fn.policy.isStrict = false)
    (hsret : fn.sretBytes = 0)
    (hentry : ValidEntryState fn st0)
    (hsteps : ReachState prog fn st0 st)
    (hblk : fn.blocks[st.pc]? = some blk)
    (hsplit : blk.insts = prefixInsts ++ (dst, .gcStore val) :: suffixInsts) :
    (execInsts fn.policy prefixInsts st.regs st.slots).1 val = .nonStack := by
  have hsafe := reachState_preserves hsteps (validEntry_safe hentry)
  rcases hsafe with ⟨hreach, henv⟩
  have hsub : ∀ p ∈ prefixInsts, p ∈ blk.insts := by
    intro p hp; rw [hsplit]; exact List.mem_append_left _ hp
  have hpre := execInsts_preserves hreach hblk prefixInsts hsub st.regs st.slots henv
  cases hv : (execInsts fn.policy prefixInsts st.regs st.slots).1 val with
  | nonStack => rfl
  | stackFrame =>
    have hm : .reg val ∈ mayBeStackFacts prog fn := hpre.1 val hv
    unfold verifyManagedGcStores at hver
    simp only [hpol, hsret, Nat.lt_irrefl, decide_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hver
    have hlive : st.pc ∈ liveBlocks fn := (liveBlocks_iff_cfgReach fn st.pc).mpr hreach
    have hblkOk := hver st.pc hlive
    simp only [hblk] at hblkOk
    have hinstMem : (dst, .gcStore val) ∈ blk.insts := by rw [hsplit]; simp
    have hinstOk := List.all_eq_true.mp hblkOk (dst, .gcStore val) hinstMem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinstOk
    have hmem : (mayBeStackFacts prog fn).contains (StackFact.reg val) = true :=
      List.contains_iff_mem.mpr hm
    have hfalse := hinstOk.1
    rw [hmem] at hfalse
    cases hfalse

/-! ### Non-vacuous Counterexample to Naive `reg_domains` Return Checking -/

def mergedStackFn : MirFn where
  policy := .strictFlat
  sretBytes := 0
  regDomains := [.scalar, .any, .stack, .any]
  blocks :=
    [ { params := [0, 1], insts := [], term := .branch 0 1 2 }
    , { params := [], insts := [(2, .stackCompositeInit)], term := .jump 3 [2] }
    , { params := [], insts := [], term := .jump 3 [1] }
    , { params := [3], insts := [], term := .ret 3 } ]

theorem naive_domain_check_unsound_witness :
    (mergedStackFn.domainOf 3 != .stack) = true ∧
    (∃ st0, ValidEntryState mergedStackFn st0 ∧ Returns {} mergedStackFn st0 .stackFrame) ∧
    verifyStackEscape {} mergedStackFn = false := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  let st0 : MachineState := ⟨0, fun _ => .nonStack, fun _ => .nonStack⟩
  refine ⟨st0, ?_, ?_⟩
  · refine ⟨rfl, rfl, fun r hr => ?_, fun _ => rfl⟩
    cases hr
  · have h1 : BlockStep {} mergedStackFn st0 ⟨1, st0.regs, st0.slots⟩ :=
      BlockStep.branchYes (blk := mergedStackFn.blocks[0]!) rfl rfl rfl
    have h2 : BlockStep {} mergedStackFn ⟨1, st0.regs, st0.slots⟩
        ⟨3, update (update st0.regs 2 .stackFrame) 3 .stackFrame, st0.slots⟩ := by
      simpa [mergedStackFn, execInsts, execInst, bindParams, update] using
        (BlockStep.jump (prog := {}) (fn := mergedStackFn)
          (st := ⟨1, st0.regs, st0.slots⟩)
          (blk := mergedStackFn.blocks[1]!)
          (tblk := mergedStackFn.blocks[3]!)
          (target := 3) (args := [2]) rfl rfl rfl)
    have h3 : Returns {} mergedStackFn
        ⟨3, update (update st0.regs 2 .stackFrame) 3 .stackFrame, st0.slots⟩ .stackFrame := by
      simpa [mergedStackFn, execInsts, update] using
        (Returns.ret (prog := {}) (fn := mergedStackFn)
          (st := ⟨3, update (update st0.regs 2 .stackFrame) 3 .stackFrame, st0.slots⟩)
          (blk := mergedStackFn.blocks[3]!) (r := 3) rfl rfl)
    exact Returns.step h1 (Returns.step h2 h3)

end AccessModel.StackEscape
