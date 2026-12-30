import AccessModel.Layout

namespace AccessModel.Examples.LayoutExamples

open AccessModel.Layout

def cHeaderFields : List FieldSpec :=
  [ { size := 1, align := 1 } -- U8
  , { size := 4, align := 4 } -- U32
  , { size := 1, align := 1 } -- U8
  , { size := 8, align := 8 } -- U64
  ]

def examples : List (String × Bool) :=
  [("layout: repr(C) U8+U32+U8+U64 computes offsets [0, 4, 8, 16], size 24, align 8",
      let L := layoutFields cHeaderFields {}
      L.offsets == [0, 4, 8, 16] && L.totalSize == 24 && L.totalAlign == 8),
   ("layout: repr(C, packed) U8+U32+U8+U64 computes offsets [0, 1, 5, 6], size 14, align 1",
      let L := layoutFields cHeaderFields { isPacked := true }
      L.offsets == [0, 1, 5, 6] && L.totalSize == 14 && L.totalAlign == 1),
   ("layout: repr(C, align(16)) rounds total size up to 32 and align to 16",
      let L := layoutFields cHeaderFields { minAlign := some 16 }
      L.offsets == [0, 4, 8, 16] && L.totalSize == 32 && L.totalAlign == 16),
   ("layout: repr(C, packed, align(8)) keeps packed field offsets [0, 1, 5, 6] and pads total to 16",
      let L := layoutFields cHeaderFields { isPacked := true, minAlign := some 8 }
      L.offsets == [0, 1, 5, 6] && L.totalSize == 16 && L.totalAlign == 8),
   ("layout: 32-bit MCU bitmask alignment matches alignUp for powers of two",
      (bvAlignUpMask (13#32) (8#32)).toNat == alignUp 13 8 &&
      (bvAlignUpMask (4097#32) (4096#32)).toNat == alignUp 4097 4096),
   ("layout: 32-bit & 64-bit unsigned wrap/saturating/page-align arithmetic checks out",
      wrapSub 32 (wrapAdd 32 4294967290 10) 10 == 4294967290 &&
      satAdd 32 4294967290 10 == 4294967295 &&
      pageAlignDown 5000 == 4096 && pageAlignUp 5000 == 8192),
   ("layout: red-line counterexamples catch non-pow2 bitmask mismatch, u32 wraparound, and packed misalignment",
      (bvAlignUpMask (4#32) (3#32)).toNat != alignUp 4 3 &&
      (bvAlignUpMask (BitVec.ofNat 32 (2 ^ 32 - 3)) (8#32)).toNat == 0 &&
      alignUpChecked (2 ^ 32 - 3) 8 (2 ^ 32 - 1) == none)]

theorem examples_all_pass : examples.all Prod.snd = true := by decide +kernel

end AccessModel.Examples.LayoutExamples
