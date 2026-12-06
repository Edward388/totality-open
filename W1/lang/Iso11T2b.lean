/-
  lang/Iso11T2b — T51 / G4 (b2), step (E1b-T2): **the reindexing maps land in their classes**: for x = M v
  (Iso11T2), the parity conditions of the Quat11X classes hold —
    M0: sg(a₁ + b₁ + b₂) = sg(a₂ − b₂) = 1          (the class (1 + j)Λ, Quat11X.cls1)
    M2: sg(b₁ + a₂) = sg(b₂ + a₁) = 1               (the class β ≡ θᾱ, Quat11X.keyW)
    M1: sg(b₁ + a₁) = sg(b₂ + a₁ + a₂) = 1          (the class β ≡ θ²ᾱ, Quat11X.keyW2)
  each linear form is 2·(integer) by lib_int, and sg(0 + 2w) = sg 0 = 1 (All27w.sg_even).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Chi11
import W1.lib.IntRing

namespace Iso11T2b

open All27w (sg)

theorem sg_dbl (w : Int) : sg (0 + 2 * w) = 1 := by
  rw [All27w.sg_even] <;> rfl

theorem cls_M0_1 (v1 v2 v3 v4 : Int) : sg (((-1) * v1 + (-1) * v3) + (((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) + ((-1) * v2 + (1) * v4))) = 1 := by
  rw [show ((-1) * v1 + (-1) * v3) + (((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) + ((-1) * v2 + (1) * v4)) = 0 + 2 * ((-1) * v3) by lib_int]
  exact sg_dbl _

theorem cls_M0_2 (_v1 v2 _v3 v4 : Int) : sg (((-1) * v2 + (-1) * v4) + -((-1) * v2 + (1) * v4)) = 1 := by
  rw [show ((-1) * v2 + (-1) * v4) + -((-1) * v2 + (1) * v4) = 0 + 2 * ((-1) * v4) by lib_int]
  exact sg_dbl _

theorem cls_M1_1 (v1 v2 v3 v4 : Int) : sg (((1) * v2 + (1) * v3 + (-1) * v4) + ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4)) = 1 := by
  rw [show ((1) * v2 + (1) * v3 + (-1) * v4) + ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) = 0 + 2 * ((-1) * v1 + (-1) * v4) by lib_int]
  exact sg_dbl _

theorem cls_M1_2 (v1 v2 v3 v4 : Int) : sg (((-1) * v2) + (((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) + ((1) * v3 + (1) * v4))) = 1 := by
  rw [show ((-1) * v2) + (((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) + ((1) * v3 + (1) * v4)) = 0 + 2 * ((-1) * v1 + (-1) * v2) by lib_int]
  exact sg_dbl _

theorem cls_M2_1 (_v1 _v2 v3 v4 : Int) : sg (((1) * v3 + (-1) * v4) + ((-1) * v3 + (-1) * v4)) = 1 := by
  rw [show ((1) * v3 + (-1) * v4) + ((-1) * v3 + (-1) * v4) = 0 + 2 * ((-1) * v4) by lib_int]
  exact sg_dbl _

theorem cls_M2_2 (v1 v2 _v3 _v4 : Int) : sg (((1) * v2) + ((-2) * v1 + (-1) * v2)) = 1 := by
  rw [show ((1) * v2) + ((-2) * v1 + (-1) * v2) = 0 + 2 * ((-1) * v1) by lib_int]
  exact sg_dbl _

end Iso11T2b

#print axioms Iso11T2b.sg_dbl
#print axioms Iso11T2b.cls_M0_1
#print axioms Iso11T2b.cls_M0_2
#print axioms Iso11T2b.cls_M1_1
#print axioms Iso11T2b.cls_M1_2
#print axioms Iso11T2b.cls_M2_1
#print axioms Iso11T2b.cls_M2_2
