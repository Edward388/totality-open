/-
  lang/Iso11T2 — T51 / G4 (b2), step (E1b-T2): **the reindexing maps of the T₂ split are isometries**.
  For v ∈ ℤ⁴ and the three right ideals of norm 2 of Λ = O + Oj (the Quat11X classes, open/E1bT2), x = M v has
    N x = 2 (q(v₁, v₂) + q(v₃, v₄))                                         (M0, the principal class (1 + j)Λ)
    N x = 2 (2Σvᵢ² + 2v₁v₂ + v₁v₃ + v₁v₄ + v₂v₃ + 2v₃v₄) = vᵀ A v        (M1, M2, the two other classes; Gram A, det 121)
  with N(a₁ + a₂θ + (b₁ + b₂θ)j) = en(a₁, a₂) + en(b₁, b₂), q = en = x² + xy + 3y² (Euc11.en).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Euc11
import W1.lib.IntRing

namespace Iso11T2

open Euc11 (en)

def qA (v1 v2 v3 v4 : Int) : Int :=
  2 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) + 2 * (v1 * v2) + v1 * v3 + v1 * v4 + v2 * v3 + 2 * (v3 * v4)

/-- **M0 is an isometry onto its class.** -/
theorem norm_M0 (v1 v2 v3 v4 : Int) :
    en ((-1) * v1 + (-1) * v3, (-1) * v2 + (-1) * v4) + en ((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4, (-1) * v2 + (1) * v4) = 2 * (en (v1, v2) + en (v3, v4)) := by
  show ((-1) * v1 + (-1) * v3) * ((-1) * v1 + (-1) * v3) + ((-1) * v1 + (-1) * v3) * ((-1) * v2 + (-1) * v4) + 3 * (((-1) * v2 + (-1) * v4) * ((-1) * v2 + (-1) * v4)) + (((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) * ((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) + ((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) * ((-1) * v2 + (1) * v4) + 3 * (((-1) * v2 + (1) * v4) * ((-1) * v2 + (1) * v4))) = 2 * (v1 * v1 + v1 * v2 + 3 * (v2 * v2) + (v3 * v3 + v3 * v4 + 3 * (v4 * v4)))
  lib_int

/-- **M1 is an isometry onto its class.** -/
theorem norm_M1 (v1 v2 v3 v4 : Int) :
    en ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4, (1) * v3 + (1) * v4) + en ((1) * v2 + (1) * v3 + (-1) * v4, (-1) * v2) = 2 * qA v1 v2 v3 v4 := by
  show ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) * ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) + ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) * ((1) * v3 + (1) * v4) + 3 * (((1) * v3 + (1) * v4) * ((1) * v3 + (1) * v4)) + (((1) * v2 + (1) * v3 + (-1) * v4) * ((1) * v2 + (1) * v3 + (-1) * v4) + ((1) * v2 + (1) * v3 + (-1) * v4) * ((-1) * v2) + 3 * (((-1) * v2) * ((-1) * v2))) = 2 * (2 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) + 2 * (v1 * v2) + v1 * v3 + v1 * v4 + v2 * v3 + 2 * (v3 * v4))
  lib_int

/-- **M2 is an isometry onto its class.** -/
theorem norm_M2 (v1 v2 v3 v4 : Int) :
    en ((-2) * v1 + (-1) * v2, (-1) * v3 + (-1) * v4) + en ((1) * v3 + (-1) * v4, (1) * v2) = 2 * qA v1 v2 v3 v4 := by
  show ((-2) * v1 + (-1) * v2) * ((-2) * v1 + (-1) * v2) + ((-2) * v1 + (-1) * v2) * ((-1) * v3 + (-1) * v4) + 3 * (((-1) * v3 + (-1) * v4) * ((-1) * v3 + (-1) * v4)) + (((1) * v3 + (-1) * v4) * ((1) * v3 + (-1) * v4) + ((1) * v3 + (-1) * v4) * ((1) * v2) + 3 * (((1) * v2) * ((1) * v2))) = 2 * (2 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) + 2 * (v1 * v2) + v1 * v3 + v1 * v4 + v2 * v3 + 2 * (v3 * v4))
  lib_int

/-- M0 ∘ K = 2 (K = 2 M0⁻¹ = [[-1, 0, 1, 1], [0, -1, 0, -1], [-1, 0, -1, -1], [0, -1, 0, 1]]), coordinate by coordinate. -/
theorem inv_M0_1 (x1 _x2 x3 x4 : Int) : (-1) * ((-1) * x1 + (1) * x3 + (1) * x4) + (-1) * ((-1) * x1 + (-1) * x3 + (-1) * x4) = 2 * x1 := by lib_int
theorem inv_M0_2 (_x1 x2 _x3 x4 : Int) : (-1) * ((-1) * x2 + (-1) * x4) + (-1) * ((-1) * x2 + (1) * x4) = 2 * x2 := by lib_int
theorem inv_M0_3 (x1 x2 x3 x4 : Int) : (1) * ((-1) * x1 + (1) * x3 + (1) * x4) + (1) * ((-1) * x2 + (-1) * x4) + (-1) * ((-1) * x1 + (-1) * x3 + (-1) * x4) + (-1) * ((-1) * x2 + (1) * x4) = 2 * x3 := by lib_int
theorem inv_M0_4 (_x1 x2 _x3 x4 : Int) : (-1) * ((-1) * x2 + (-1) * x4) + (1) * ((-1) * x2 + (1) * x4) = 2 * x4 := by lib_int

/-- M1 ∘ K = 2 (K = 2 M1⁻¹ = [[-1, -1, 0, 1], [0, 0, 0, -2], [0, 1, 1, 1], [0, 1, -1, -1]]), coordinate by coordinate. -/
theorem inv_M1_1 (x1 x2 x3 x4 : Int) : (-2) * ((-1) * x1 + (-1) * x2 + (1) * x4) + (-1) * ((-2) * x4) + (-1) * ((1) * x2 + (1) * x3 + (1) * x4) + (-1) * ((1) * x2 + (-1) * x3 + (-1) * x4) = 2 * x1 := by lib_int
theorem inv_M1_2 (_x1 x2 x3 x4 : Int) : (1) * ((1) * x2 + (1) * x3 + (1) * x4) + (1) * ((1) * x2 + (-1) * x3 + (-1) * x4) = 2 * x2 := by lib_int
theorem inv_M1_3 (_x1 x2 x3 x4 : Int) : (1) * ((-2) * x4) + (1) * ((1) * x2 + (1) * x3 + (1) * x4) + (-1) * ((1) * x2 + (-1) * x3 + (-1) * x4) = 2 * x3 := by lib_int
theorem inv_M1_4 (_x1 _x2 _x3 x4 : Int) : (-1) * ((-2) * x4) = 2 * x4 := by lib_int

/-- M2 ∘ K = 2 (K = 2 M2⁻¹ = [[-1, 0, 0, -1], [0, 0, 0, 2], [0, -1, 1, 0], [0, -1, -1, 0]]), coordinate by coordinate. -/
theorem inv_M2_1 (x1 _x2 _x3 x4 : Int) : (-2) * ((-1) * x1 + (-1) * x4) + (-1) * ((2) * x4) = 2 * x1 := by lib_int
theorem inv_M2_2 (_x1 x2 x3 _x4 : Int) : (-1) * ((-1) * x2 + (1) * x3) + (-1) * ((-1) * x2 + (-1) * x3) = 2 * x2 := by lib_int
theorem inv_M2_3 (_x1 x2 x3 _x4 : Int) : (1) * ((-1) * x2 + (1) * x3) + (-1) * ((-1) * x2 + (-1) * x3) = 2 * x3 := by lib_int
theorem inv_M2_4 (_x1 _x2 _x3 x4 : Int) : (1) * ((2) * x4) = 2 * x4 := by lib_int

end Iso11T2

#print axioms Iso11T2.qA
#print axioms Iso11T2.norm_M0
#print axioms Iso11T2.norm_M1
#print axioms Iso11T2.norm_M2
#print axioms Iso11T2.inv_M0_1
#print axioms Iso11T2.inv_M0_2
#print axioms Iso11T2.inv_M0_3
#print axioms Iso11T2.inv_M0_4
#print axioms Iso11T2.inv_M1_1
#print axioms Iso11T2.inv_M1_2
#print axioms Iso11T2.inv_M1_3
#print axioms Iso11T2.inv_M1_4
#print axioms Iso11T2.inv_M2_1
#print axioms Iso11T2.inv_M2_2
#print axioms Iso11T2.inv_M2_3
#print axioms Iso11T2.inv_M2_4
