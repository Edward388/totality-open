/-
  lang/Iso11T2g — T51 / G4 (b2), step (E1b-T2): **K (M v) = 2v** for the three reindexing maps M of the T₂ split
  (K = 2M⁻¹ integral, open/E1bT2), coordinate by coordinate: the composition order opposite to Iso11T2.inv_Mk_i.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lib.IntRing

namespace Iso11T2g

theorem kinv_M0_1 (v1 v2 v3 v4 : Int) : (-1) * ((-1) * v1 + (-1) * v3) + (1) * ((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) + (1) * ((-1) * v2 + (1) * v4) = 2 * v1 := by lib_int
theorem kinv_M0_2 (_v1 v2 _v3 v4 : Int) : (-1) * ((-1) * v2 + (-1) * v4) + (-1) * ((-1) * v2 + (1) * v4) = 2 * v2 := by lib_int
theorem kinv_M0_3 (v1 v2 v3 v4 : Int) : (-1) * ((-1) * v1 + (-1) * v3) + (-1) * ((1) * v1 + (1) * v2 + (-1) * v3 + (-1) * v4) + (-1) * ((-1) * v2 + (1) * v4) = 2 * v3 := by lib_int
theorem kinv_M0_4 (_v1 v2 _v3 v4 : Int) : (-1) * ((-1) * v2 + (-1) * v4) + (1) * ((-1) * v2 + (1) * v4) = 2 * v4 := by lib_int

theorem kinv_M1_1 (v1 v2 v3 v4 : Int) : (-1) * ((-2) * v1 + (-1) * v2 + (-1) * v3 + (-1) * v4) + (-1) * ((1) * v3 + (1) * v4) + (1) * ((-1) * v2) = 2 * v1 := by lib_int
theorem kinv_M1_2 (_v1 v2 _v3 _v4 : Int) : (-2) * ((-1) * v2) = 2 * v2 := by lib_int
theorem kinv_M1_3 (_v1 v2 v3 v4 : Int) : (1) * ((1) * v3 + (1) * v4) + (1) * ((1) * v2 + (1) * v3 + (-1) * v4) + (1) * ((-1) * v2) = 2 * v3 := by lib_int
theorem kinv_M1_4 (_v1 v2 v3 v4 : Int) : (1) * ((1) * v3 + (1) * v4) + (-1) * ((1) * v2 + (1) * v3 + (-1) * v4) + (-1) * ((-1) * v2) = 2 * v4 := by lib_int

theorem kinv_M2_1 (v1 v2 _v3 _v4 : Int) : (-1) * ((-2) * v1 + (-1) * v2) + (-1) * ((1) * v2) = 2 * v1 := by lib_int
theorem kinv_M2_2 (_v1 v2 _v3 _v4 : Int) : (2) * ((1) * v2) = 2 * v2 := by lib_int
theorem kinv_M2_3 (_v1 _v2 v3 v4 : Int) : (-1) * ((-1) * v3 + (-1) * v4) + (1) * ((1) * v3 + (-1) * v4) = 2 * v3 := by lib_int
theorem kinv_M2_4 (_v1 _v2 v3 v4 : Int) : (-1) * ((-1) * v3 + (-1) * v4) + (-1) * ((1) * v3 + (-1) * v4) = 2 * v4 := by lib_int

end Iso11T2g

#print axioms Iso11T2g.kinv_M0_1
#print axioms Iso11T2g.kinv_M0_2
#print axioms Iso11T2g.kinv_M0_3
#print axioms Iso11T2g.kinv_M0_4
#print axioms Iso11T2g.kinv_M1_1
#print axioms Iso11T2g.kinv_M1_2
#print axioms Iso11T2g.kinv_M1_3
#print axioms Iso11T2g.kinv_M1_4
#print axioms Iso11T2g.kinv_M2_1
#print axioms Iso11T2g.kinv_M2_2
#print axioms Iso11T2g.kinv_M2_3
#print axioms Iso11T2g.kinv_M2_4
