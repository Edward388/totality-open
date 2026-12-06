/-
  lang/Iso11T2q — T51 / G4 (b2), step (E1b-T2, row 2): **box bound for the A-form**: qA(v) = m ⇒ |vᵢ| ≤ 120 m,
  from the sum-of-squares certificates D·qA = Σ c_j L_j² + c·vᵢ² (c ≥ D; data/t51/e1b_qAsos.py, an LDL with vᵢ last).
  Lean 4 core only, proofs by hand (lib_int, GaussEuclid.nas), no axioms.
-/
import W1.lang.Iso11T2
import W1.lang.HeckeMult11
import W1.lib.IntRing

namespace Iso11T2q

set_option maxHeartbeats 0 in
theorem bound_1 (v1 v2 v3 v4 : Int) (m : Nat) (h : Iso11T2.qA v1 v2 v3 v4 = Int.ofNat m) :
    Int.natAbs v1 ≤ 120 * m := by
  have hN : 15 * (Int.natAbs ((2) * v1 + (4) * v2 + (1) * v3) * Int.natAbs ((2) * v1 + (4) * v2 + (1) * v3)) + 1 * (Int.natAbs ((2) * v1 + (15) * v3 + (8) * v4) * Int.natAbs ((2) * v1 + (15) * v3 + (8) * v4)) + 11 * (Int.natAbs ((1) * v1 + (4) * v4) * Int.natAbs ((1) * v1 + (4) * v4)) + 165 * (Int.natAbs (v1) * Int.natAbs (v1)) = 120 * m := Int.ofNat.inj (by
    show 15 * Int.ofNat (Int.natAbs ((2) * v1 + (4) * v2 + (1) * v3) * Int.natAbs ((2) * v1 + (4) * v2 + (1) * v3)) + 1 * Int.ofNat (Int.natAbs ((2) * v1 + (15) * v3 + (8) * v4) * Int.natAbs ((2) * v1 + (15) * v3 + (8) * v4)) + 11 * Int.ofNat (Int.natAbs ((1) * v1 + (4) * v4) * Int.natAbs ((1) * v1 + (4) * v4)) + 165 * Int.ofNat (Int.natAbs (v1) * Int.natAbs (v1)) = 120 * Int.ofNat m
    rw [GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, ← h]
    unfold Iso11T2.qA
    lib_int)
  have s1 : Int.natAbs v1 ≤ 165 * (Int.natAbs v1 * Int.natAbs v1) :=
    Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 1 164)))
  have s2 : 165 * (Int.natAbs v1 * Int.natAbs v1) ≤ 120 * m :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hN)
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.mul_le_mul_right m (Nat.le_add_left 120 0)))

set_option maxHeartbeats 0 in
theorem bound_2 (v1 v2 v3 v4 : Int) (m : Nat) (h : Iso11T2.qA v1 v2 v3 v4 = Int.ofNat m) :
    Int.natAbs v2 ≤ 120 * m := by
  have hN : 15 * (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4)) + 1 * (Int.natAbs ((2) * v2 + (15) * v3 + (7) * v4) * Int.natAbs ((2) * v2 + (15) * v3 + (7) * v4)) + 11 * (Int.natAbs ((-1) * v2 + (4) * v4) * Int.natAbs ((-1) * v2 + (4) * v4)) + 165 * (Int.natAbs (v2) * Int.natAbs (v2)) = 120 * m := Int.ofNat.inj (by
    show 15 * Int.ofNat (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4)) + 1 * Int.ofNat (Int.natAbs ((2) * v2 + (15) * v3 + (7) * v4) * Int.natAbs ((2) * v2 + (15) * v3 + (7) * v4)) + 11 * Int.ofNat (Int.natAbs ((-1) * v2 + (4) * v4) * Int.natAbs ((-1) * v2 + (4) * v4)) + 165 * Int.ofNat (Int.natAbs (v2) * Int.natAbs (v2)) = 120 * Int.ofNat m
    rw [GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, ← h]
    unfold Iso11T2.qA
    lib_int)
  have s1 : Int.natAbs v2 ≤ 165 * (Int.natAbs v2 * Int.natAbs v2) :=
    Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 1 164)))
  have s2 : 165 * (Int.natAbs v2 * Int.natAbs v2) ≤ 120 * m :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hN)
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.mul_le_mul_right m (Nat.le_add_left 120 0)))

set_option maxHeartbeats 0 in
theorem bound_3 (v1 v2 v3 v4 : Int) (m : Nat) (h : Iso11T2.qA v1 v2 v3 v4 = Int.ofNat m) :
    Int.natAbs v3 ≤ 120 * m := by
  have hN : 3 * (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4)) + 1 * (Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4) * Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4)) + 11 * (Int.natAbs ((1) * v3 + (2) * v4) * Int.natAbs ((1) * v3 + (2) * v4)) + 33 * (Int.natAbs (v3) * Int.natAbs (v3)) = 24 * m := Int.ofNat.inj (by
    show 3 * Int.ofNat (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4)) + 1 * Int.ofNat (Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4) * Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4)) + 11 * Int.ofNat (Int.natAbs ((1) * v3 + (2) * v4) * Int.natAbs ((1) * v3 + (2) * v4)) + 33 * Int.ofNat (Int.natAbs (v3) * Int.natAbs (v3)) = 24 * Int.ofNat m
    rw [GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, ← h]
    unfold Iso11T2.qA
    lib_int)
  have s1 : Int.natAbs v3 ≤ 33 * (Int.natAbs v3 * Int.natAbs v3) :=
    Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 1 32)))
  have s2 : 33 * (Int.natAbs v3 * Int.natAbs v3) ≤ 24 * m :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hN)
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.mul_le_mul_right m (Nat.le_add_left 24 96)))

set_option maxHeartbeats 0 in
theorem bound_4 (v1 v2 v3 v4 : Int) (m : Nat) (h : Iso11T2.qA v1 v2 v3 v4 = Int.ofNat m) :
    Int.natAbs v4 ≤ 120 * m := by
  have hN : 3 * (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4)) + 1 * (Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4) * Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4)) + 11 * (Int.natAbs ((2) * v3 + (1) * v4) * Int.natAbs ((2) * v3 + (1) * v4)) + 33 * (Int.natAbs (v4) * Int.natAbs (v4)) = 24 * m := Int.ofNat.inj (by
    show 3 * Int.ofNat (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (1) * v4)) + 1 * Int.ofNat (Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4) * Int.natAbs ((6) * v2 + (1) * v3 + (-1) * v4)) + 11 * Int.ofNat (Int.natAbs ((2) * v3 + (1) * v4) * Int.natAbs ((2) * v3 + (1) * v4)) + 33 * Int.ofNat (Int.natAbs (v4) * Int.natAbs (v4)) = 24 * Int.ofNat m
    rw [GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, ← h]
    unfold Iso11T2.qA
    lib_int)
  have s1 : Int.natAbs v4 ≤ 33 * (Int.natAbs v4 * Int.natAbs v4) :=
    Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 1 32)))
  have s2 : 33 * (Int.natAbs v4 * Int.natAbs v4) ≤ 24 * m :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hN)
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.mul_le_mul_right m (Nat.le_add_left 24 96)))

/-- **qA(v) = m ⇒ all four coordinates are at most 120m in absolute value.** -/
theorem qA_bound (v1 v2 v3 v4 : Int) (m : Nat) (h : Iso11T2.qA v1 v2 v3 v4 = Int.ofNat m) :
    Int.natAbs v1 ≤ 120 * m ∧ Int.natAbs v2 ≤ 120 * m ∧ Int.natAbs v3 ≤ 120 * m ∧ Int.natAbs v4 ≤ 120 * m :=
  ⟨bound_1 v1 v2 v3 v4 m h, bound_2 v1 v2 v3 v4 m h, bound_3 v1 v2 v3 v4 m h, bound_4 v1 v2 v3 v4 m h⟩

end Iso11T2q

#print axioms Iso11T2q.bound_1
#print axioms Iso11T2q.bound_2
#print axioms Iso11T2q.bound_3
#print axioms Iso11T2q.bound_4
#print axioms Iso11T2q.qA_bound
