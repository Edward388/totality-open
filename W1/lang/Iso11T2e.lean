/-
  lang/Iso11T2e — T51 / G4 (b2), step (E1b-T2): **box bound on the quaternion side**: if N(α + βj) = N α + N β = m then
  every coordinate of α and β has absolute value ≤ 12m (HeckeMult11.abs_le11 on each component, N α, N β ≥ 0).
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.HeckeMult11

namespace Iso11T2e

open Euc11 (en nrm nrm_cast)

theorem nrm_sum (a b : Int × Int) (m : Nat) (h : en a + en b = Int.ofNat m) : nrm a + nrm b = m :=
  Int.ofNat.inj ((show Int.ofNat (nrm a + nrm b) = Int.ofNat (nrm a) + Int.ofNat (nrm b) from rfl).trans
    (by rw [nrm_cast, nrm_cast]; exact h))

/-- **N α + N β = m ⇒ all four coordinates are at most 12m in absolute value.** -/
theorem quat_bound (a b : Int × Int) (m : Nat) (h : en a + en b = Int.ofNat m) :
    Int.natAbs a.1 ≤ 12 * m ∧ Int.natAbs a.2 ≤ 12 * m ∧ Int.natAbs b.1 ≤ 12 * m ∧ Int.natAbs b.2 ≤ 12 * m := by
  have hs := nrm_sum a b m h
  have la : nrm a ≤ m := by rw [← hs]; exact Nat.le_add_right _ _
  have lb : nrm b ≤ m := by rw [← hs]; exact Nat.le_add_left _ _
  have A := HeckeMult11.abs_le11 a (nrm a) (nrm_cast a).symm
  have B := HeckeMult11.abs_le11 b (nrm b) (nrm_cast b).symm
  exact ⟨Nat.le_trans A.1 (Nat.mul_le_mul_left 12 la), Nat.le_trans A.2 (Nat.mul_le_mul_left 12 la),
    Nat.le_trans B.1 (Nat.mul_le_mul_left 12 lb), Nat.le_trans B.2 (Nat.mul_le_mul_left 12 lb)⟩

end Iso11T2e

#print axioms Iso11T2e.nrm_sum
#print axioms Iso11T2e.quat_bound
