/-
  lang/Bij11wB — T51 (box bound for the 11a reindexing; port of lang/Bij27wB): **1 + j(3j + 1) + 11k(3k + 1) = n forces
  |j|, |k| ≤ n** (Bij27wB.pent_nat: j(3j + 1) is a natural number ≥ |j|; no Int order lemmas):
    box_bound
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Bij27wB

namespace Bij11wB

/-- **the box bound**: 1 + j(3j + 1) + 11k(3k + 1) = n ⇒ |j| ≤ n and |k| ≤ n. -/
theorem box_bound (j k : Int) (n : Nat) (h : 1 + j * (3 * j + 1) + 11 * (k * (3 * k + 1)) = Int.ofNat n) :
    Int.natAbs j ≤ n ∧ Int.natAbs k ≤ n := by
  obtain ⟨A, hA, hjA⟩ := Bij27wB.pent_nat j
  obtain ⟨B, hB, hkB⟩ := Bij27wB.pent_nat k
  have hn : 1 + A + 11 * B = n := Int.ofNat.inj
    ((show Int.ofNat (1 + A + 11 * B) = 1 + Int.ofNat A + 11 * Int.ofNat B from rfl).trans (by rw [← hA, ← hB]; exact h))
  refine ⟨Nat.le_trans hjA ?_, Nat.le_trans hkB ?_⟩
  · exact Nat.le_trans (Nat.le_add_right A (11 * B + 1)) (Nat.le_of_eq ((show A + (11 * B + 1) = 1 + A + 11 * B by lib_nat).trans hn))
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left B (10 * B)) (Nat.le_of_eq (by lib_nat)))
      (Nat.le_trans (Nat.le_add_left (11 * B) (1 + A)) (Nat.le_of_eq hn))

end Bij11wB

#print axioms Bij11wB.box_bound
