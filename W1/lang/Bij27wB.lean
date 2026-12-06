/-
  lang/Bij27wB — T47, cycle 826 (box bound for the 27a reindexing): **j(3j + 1) is a natural number ≥ |j|**, hence
  1 + 3j(3j + 1) + 9k(3k + 1) = n forces |j|, |k| ≤ n (no triangle inequality, no Int order lemmas):
    pent_nat     j(3j + 1) = A with A : ℕ and |j| ≤ A          (cases on the Int constructors)
    box_bound    1 + 3j(3j + 1) + 9k(3k + 1) = n  ⇒  |j| ≤ n ∧ |k| ≤ n
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckeMult

namespace Bij27wB

/-- **j(3j + 1) as a natural number dominating |j|.** -/
theorem pent_nat (j : Int) : ∃ A : Nat, j * (3 * j + 1) = Int.ofNat A ∧ Int.natAbs j ≤ A := by
  cases j with
  | ofNat m =>
    refine ⟨m * (3 * m + 1), rfl, ?_⟩
    show m ≤ m * (3 * m + 1)
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one m).symm) (Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.zero_le (3 * m))))
  | negSucc m =>
    refine ⟨m * (3 * m + 2) + (3 * m + 2), ?_, ?_⟩
    · show (-(Int.ofNat m + 1)) * (3 * (-(Int.ofNat m + 1)) + 1) = Int.ofNat m * (3 * Int.ofNat m + 2) + (3 * Int.ofNat m + 2)
      lib_int
    · show m + 1 ≤ m * (3 * m + 2) + (3 * m + 2)
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right (m + 1) (2 * m + 1)) (Nat.le_of_eq (by lib_nat)))
        (Nat.le_add_left (3 * m + 2) (m * (3 * m + 2)))

/-- **the box bound**: 1 + 3j(3j + 1) + 9k(3k + 1) = n ⇒ |j| ≤ n and |k| ≤ n. -/
theorem box_bound (j k : Int) (n : Nat) (h : 1 + 3 * (j * (3 * j + 1)) + 9 * (k * (3 * k + 1)) = Int.ofNat n) :
    Int.natAbs j ≤ n ∧ Int.natAbs k ≤ n := by
  obtain ⟨A, hA, hjA⟩ := pent_nat j
  obtain ⟨B, hB, hkB⟩ := pent_nat k
  have hn : 1 + 3 * A + 9 * B = n := Int.ofNat.inj
    ((show Int.ofNat (1 + 3 * A + 9 * B) = 1 + 3 * Int.ofNat A + 9 * Int.ofNat B from rfl).trans (by rw [← hA, ← hB]; exact h))
  refine ⟨Nat.le_trans hjA ?_, Nat.le_trans hkB ?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left A (2 * A)) (Nat.le_of_eq (by lib_nat)))
      (Nat.le_trans (Nat.le_add_right (3 * A) (9 * B + 1)) (Nat.le_of_eq ((show 3 * A + (9 * B + 1) = 1 + 3 * A + 9 * B by lib_nat).trans hn)))
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left B (8 * B)) (Nat.le_of_eq (by lib_nat)))
      (Nat.le_trans (Nat.le_add_left (9 * B) (1 + 3 * A)) (Nat.le_of_eq hn))

end Bij27wB

#print axioms Bij27wB.pent_nat
#print axioms Bij27wB.box_bound
