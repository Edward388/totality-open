/-
  lang/Iso11T2d — T51 / G4 (b2), step (E1b-T2): **box bounds for the reindexing v = K x / 2**:
    term_le    |c · x| ≤ 2|x| for c ∈ {0, ±1, ±2}
    lin4_le    |c₁x₁ + c₂x₂ + c₃x₃ + c₄x₄| ≤ 2(|x₁| + |x₂| + |x₃| + |x₄|) for such cᵢ (the rows of K, open/E1bT2)
    half_le    2v = r and |r| ≤ B ⇒ |v| ≤ B
  Lean 4 core only, proofs by hand (AbsTri, lib_int, lib_nat), no axioms.
-/
import W1.lang.AbsTri

namespace Iso11T2d

open AbsTri

theorem term_le (c x : Int) (hc : c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) :
    Int.natAbs (c * x) ≤ 2 * Int.natAbs x := by
  have two : Int.natAbs x ≤ 2 * Int.natAbs x :=
    Nat.le_trans (Nat.le_add_left (Int.natAbs x) (Int.natAbs x)) (Nat.le_of_eq (by lib_nat))
  rcases hc with h | h | h | h | h
  · rw [h, show (0 : Int) * x = 0 by lib_int]; exact Nat.zero_le _
  · rw [h, show (1 : Int) * x = x by lib_int]; exact two
  · rw [h, show (-1 : Int) * x = -x by lib_int, abs_neg]; exact two
  · rw [h]; exact Nat.le_of_eq (abs_c 2 x)
  · rw [h, show (-2 : Int) * x = -(2 * x) by lib_int, abs_neg]; exact Nat.le_of_eq (abs_c 2 x)

theorem lin4_le (c1 c2 c3 c4 x1 x2 x3 x4 : Int)
    (h1 : c1 = 0 ∨ c1 = 1 ∨ c1 = -1 ∨ c1 = 2 ∨ c1 = -2) (h2 : c2 = 0 ∨ c2 = 1 ∨ c2 = -1 ∨ c2 = 2 ∨ c2 = -2)
    (h3 : c3 = 0 ∨ c3 = 1 ∨ c3 = -1 ∨ c3 = 2 ∨ c3 = -2) (h4 : c4 = 0 ∨ c4 = 1 ∨ c4 = -1 ∨ c4 = 2 ∨ c4 = -2) :
    Int.natAbs (c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4) ≤
      2 * (Int.natAbs x1 + Int.natAbs x2 + Int.natAbs x3 + Int.natAbs x4) := by
  have a := abs_add (c1 * x1 + c2 * x2 + c3 * x3) (c4 * x4)
  have b := abs_add (c1 * x1 + c2 * x2) (c3 * x3)
  have c := abs_add (c1 * x1) (c2 * x2)
  have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (term_le c1 x1 h1) (term_le c2 x2 h2)) (term_le c3 x3 h3))
    (term_le c4 x4 h4)
  have t := Nat.add_le_add (Nat.add_le_add c (Nat.le_refl (Int.natAbs (c3 * x3)))) (Nat.le_refl (Int.natAbs (c4 * x4)))
  have u := Nat.add_le_add b (Nat.le_refl (Int.natAbs (c4 * x4)))
  exact Nat.le_trans a (Nat.le_trans u (Nat.le_trans t (Nat.le_trans s (Nat.le_of_eq (by lib_nat)))))

theorem half_le (v r : Int) (B : Nat) (h : 2 * v = r) (hr : Int.natAbs r ≤ B) : Int.natAbs v ≤ B :=
  Nat.le_trans (le_abs2 v) (by rw [h]; exact hr)

end Iso11T2d

#print axioms Iso11T2d.term_le
#print axioms Iso11T2d.lin4_le
#print axioms Iso11T2d.half_le
