/-
  lang/AbsTri — T47, cycle 827 (27a box bounds): **the triangle inequality for Int.natAbs, by hand** (core's lemmas may pull
  propext; this one is by constructor cases):
    sub_abs     |m ⊖ k| ≤ m + k            (Int.subNatNat)
    abs_add     |a + b| ≤ |a| + |b|
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Bij27wB
import W1.lib.Semi
import W1.lib.IntRing

namespace AbsTri

theorem sub_abs (m k : Nat) : Int.natAbs (Int.subNatNat m k) ≤ m + k := by
  unfold Int.subNatNat
  cases h : k - m with
  | zero =>
    show m - k ≤ m + k
    exact Nat.le_trans (Nat.sub_le m k) (Nat.le_add_right m k)
  | succ t =>
    show t + 1 ≤ m + k
    rw [← h]
    exact Nat.le_trans (Nat.sub_le k m) (Nat.le_add_left k m)

theorem abs_add (a b : Int) : Int.natAbs (a + b) ≤ Int.natAbs a + Int.natAbs b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Nat.le_refl _
    | negSucc n =>
      show Int.natAbs (Int.subNatNat m (n + 1)) ≤ m + (n + 1)
      exact sub_abs m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Int.natAbs (Int.subNatNat n (m + 1)) ≤ (m + 1) + n
      exact Nat.le_trans (sub_abs n (m + 1)) (Nat.le_of_eq (Nat.add_comm n (m + 1)))
    | negSucc n =>
      show m + n + 1 + 1 ≤ (m + 1) + (n + 1)
      exact Nat.le_of_eq (by lib_nat)

theorem abs_negOfNat : ∀ t : Nat, Int.natAbs (Int.negOfNat t) = t
  | 0 => rfl
  | _ + 1 => rfl

theorem abs_neg (a : Int) : Int.natAbs (-a) = Int.natAbs a := by
  cases a with
  | ofNat m => exact abs_negOfNat m
  | negSucc m => rfl

/-- |c·a| = c·|a| for a natural constant c. -/
theorem abs_c (c : Nat) (a : Int) : Int.natAbs (Int.ofNat c * a) = c * Int.natAbs a := by
  cases a with
  | ofNat m => rfl
  | negSucc m => exact abs_negOfNat (c * (m + 1))

theorem le_abs2 (q : Int) : Int.natAbs q ≤ Int.natAbs (2 * q) := by
  have e : Int.natAbs (2 * q) = 2 * Int.natAbs q := abs_c 2 q
  rw [e]
  exact Nat.le_trans (Nat.le_add_left (Int.natAbs q) (Int.natAbs q)) (Nat.le_of_eq (by lib_nat))

/-- |k − j| ≤ |k| + |j|. -/
theorem abs_sub (k j : Int) : Int.natAbs (k + -j) ≤ Int.natAbs k + Int.natAbs j := by
  have h := abs_add k (-j)
  rw [abs_neg] at h
  exact h

/-- **box for the even case**: |j|, |k| ≤ n and k = j + 2q ⇒ |2j + 3q| ≤ 8n and |q| ≤ 8n. -/
theorem box_even (j k q : Int) (n : Nat) (hj : Int.natAbs j ≤ n) (hk : Int.natAbs k ≤ n) (hq : k = j + 2 * q) :
    Int.natAbs (2 * j + 3 * q) ≤ 8 * n ∧ Int.natAbs q ≤ 8 * n := by
  have h2q : Int.natAbs q ≤ 2 * n := by
    have e : 2 * q = k + -j := by rw [hq]; lib_int
    have h3 : Int.natAbs (2 * q) ≤ 2 * n := by
      rw [e]
      exact Nat.le_trans (abs_sub k j) (Nat.le_trans (Nat.add_le_add hk hj) (Nat.le_of_eq (by lib_nat)))
    exact Nat.le_trans (le_abs2 q) h3
  have ha : Int.natAbs (2 * j + 3 * q) ≤ 8 * n := by
    refine Nat.le_trans (abs_add (2 * j) (3 * q)) ?_
    have e2 : Int.natAbs (2 * j) = 2 * Int.natAbs j := abs_c 2 j
    have e3 : Int.natAbs (3 * q) = 3 * Int.natAbs q := abs_c 3 q
    rw [e2, e3]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hj) (Nat.mul_le_mul_left 3 h2q)) (Nat.le_of_eq (by lib_nat))
  exact ⟨ha, Nat.le_trans h2q (Nat.le_trans (Nat.le_add_right (2 * n) (6 * n)) (Nat.le_of_eq (by lib_nat)))⟩

/-- **box for the odd case**: |j|, |k| ≤ n and k = j + 2q + 1 ⇒ |−1 − j| ≤ 8n + 1 and |q| ≤ 8n + 1. -/
theorem box_odd (j k q : Int) (n : Nat) (hj : Int.natAbs j ≤ n) (hk : Int.natAbs k ≤ n) (hq : k = j + 2 * q + 1) :
    Int.natAbs (-1 - j) ≤ 8 * n + 1 ∧ Int.natAbs q ≤ 8 * n + 1 := by
  have hb : Int.natAbs (-1 - j) ≤ n + 1 := by
    rw [show -1 - j = -(j + 1) by lib_int, abs_neg]
    exact Nat.le_trans (abs_add j 1) (Nat.add_le_add_right hj 1)
  have hq2 : Int.natAbs q ≤ 2 * n + 1 := by
    have e : 2 * q = (k + -j) + -1 := by rw [hq]; lib_int
    refine Nat.le_trans (le_abs2 q) ?_
    rw [e]
    refine Nat.le_trans (abs_add (k + -j) (-1)) ?_
    exact Nat.le_trans (Nat.add_le_add (abs_sub k j) (Nat.le_refl 1))
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hk hj) 1) (Nat.le_of_eq (by lib_nat)))
  exact ⟨Nat.le_trans hb (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right n (7 * n)) 1) (Nat.le_of_eq (by lib_nat))),
    Nat.le_trans hq2 (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (2 * n) (6 * n)) 1) (Nat.le_of_eq (by lib_nat)))⟩

end AbsTri

#print axioms AbsTri.sub_abs
#print axioms AbsTri.abs_add
#print axioms AbsTri.abs_negOfNat
#print axioms AbsTri.abs_neg
#print axioms AbsTri.abs_c
#print axioms AbsTri.le_abs2
#print axioms AbsTri.abs_sub
#print axioms AbsTri.box_even
#print axioms AbsTri.box_odd
