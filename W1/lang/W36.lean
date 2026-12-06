/-
  lang/W36 — T47, cycle 577: witnesses and weights for 36a at a prime p = 2m + 3 = a² + 3b², a ≡ 1 (mod 3):
    a ± b is odd; a ∓ 3b = 6j + 1 for an integer j; 2i + 1 = ±(a ± b) for a natural i;
    the weight (−1)^|j| (−1)^i (2i + 1) of (j, i) with 6j + 1 = a − 3b, 2i + 1 = ±(a + b) is a + b (and with a + 3b, ±(a − b): a − b).

    odd_ab, j_of, i_of       witnesses
    sg2_j                    (−1)^|j| ≡ 6j + 1 (mod 4)
    weight                   the weight is exactly a + b (sign forced mod 4)
    natAbs_le6, sq_bound     |j| ≤ |6j + 1| ≤ (6j+1)²
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Rep36
import W1.lang.Prim32

namespace Hecke36

open LibInt GaussInt Hecke32

/-- a² + 3b² = 2m + 3 ⇒ a + b is odd. -/
theorem odd_ab (m : Nat) (a b : Int) (hab : a * a + 3 * (b * b) = Int.ofNat (2 * m + 1 + 1 + 1)) : ∃ r, a + b = 2 * r + 1 := by
  cases int_even_odd (a + b) with
  | inr h => exact h
  | inl h =>
    obtain ⟨e, he⟩ := h
    exfalso
    apply two_ne_one (2 * (e * e - e * b + b * b) - Int.ofNat m - 1)
    have ha : a = 2 * e - b := by calc a = (a + b) - b := by lib_int
      _ = _ := by rw [he]
    have : Int.ofNat (2 * m + 1 + 1 + 1) = 2 * Int.ofNat m + 3 := rfl
    rw [this, ha] at hab
    calc _ = (2 * e - b) * (2 * e - b) + 3 * (b * b) - 2 * Int.ofNat m - 2 := by lib_int
      _ = _ := by rw [hab]; lib_int

/-- a ≡ 1 (mod 3), a − 3εb odd (ε = ±1 as s) ⇒ a − 3εb = 6j + 1. -/
theorem j_of (a b c : Int) (hc : a - 1 = 3 * c) (r : Int) (hr : a + b = 2 * r + 1) (s : Int) (hs : s = 1 ∨ s = -1) :
    ∃ j : Int, a - 3 * (s * b) = 6 * j + 1 := by
  cases int_even_odd (c - s * b) with
  | inl h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d, by calc a - 3 * (s * b) = (a - 1) - 3 * (s * b) + 1 := by lib_int
      _ = 3 * (c - s * b) + 1 := by rw [hc]; lib_int
      _ = _ := by rw [hd]; lib_int⟩
  | inr h =>
    obtain ⟨d, hd⟩ := h
    exfalso
    -- a − 3sb = 6d + 4 is even, but a − 3sb = (a + b) − (1 + 3s)b with 1 + 3s ∈ {4, −2} even, and a + b odd
    have e1 : a - 3 * (s * b) = 2 * (3 * d + 2) := by
      calc a - 3 * (s * b) = (a - 1) - 3 * (s * b) + 1 := by lib_int
        _ = 3 * (c - s * b) + 1 := by rw [hc]; lib_int
        _ = _ := by rw [hd]; lib_int
    cases hs with
    | inl h1 =>
      rw [h1] at e1
      exact int_odd_ne_even r (3 * d + 2 + 2 * b) (by rw [← hr]; calc a + b = (a - 3 * (1 * b)) + 4 * b := by lib_int
        _ = _ := by rw [e1]; lib_int)
    | inr h1 =>
      rw [h1] at e1
      exact int_odd_ne_even r (3 * d + 2 - b) (by rw [← hr]; calc a + b = (a - 3 * (-1 * b)) - 2 * b := by lib_int
        _ = _ := by rw [e1]; lib_int)

/-- An odd integer is ±(2i + 1). -/
theorem i_of (x r : Int) (hr : x = 2 * r + 1) : ∃ i : Nat, 2 * Int.ofNat i + 1 = x ∨ 2 * Int.ofNat i + 1 = -x := by
  cases r with
  | ofNat t => exact ⟨t, Or.inl hr.symm⟩
  | negSucc t => exact ⟨t, Or.inr (by rw [hr]; show _ = -(2 * -(Int.ofNat t + 1) + 1); lib_int)⟩

theorem sg2_j (j : Int) : ∃ t, 6 * j + 1 - sg2 (Int.natAbs j) = 4 * t := by
  obtain ⟨t, ht⟩ := sg2_mod (Int.natAbs j)
  have e : sg2 (Int.natAbs j) = 4 * t + 1 - 2 * Int.ofNat (Int.natAbs j) := by
    calc _ = (sg2 (Int.natAbs j) - 1 + 2 * Int.ofNat (Int.natAbs j)) + 1 - 2 * Int.ofNat (Int.natAbs j) := by lib_int
      _ = _ := by rw [ht]
  rw [e]
  cases j with
  | ofNat k => exact ⟨2 * Int.ofNat k - t, by show 6 * Int.ofNat k + 1 - (4 * t + 1 - 2 * Int.ofNat k) = _; lib_int⟩
  | negSucc k => exact ⟨-Int.ofNat k - 1 - t, by show 6 * -(Int.ofNat k + 1) + 1 - (4 * t + 1 - 2 * (Int.ofNat k + 1)) = _; lib_int⟩

/-- **The weight of a representation**: 6j + 1 ≡ x (mod 4), 2i + 1 = ±x, x odd ⇒ (−1)^|j| (−1)^i (2i+1) = x. -/
theorem weight (j : Int) (i : Nat) (x r : Int) (hr : x = 2 * r + 1) (hx : ∃ t, 6 * j + 1 - x = 4 * t)
    (hi : 2 * Int.ofNat i + 1 = x ∨ 2 * Int.ofNat i + 1 = -x) :
    sg2 (Int.natAbs j) * (sg2 i * (2 * Int.ofNat i + 1)) = x := by
  obtain ⟨t1, h1⟩ := sg2_j j
  obtain ⟨t2, h2⟩ := sg2_odd i
  obtain ⟨t3, h3⟩ := hx
  -- s·w ≡ s ≡ 6j + 1 ≡ x (mod 4), and s·w = ±x
  have hmod : ∃ t, sg2 (Int.natAbs j) * (sg2 i * (2 * Int.ofNat i + 1)) - x = 4 * t := by
    have ew : sg2 i * (2 * Int.ofNat i + 1) = 4 * t2 + 1 := by calc _ = (sg2 i * (2 * Int.ofNat i + 1) - 1) + 1 := by lib_int
      _ = _ := by rw [h2]
    rw [ew]
    exact ⟨sg2 (Int.natAbs j) * t2 - t1 + t3, by
      calc sg2 (Int.natAbs j) * (4 * t2 + 1) - x = 4 * (sg2 (Int.natAbs j) * t2) - (6 * j + 1 - sg2 (Int.natAbs j)) + (6 * j + 1 - x) := by lib_int
        _ = _ := by rw [h1, h3]; lib_int⟩
  obtain ⟨t, ht⟩ := hmod
  have hpm : sg2 (Int.natAbs j) * (sg2 i * (2 * Int.ofNat i + 1)) = x ∨ sg2 (Int.natAbs j) * (sg2 i * (2 * Int.ofNat i + 1)) = -x := by
    rcases sg2_pm (Int.natAbs j) with ha | ha <;> rcases sg2_pm i with hb | hb <;> rcases hi with hc | hc <;>
      (rw [ha, hb, hc]; first | (left; lib_int) | (right; lib_int))
  cases hpm with
  | inl h => exact h
  | inr h =>
    exfalso
    rw [h] at ht
    -- −x − x = 4t ⇒ x = −2t, but x is odd
    have : 2 * x = 2 * (-2 * t) := by calc 2 * x = -(-x - x) := by lib_int
      _ = _ := by rw [ht]; lib_int
    exact int_odd_ne_even r (-t) (hr.symm.trans ((two_cancel _ _ this).trans (by lib_int)))

theorem natAbs_le6 (j : Int) : Int.natAbs j ≤ Int.natAbs (6 * j + 1) := by
  cases j with
  | ofNat k => exact Nat.le_trans (Nat.le_add_left k (5 * k)) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_succ (6 * k)))
  | negSucc k =>
    show k + 1 ≤ Int.natAbs (Int.negSucc (6 * k + 4))
    exact Nat.le_trans (Nat.le_add_left (k + 1) (5 * k + 4)) (Nat.le_of_eq (by show _ = 6 * k + 4 + 1; lib_nat))

end Hecke36

#print axioms Hecke36.odd_ab
#print axioms Hecke36.j_of
#print axioms Hecke36.i_of
#print axioms Hecke36.sg2_j
#print axioms Hecke36.weight
#print axioms Hecke36.natAbs_le6
