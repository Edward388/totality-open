/-
  lang/Sq2Prim8 — T48/T50, cycle 630: **the primary class of the Hecke character of y² = x³ + 4x² + 2x (256a) in ℤ[√−2]**.
  The class of Sq2Unique (mod 4) is not stable under conjugation, so its theta series is not that of a curve over ℚ; mod 4√−2 the
  conjugation-stable complement of {±1} is
    H8 = {a ≡ 1, 3 (mod 8), b ≡ 0 (mod 4)} ∪ {a ≡ 5, 7 (mod 8), b ≢ 0 (mod 4)}       (α = a + b√−2)
  (numerically: π ∈ H8 of norm p gives 2a = a_p(256a) for all split p < 120, scratchpad gen8.py).
    noM, mod8_odd, mod4      residue helpers
    prim8_mul                H8 closed under products (64 cases, witnesses generated)
    prim8_cj                 H8 closed under conjugation
    normalize8               N(α) odd ⇒ ±α ∈ H8
    unit_one8                N(u) = 1, α, uα ∈ H8 ⇒ u = 1
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Sq2Unique

namespace Sq2Prim8

open FTAChain DetChain LibInt Sq2Euclid Sq2Unique

/-- (m + 1)x = c + 1 with 0 < c + 1 < m + 1 is impossible. -/
theorem noM (m : Nat) (x : Int) (c d : Nat) (h : Int.ofNat (m + 1) * x = Int.ofNat (c + 1)) (hd : c + 1 + d + 1 = m + 1) : False := by
  cases x with
  | ofNat n =>
    have h' : (m + 1) * n = c + 1 := Int.ofNat.inj h
    cases n with
    | zero => exact Nat.noConfusion ((Nat.mul_zero _).symm.trans h')
    | succ n =>
      have hle : c + 1 + (d + 1) ≤ c + 1 := by
        calc c + 1 + (d + 1) = m + 1 := by rw [← hd]; lib_nat
          _ ≤ (m + 1) + (m + 1) * n := Nat.le_add_right _ _
          _ = (m + 1) * (n + 1) := by lib_nat
          _ = c + 1 := h'
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) hle)
  | negSucc n => exact Int.noConfusion h

theorem mod8_odd (a b k : Int) (h : a * a + 2 * (b * b) = 2 * k + 1) : ∃ e, a = 8 * e + 1 ∨ a = 8 * e + 3 ∨ a = 8 * e + 5 ∨ a = 8 * e + 7 := by
  rcases GaussInt.int_even_odd a with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact (GaussInt.int_odd_ne_even k (2 * w * w + b * b) (by rw [← h, hw]; lib_int)).elim
  rcases GaussInt.int_even_odd w with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases GaussInt.int_even_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, Or.inl (by rw [hw, hu, hv]; lib_int)⟩
  · exact ⟨v, Or.inr (Or.inr (Or.inl (by rw [hw, hu, hv]; lib_int)))⟩
  · exact ⟨v, Or.inr (Or.inl (by rw [hw, hu, hv]; lib_int))⟩
  · exact ⟨v, Or.inr (Or.inr (Or.inr (by rw [hw, hu, hv]; lib_int)))⟩

theorem mod4 (b : Int) : ∃ f, b = 4 * f + 0 ∨ b = 4 * f + 1 ∨ b = 4 * f + 2 ∨ b = 4 * f + 3 := by
  rcases GaussInt.int_even_odd b with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rcases GaussInt.int_even_odd w with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact ⟨u, Or.inl (by rw [hw, hu]; lib_int)⟩
  · exact ⟨u, Or.inr (Or.inr (Or.inl (by rw [hw, hu]; lib_int)))⟩
  · exact ⟨u, Or.inr (Or.inl (by rw [hw, hu]; lib_int))⟩
  · exact ⟨u, Or.inr (Or.inr (Or.inr (by rw [hw, hu]; lib_int)))⟩

def Prim8 (z : Int × Int) : Prop := (∃ e f : Int, z.1 = 8 * e + 1 ∧ z.2 = 4 * f + 0) ∨ (∃ e f : Int, z.1 = 8 * e + 3 ∧ z.2 = 4 * f + 0) ∨ (∃ e f : Int, z.1 = 8 * e + 5 ∧ z.2 = 4 * f + 1) ∨ (∃ e f : Int, z.1 = 8 * e + 5 ∧ z.2 = 4 * f + 2) ∨ (∃ e f : Int, z.1 = 8 * e + 5 ∧ z.2 = 4 * f + 3) ∨ (∃ e f : Int, z.1 = 8 * e + 7 ∧ z.2 = 4 * f + 1) ∨ (∃ e f : Int, z.1 = 8 * e + 7 ∧ z.2 = 4 * f + 2) ∨ (∃ e f : Int, z.1 = 8 * e + 7 ∧ z.2 = 4 * f + 3)

theorem prim8_mul_0 (a b c d e f : Int) (ha : a = 8 * e + 1) (hb : b = 4 * f + 0) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inl ⟨e + (8) * e * e2 + e2 + (-4) * f * f2, (8) * e * f2 + (8) * e2 * f + f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inl ⟨(3) * e + (8) * e * e2 + e2 + (-4) * f * f2, (8) * e * f2 + (8) * e2 * f + (3) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩))
  · exact (Or.inr (Or.inr (Or.inl ⟨(5) * e + (8) * e * e2 + e2 + (-1) * f + (-4) * f * f2, (2) * e + (8) * e * f2 + (8) * e2 * f + (5) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(5) * e + (8) * e * e2 + e2 + (-2) * f + (-4) * f * f2, (4) * e + (8) * e * f2 + (8) * e2 * f + (5) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(5) * e + (8) * e * e2 + e2 + (-3) * f + (-4) * f * f2, (6) * e + (8) * e * f2 + (8) * e2 * f + (5) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(7) * e + (8) * e * e2 + e2 + (-1) * f + (-4) * f * f2, (2) * e + (8) * e * f2 + (8) * e2 * f + (7) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(7) * e + (8) * e * e2 + e2 + (-2) * f + (-4) * f * f2, (4) * e + (8) * e * f2 + (8) * e2 * f + (7) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(7) * e + (8) * e * e2 + e2 + (-3) * f + (-4) * f * f2, (6) * e + (8) * e * f2 + (8) * e2 * f + (7) * f + f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))))))

theorem prim8_mul_1 (a b c d e f : Int) (ha : a = 8 * e + 3) (hb : b = 4 * f + 0) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inl ⟨e + (8) * e * e2 + (3) * e2 + (-4) * f * f2, (8) * e * f2 + (8) * e2 * f + f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩))
  · exact (Or.inl ⟨(1) + (3) * e + (8) * e * e2 + (3) * e2 + (-4) * f * f2, (8) * e * f2 + (8) * e2 * f + (3) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(1) + (5) * e + (8) * e * e2 + (3) * e2 + (-1) * f + (-4) * f * f2, (2) * e + (8) * e * f2 + (8) * e2 * f + (5) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(1) + (5) * e + (8) * e * e2 + (3) * e2 + (-2) * f + (-4) * f * f2, (1) + (4) * e + (8) * e * f2 + (8) * e2 * f + (5) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(1) + (5) * e + (8) * e * e2 + (3) * e2 + (-3) * f + (-4) * f * f2, (2) + (6) * e + (8) * e * f2 + (8) * e2 * f + (5) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (7) * e + (8) * e * e2 + (3) * e2 + (-1) * f + (-4) * f * f2, (2) * e + (8) * e * f2 + (8) * e2 * f + (7) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (7) * e + (8) * e * e2 + (3) * e2 + (-2) * f + (-4) * f * f2, (1) + (4) * e + (8) * e * f2 + (8) * e2 * f + (7) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inl ⟨(2) + (7) * e + (8) * e * e2 + (3) * e2 + (-3) * f + (-4) * f * f2, (2) + (6) * e + (8) * e * f2 + (8) * e2 * f + (7) * f + (3) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))

theorem prim8_mul_2 (a b c d e f : Int) (ha : a = 8 * e + 5) (hb : b = 4 * f + 1) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inr (Or.inl ⟨e + (8) * e * e2 + (5) * e2 + (-4) * f * f2 + (-1) * f2, (8) * e * f2 + (2) * e2 + (8) * e2 * f + f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(1) + (3) * e + (8) * e * e2 + (5) * e2 + (-4) * f * f2 + (-1) * f2, (8) * e * f2 + (2) * e2 + (8) * e2 * f + (3) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (5) * e2 + (-1) * f + (-4) * f * f2 + (-1) * f2, (2) + (2) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (5) * e2 + (-2) * f + (-4) * f * f2 + (-1) * f2, (3) + (4) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))))
  · exact (Or.inr (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (5) * e2 + (-3) * f + (-4) * f * f2 + (-1) * f2, (5) + (6) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩))
  · exact (Or.inl ⟨(4) + (7) * e + (8) * e * e2 + (5) * e2 + (-1) * f + (-4) * f * f2 + (-1) * f2, (3) + (2) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (7) * e + (8) * e * e2 + (5) * e2 + (-2) * f + (-4) * f * f2 + (-1) * f2, (4) + (4) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (7) * e + (8) * e * e2 + (5) * e2 + (-3) * f + (-4) * f * f2 + (-1) * f2, (5) + (6) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩))))

theorem prim8_mul_3 (a b c d e f : Int) (ha : a = 8 * e + 5) (hb : b = 4 * f + 2) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨e + (8) * e * e2 + (5) * e2 + (-4) * f * f2 + (-2) * f2, (8) * e * f2 + (4) * e2 + (8) * e2 * f + f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(1) + (3) * e + (8) * e * e2 + (5) * e2 + (-4) * f * f2 + (-2) * f2, (1) + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (3) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (5) * e2 + (-1) * f + (-4) * f * f2 + (-2) * f2, (3) + (2) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))))
  · exact (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (5) * e2 + (-2) * f + (-4) * f * f2 + (-2) * f2, (5) + (4) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inr (Or.inl ⟨(1) + (5) * e + (8) * e * e2 + (5) * e2 + (-3) * f + (-4) * f * f2 + (-2) * f2, (6) + (6) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(3) + (7) * e + (8) * e * e2 + (5) * e2 + (-1) * f + (-4) * f * f2 + (-2) * f2, (4) + (2) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inl ⟨(3) + (7) * e + (8) * e * e2 + (5) * e2 + (-2) * f + (-4) * f * f2 + (-2) * f2, (6) + (4) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (7) * e + (8) * e * e2 + (5) * e2 + (-3) * f + (-4) * f * f2 + (-2) * f2, (7) + (6) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩))))))

theorem prim8_mul_4 (a b c d e f : Int) (ha : a = 8 * e + 5) (hb : b = 4 * f + 3) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e + (8) * e * e2 + (5) * e2 + (-4) * f * f2 + (-3) * f2, (8) * e * f2 + (6) * e2 + (8) * e2 * f + f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(1) + (3) * e + (8) * e * e2 + (5) * e2 + (-4) * f * f2 + (-3) * f2, (2) + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (3) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩))))))
  · exact (Or.inr (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (5) * e2 + (-1) * f + (-4) * f * f2 + (-3) * f2, (5) + (2) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩))
  · exact (Or.inr (Or.inr (Or.inl ⟨(1) + (5) * e + (8) * e * e2 + (5) * e2 + (-2) * f + (-4) * f * f2 + (-3) * f2, (6) + (4) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(5) * e + (8) * e * e2 + (5) * e2 + (-3) * f + (-4) * f * f2 + (-3) * f2, (7) + (6) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (5) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (7) * e + (8) * e * e2 + (5) * e2 + (-1) * f + (-4) * f * f2 + (-3) * f2, (6) + (2) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(2) + (7) * e + (8) * e * e2 + (5) * e2 + (-2) * f + (-4) * f * f2 + (-3) * f2, (7) + (4) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))))))
  · exact (Or.inl ⟨(2) + (7) * e + (8) * e * e2 + (5) * e2 + (-3) * f + (-4) * f * f2 + (-3) * f2, (9) + (6) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (7) * f + (5) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)

theorem prim8_mul_5 (a b c d e f : Int) (ha : a = 8 * e + 7) (hb : b = 4 * f + 1) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e + (8) * e * e2 + (7) * e2 + (-4) * f * f2 + (-1) * f2, (8) * e * f2 + (2) * e2 + (8) * e2 * f + f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (3) * e + (8) * e * e2 + (7) * e2 + (-4) * f * f2 + (-1) * f2, (8) * e * f2 + (2) * e2 + (8) * e2 * f + (3) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))))
  · exact (Or.inl ⟨(4) + (5) * e + (8) * e * e2 + (7) * e2 + (-1) * f + (-4) * f * f2 + (-1) * f2, (3) + (2) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(3) + (5) * e + (8) * e * e2 + (7) * e2 + (-2) * f + (-4) * f * f2 + (-1) * f2, (4) + (4) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (5) * e + (8) * e * e2 + (7) * e2 + (-3) * f + (-4) * f * f2 + (-1) * f2, (6) + (6) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(5) + (7) * e + (8) * e * e2 + (7) * e2 + (-1) * f + (-4) * f * f2 + (-1) * f2, (3) + (2) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inl ⟨(5) + (7) * e + (8) * e * e2 + (7) * e2 + (-2) * f + (-4) * f * f2 + (-1) * f2, (5) + (4) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))
  · exact (Or.inr (Or.inl ⟨(5) + (7) * e + (8) * e * e2 + (7) * e2 + (-3) * f + (-4) * f * f2 + (-1) * f2, (7) + (6) * e + (8) * e * f2 + (2) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩))

theorem prim8_mul_6 (a b c d e f : Int) (ha : a = 8 * e + 7) (hb : b = 4 * f + 2) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e + (8) * e * e2 + (7) * e2 + (-4) * f * f2 + (-2) * f2, (8) * e * f2 + (4) * e2 + (8) * e2 * f + f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (3) * e + (8) * e * e2 + (7) * e2 + (-4) * f * f2 + (-2) * f2, (1) + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (3) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (5) * e + (8) * e * e2 + (7) * e2 + (-1) * f + (-4) * f * f2 + (-2) * f2, (4) + (2) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩))))))
  · exact (Or.inr (Or.inl ⟨(3) + (5) * e + (8) * e * e2 + (7) * e2 + (-2) * f + (-4) * f * f2 + (-2) * f2, (6) + (4) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(2) + (5) * e + (8) * e * e2 + (7) * e2 + (-3) * f + (-4) * f * f2 + (-2) * f2, (7) + (6) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inl ⟨(5) + (7) * e + (8) * e * e2 + (7) * e2 + (-1) * f + (-4) * f * f2 + (-2) * f2, (5) + (2) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩)))
  · exact (Or.inl ⟨(5) + (7) * e + (8) * e * e2 + (7) * e2 + (-2) * f + (-4) * f * f2 + (-2) * f2, (7) + (4) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(4) + (7) * e + (8) * e * e2 + (7) * e2 + (-3) * f + (-4) * f * f2 + (-2) * f2, (8) + (6) * e + (8) * e * f2 + (4) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))))

theorem prim8_mul_7 (a b c d e f : Int) (ha : a = 8 * e + 7) (hb : b = 4 * f + 3) (hy : Prim8 (c, d)) : Prim8 ((Quad.quad LibInt.intR (-2)).mul (a, b) (c, d)) := by
  rcases hy with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e + (8) * e * e2 + (7) * e2 + (-4) * f * f2 + (-3) * f2, (8) * e * f2 + (6) * e2 + (8) * e2 * f + f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 1 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inl ⟨(2) + (3) * e + (8) * e * e2 + (7) * e2 + (-4) * f * f2 + (-3) * f2, (2) + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (3) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 3 from hc, show d = 4 * f2 + 0 from hd]; lib_int⟩)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (5) * e + (8) * e * e2 + (7) * e2 + (-1) * f + (-4) * f * f2 + (-3) * f2, (5) + (2) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (7) * e2 + (-2) * f + (-4) * f * f2 + (-3) * f2, (7) + (4) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩))))))
  · exact (Or.inl ⟨(2) + (5) * e + (8) * e * e2 + (7) * e2 + (-3) * f + (-4) * f * f2 + (-3) * f2, (9) + (6) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (5) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 5 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)
  · exact (Or.inr (Or.inl ⟨(5) + (7) * e + (8) * e * e2 + (7) * e2 + (-1) * f + (-4) * f * f2 + (-3) * f2, (7) + (2) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 1 from hd]; lib_int⟩))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(4) + (7) * e + (8) * e * e2 + (7) * e2 + (-2) * f + (-4) * f * f2 + (-3) * f2, (8) + (4) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 2 from hd]; lib_int⟩)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(3) + (7) * e + (8) * e * e2 + (7) * e2 + (-3) * f + (-4) * f * f2 + (-3) * f2, (10) + (6) * e + (8) * e * f2 + (6) * e2 + (8) * e2 * f + (7) * f + (7) * f2, by rw [Sq2Unique.mul1]; show a * c + -2 * (b * d) = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int, by rw [Sq2Unique.mul2]; show a * d + b * c = _; rw [ha, hb, show c = 8 * e2 + 7 from hc, show d = 4 * f2 + 3 from hd]; lib_int⟩)))))))

theorem prim8_mul (x y : Int × Int) (hx : Prim8 x) (hy : Prim8 y) : Prim8 ((Quad.quad LibInt.intR (-2)).mul x y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases hx with ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩
  · exact prim8_mul_0 a b c d e f ha hb hy
  · exact prim8_mul_1 a b c d e f ha hb hy
  · exact prim8_mul_2 a b c d e f ha hb hy
  · exact prim8_mul_3 a b c d e f ha hb hy
  · exact prim8_mul_4 a b c d e f ha hb hy
  · exact prim8_mul_5 a b c d e f ha hb hy
  · exact prim8_mul_6 a b c d e f ha hb hy
  · exact prim8_mul_7 a b c d e f ha hb hy

theorem prim8_cj (z : Int × Int) (hz : Prim8 z) : Prim8 (Sq2Euclid.cj z) := by
  obtain ⟨a, b⟩ := z
  rcases hz with ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩
  · exact (Or.inl ⟨e, (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 0 from hb]; lib_int⟩)
  · exact (Or.inr (Or.inl ⟨e, (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 0 from hb]; lib_int⟩))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (-1) + (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 1 from hb]; lib_int⟩)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (-1) + (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 2 from hb]; lib_int⟩))))
  · exact (Or.inr (Or.inr (Or.inl ⟨e, (-1) + (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 3 from hb]; lib_int⟩)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, (-1) + (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 1 from hb]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (-1) + (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 2 from hb]; lib_int⟩)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (-1) + (-1) * f, ha, by show -b = _; rw [show b = 4 * f + 3 from hb]; lib_int⟩))))))

theorem normalize8 (α : Int × Int) (k : Int) (h : en α = 2 * k + 1) : ∃ u, en u = 1 ∧ Prim8 ((Quad.quad LibInt.intR (-2)).mul u α) := by
  obtain ⟨a, b⟩ := α
  have h' : a * a + 2 * (b * b) = 2 * k + 1 := h
  obtain ⟨e, ha⟩ := mod8_odd a b k h'
  obtain ⟨f, hb⟩ := mod4 b
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inl ⟨e, f, ha, hb⟩)⟩
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(-1) + (-1) * e, (-1) + (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩)))))))
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(-1) + (-1) * e, (-1) + (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩)))))))
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(-1) + (-1) * e, (-1) + (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩))))))
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inl ⟨e, f, ha, hb⟩))⟩
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(-1) + (-1) * e, (-1) + (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩)))))
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(-1) + (-1) * e, (-1) + (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩))))
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inr (Or.inl ⟨(-1) + (-1) * e, (-1) + (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩)))
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inr (Or.inl ⟨(-1) + (-1) * e, (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩))
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inr (Or.inl ⟨e, f, ha, hb⟩)))⟩
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, ha, hb⟩))))⟩
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, ha, hb⟩)))))⟩
  · refine ⟨(-1, 0), rfl, ?_⟩; rw [Sq2Unique.neg_mul']; exact (Or.inl ⟨(-1) + (-1) * e, (-1) * f, by show -a = _; rw [ha]; lib_int, by show -b = _; rw [hb]; lib_int⟩)
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, ha, hb⟩))))))⟩
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, ha, hb⟩)))))))⟩
  · exact ⟨(Quad.quad LibInt.intR (-2)).one, rfl, by rw [(Quad.quad LibInt.intR (-2)).one_mul]; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, f, ha, hb⟩)))))))⟩

theorem unit_one8 (u α : Int × Int) (hu : en u = 1) (pα : Prim8 α) (pu : Prim8 ((Quad.quad LibInt.intR (-2)).mul u α)) : u = (Quad.quad LibInt.intR (-2)).one := by
  rcases Sq2Unique.unit_pm u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, Sq2Unique.neg_mul'] at pu
  obtain ⟨a, b⟩ := α
  rcases pα with ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ | ⟨e, f, ha, hb⟩ <;> rcases pu with ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩ | ⟨e2, f2, hc, hd⟩
  · exact noM 7 (e + e2 + -(-1)) 5 1 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 1) + (8 * e2 + 1) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 1 from ha, ← show -a = 8 * e2 + 1 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 3 3 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 1) + (8 * e2 + 3) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 1 from ha, ← show -a = 8 * e2 + 3 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 1) + (8 * e2 + 5) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 1 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 1) + (8 * e2 + 5) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 1 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 1) + (8 * e2 + 5) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 1 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 2 0 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 0) + (4 * f2 + 1) + 3 := by lib_int
        _ = b + -b + 3 := by rw [← show b = 4 * f + 0 from hb, ← show -b = 4 * f2 + 1 from hd]
        _ = 3 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 1 1 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 0) + (4 * f2 + 2) + 2 := by lib_int
        _ = b + -b + 2 := by rw [← show b = 4 * f + 0 from hb, ← show -b = 4 * f2 + 2 from hd]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 0 2 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 0) + (4 * f2 + 3) + 1 := by lib_int
        _ = b + -b + 1 := by rw [← show b = 4 * f + 0 from hb, ← show -b = 4 * f2 + 3 from hd]
        _ = 1 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 3 3 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 3) + (8 * e2 + 1) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 3 from ha, ← show -a = 8 * e2 + 1 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 3) + (8 * e2 + 3) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 3 from ha, ← show -a = 8 * e2 + 3 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 2 0 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 0) + (4 * f2 + 1) + 3 := by lib_int
        _ = b + -b + 3 := by rw [← show b = 4 * f + 0 from hb, ← show -b = 4 * f2 + 1 from hd]
        _ = 3 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 1 1 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 0) + (4 * f2 + 2) + 2 := by lib_int
        _ = b + -b + 2 := by rw [← show b = 4 * f + 0 from hb, ← show -b = 4 * f2 + 2 from hd]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 0 2 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 0) + (4 * f2 + 3) + 1 := by lib_int
        _ = b + -b + 1 := by rw [← show b = 4 * f + 0 from hb, ← show -b = 4 * f2 + 3 from hd]
        _ = 1 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 3) + (8 * e2 + 7) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 3 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 3) + (8 * e2 + 7) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 3 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 3) + (8 * e2 + 7) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 3 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 5) + (8 * e2 + 1) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 1 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 2 0 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 1) + (4 * f2 + 0) + 3 := by lib_int
        _ = b + -b + 3 := by rw [← show b = 4 * f + 1 from hb, ← show -b = 4 * f2 + 0 from hd]
        _ = 3 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 5) + (8 * e2 + 1) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 1 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 1 1 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 2) + (4 * f2 + 0) + 2 := by lib_int
        _ = b + -b + 2 := by rw [← show b = 4 * f + 2 from hb, ← show -b = 4 * f2 + 0 from hd]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-1)) 1 5 (by calc (8 : Int) * (e + e2 + -(-1)) = (8 * e + 5) + (8 * e2 + 1) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 1 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 0 2 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 3) + (4 * f2 + 0) + 1 := by lib_int
        _ = b + -b + 1 := by rw [← show b = 4 * f + 3 from hb, ← show -b = 4 * f2 + 0 from hd]
        _ = 1 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 5) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 5) + (8 * e2 + 7) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 5 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 2 0 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 1) + (4 * f2 + 0) + 3 := by lib_int
        _ = b + -b + 3 := by rw [← show b = 4 * f + 1 from hb, ← show -b = 4 * f2 + 0 from hd]
        _ = 3 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 3) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 3 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 1 1 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 2) + (4 * f2 + 0) + 2 := by lib_int
        _ = b + -b + 2 := by rw [← show b = 4 * f + 2 from hb, ← show -b = 4 * f2 + 0 from hd]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 3) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 3 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 3 (f + f2 + -(-1)) 0 2 (by calc (4 : Int) * (f + f2 + -(-1)) = (4 * f + 3) + (4 * f2 + 0) + 1 := by lib_int
        _ = b + -b + 1 := by rw [← show b = 4 * f + 3 from hb, ← show -b = 4 * f2 + 0 from hd]
        _ = 1 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 5 1 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 3) + 6 := by lib_int
        _ = a + -a + 6 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 3 from hc]
        _ = 6 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 3 3 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 5) + 4 := by lib_int
        _ = a + -a + 4 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 5 from hc]
        _ = 4 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl
  · exact noM 7 (e + e2 + -(-2)) 1 5 (by calc (8 : Int) * (e + e2 + -(-2)) = (8 * e + 7) + (8 * e2 + 7) + 2 := by lib_int
        _ = a + -a + 2 := by rw [← show a = 8 * e + 7 from ha, ← show -a = 8 * e2 + 7 from hc]
        _ = 2 := by lib_int) rfl

end Sq2Prim8

#print axioms Sq2Prim8.noM
#print axioms Sq2Prim8.mod8_odd
#print axioms Sq2Prim8.mod4
#print axioms Sq2Prim8.prim8_mul_0
#print axioms Sq2Prim8.prim8_mul_1
#print axioms Sq2Prim8.prim8_mul_2
#print axioms Sq2Prim8.prim8_mul_3
#print axioms Sq2Prim8.prim8_mul_4
#print axioms Sq2Prim8.prim8_mul_5
#print axioms Sq2Prim8.prim8_mul_6
#print axioms Sq2Prim8.prim8_mul_7
#print axioms Sq2Prim8.prim8_mul
#print axioms Sq2Prim8.prim8_cj
#print axioms Sq2Prim8.normalize8
#print axioms Sq2Prim8.unit_one8
