/-
  lang/All27wO — T47, cycle 826 (27a weight-one factor, counting, odd case): **each representation n = 4x² + 2xy + 7y²
  with y = 2e + 1, x = 3b − 5e is hit by exactly one (j, k) in the box**:
  Σ_(j ∈ zl N) Σ_(k ∈ zl N) [4x + y = −(2 + 3j + 9k) ∧ k − j = y] = 1 for N ≥ n
  (Bij27w: ex_odd, uniq, odd_rep; Bij27wB.box_bound; HeckeMult.count_zl). Which of (x, y), (−x, −y) has this shape: Bij27w.odd_sel.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.All27wE
import W1.lib.IntRing

namespace All27w

open DetChain YMChain FiniteRecChain HeckeMult

/-- the odd-case relation. -/
def RO (x y j k : Int) : Prop := 4 * x + y = -(2 + 3 * j + 9 * k) ∧ k - j = y

instance (x y j k : Int) : Decidable (RO x y j k) := by unfold RO; exact inferInstance

def rO (x y j k : Int) : Int := if RO x y j k then Z.one else Z.zero

theorem RO_uniq (x y j k j0 k0 : Int) (h : RO x y j k) (h0 : RO x y j0 k0) : j = j0 ∧ k = k0 := by
  apply Bij27w.uniq j k j0 k0
  · calc 3 * j + 9 * k = -(-(2 + 3 * j + 9 * k)) - 2 := by lib_int
      _ = -(4 * x + y) - 2 := by rw [h.1]
      _ = -(-(2 + 3 * j0 + 9 * k0)) - 2 := by rw [h0.1]
      _ = 3 * j0 + 9 * k0 := by lib_int
  · exact h.2.trans h0.2.symm

theorem rO_delta (x y j0 k0 : Int) (h0 : RO x y j0 k0) (j k : Int) : rO x y j k = Z.mul (delta Z j j0) (delta Z k k0) := by
  unfold rO
  by_cases hj : j = j0
  · by_cases hk : k = k0
    · rw [ite_pos' _ _ (show RO x y j k by rw [hj, hk]; exact h0)]
      unfold delta; rw [ite_pos' _ _ hj, ite_pos' _ _ hk]; rfl
    · rw [ite_neg' _ _ (fun hh => hk (RO_uniq x y j k j0 k0 hh h0).2)]
      unfold delta; rw [ite_neg' _ _ hk]; show (0 : Int) = _ * 0; lib_int
  · rw [ite_neg' _ _ (fun hh => hj (RO_uniq x y j k j0 k0 hh h0).1)]
    unfold delta; rw [ite_neg' _ _ hj]; show (0 : Int) = 0 * _; lib_int

/-- **exactly one (j, k) in the box for each odd representation of the selected shape.** -/
theorem count_odd (s N : Nat) (b e : Int)
    (h : 4 * ((3 * b - 5 * e) * (3 * b - 5 * e)) + 2 * ((3 * b - 5 * e) * (2 * e + 1)) + 7 * ((2 * e + 1) * (2 * e + 1)) = Int.ofNat (2 * s + 1))
    (hN : 2 * s + 1 ≤ N) :
    sumK Z (fun j => sumK Z (fun k => rO (3 * b - 5 * e) (2 * e + 1) j k) (zl N)) (zl N) = Z.one := by
  have h0 : RO (3 * b - 5 * e) (2 * e + 1) (-1 - b) (-b + 2 * e) := And.intro (Bij27w.ex_odd b e).2 (Bij27w.ex_odd b e).1
  have hexp : 1 + 3 * ((-1 - b) * (3 * (-1 - b) + 1)) + 9 * ((-b + 2 * e) * (3 * (-b + 2 * e) + 1)) = Int.ofNat (2 * s + 1) := by
    calc 1 + 3 * ((-1 - b) * (3 * (-1 - b) + 1)) + 9 * ((-b + 2 * e) * (3 * (-b + 2 * e) + 1))
        = 1 + 9 * ((-1 - b) * (-1 - b)) + 3 * (-1 - b) + 27 * ((-1 - b + 2 * e + 1) * (-1 - b + 2 * e + 1)) + 9 * (-1 - b + 2 * e + 1) := by lib_int
      _ = 4 * ((-3 - 3 * (-1 - b) - 5 * e) * (-3 - 3 * (-1 - b) - 5 * e)) + 2 * ((-3 - 3 * (-1 - b) - 5 * e) * (2 * e + 1))
            + 7 * ((2 * e + 1) * (2 * e + 1)) := Bij27w.odd_rep (-1 - b) e
      _ = 4 * ((3 * b - 5 * e) * (3 * b - 5 * e)) + 2 * ((3 * b - 5 * e) * (2 * e + 1)) + 7 * ((2 * e + 1) * (2 * e + 1)) := by
          rw [show -3 - 3 * (-1 - b) - 5 * e = 3 * b - 5 * e by lib_int]
      _ = Int.ofNat (2 * s + 1) := h
  obtain ⟨bj, bk⟩ := Bij27wB.box_bound (-1 - b) (-b + 2 * e) (2 * s + 1) hexp
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j (-1 - b)) (sumK Z (fun k => delta Z k (-b + 2 * e)) (zl N))) (fun j => by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun k => rO_delta _ _ _ _ h0 j k) _)]
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j (-1 - b)) Z.one) (fun j => by rw [count_zl Z (-b + 2 * e) N (Nat.le_trans bk hN)]),
    ← sumK_mul, count_zl Z (-1 - b) N (Nat.le_trans bj hN)]
  rfl

end All27w

#print axioms All27w.RO_uniq
#print axioms All27w.rO_delta
#print axioms All27w.count_odd
