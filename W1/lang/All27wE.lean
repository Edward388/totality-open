/-
  lang/All27wE — T47, cycle 826 (27a weight-one factor, counting, even case): **each representation n = x² + 27y²
  (n odd, x ≡ 1 mod 3) is hit by exactly one (j, k) in the box**: Σ_(j ∈ zl N) Σ_(k ∈ zl N) [2 + 3j + 9k = 2x ∧ k − j = 2y] = 1
  for N ≥ n (Bij27w: odd27, ex_even, uniq, even_rep; Bij27wB.box_bound; HeckeMult.count_zl) — the Bij36.count_R step.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Bij27w
import W1.lang.Bij27wB
import W1.lib.IntRing

namespace All27w

open DetChain YMChain FiniteRecChain HeckeMult

abbrev Z := LibInt.intR

/-- the even-case relation between (j, k) and (x, y). -/
def RE (x y j k : Int) : Prop := 2 + 3 * j + 9 * k = 2 * x ∧ k - j = 2 * y

instance (x y j k : Int) : Decidable (RE x y j k) := by unfold RE; exact inferInstance

def rE (x y j k : Int) : Int := if RE x y j k then Z.one else Z.zero

/-- two solutions of the even relation coincide. -/
theorem RE_uniq (x y j k j0 k0 : Int) (h : RE x y j k) (h0 : RE x y j0 k0) : j = j0 ∧ k = k0 := by
  apply Bij27w.uniq j k j0 k0
  · calc 3 * j + 9 * k = (2 + 3 * j + 9 * k) - 2 := by lib_int
      _ = 2 * x - 2 := by rw [h.1]
      _ = (2 + 3 * j0 + 9 * k0) - 2 := by rw [h0.1]
      _ = 3 * j0 + 9 * k0 := by lib_int
  · exact h.2.trans h0.2.symm

/-- the indicator is δ(j, j0)·δ(k, k0) once (j0, k0) is a solution. -/
theorem rE_delta (x y j0 k0 : Int) (h0 : RE x y j0 k0) (j k : Int) : rE x y j k = Z.mul (delta Z j j0) (delta Z k k0) := by
  unfold rE
  by_cases hj : j = j0
  · by_cases hk : k = k0
    · rw [ite_pos' _ _ (show RE x y j k by rw [hj, hk]; exact h0)]
      unfold delta; rw [ite_pos' _ _ hj, ite_pos' _ _ hk]; rfl
    · rw [ite_neg' _ _ (fun hh => hk (RE_uniq x y j k j0 k0 hh h0).2)]
      unfold delta; rw [ite_neg' _ _ hk]; show (0 : Int) = _ * 0; lib_int
  · rw [ite_neg' _ _ (fun hh => hj (RE_uniq x y j k j0 k0 hh h0).1)]
    unfold delta; rw [ite_neg' _ _ hj]; show (0 : Int) = 0 * _; lib_int

/-- **exactly one (j, k) in the box for each even representation.** -/
theorem count_even (s N : Nat) (a y : Int) (h : (3 * a + 1) * (3 * a + 1) + 27 * (y * y) = Int.ofNat (2 * s + 1))
    (hN : 2 * s + 1 ≤ N) :
    sumK Z (fun j => sumK Z (fun k => rE (3 * a + 1) y j k) (zl N)) (zl N) = Z.one := by
  obtain ⟨r, hr⟩ := Bij27w.odd27 s (3 * a + 1) y h
  have hd : a + y = 2 * (r - a) := by
    calc a + y = (3 * a + 1 + y) - 1 - 2 * a := by lib_int
      _ = (2 * r + 1) - 1 - 2 * a := by rw [hr]
      _ = 2 * (r - a) := by lib_int
  have h0 : RE (3 * a + 1) y (r - a - 2 * y) (r - a) := Bij27w.ex_even a y (r - a) hd
  have hx : 1 + 6 * (r - a - 2 * y) + 9 * y = 3 * a + 1 := by
    calc 1 + 6 * (r - a - 2 * y) + 9 * y = 1 + 3 * (2 * (r - a)) - 3 * y := by lib_int
      _ = 1 + 3 * (a + y) - 3 * y := by rw [← hd]
      _ = 3 * a + 1 := by lib_int
  have hexp : 1 + 3 * ((r - a - 2 * y) * (3 * (r - a - 2 * y) + 1)) + 9 * ((r - a) * (3 * (r - a) + 1)) = Int.ofNat (2 * s + 1) := by
    calc 1 + 3 * ((r - a - 2 * y) * (3 * (r - a - 2 * y) + 1)) + 9 * ((r - a) * (3 * (r - a) + 1))
        = 1 + 9 * ((r - a - 2 * y) * (r - a - 2 * y)) + 3 * (r - a - 2 * y)
            + 27 * (((r - a - 2 * y) + 2 * y) * ((r - a - 2 * y) + 2 * y)) + 9 * ((r - a - 2 * y) + 2 * y) := by lib_int
      _ = (1 + 6 * (r - a - 2 * y) + 9 * y) * (1 + 6 * (r - a - 2 * y) + 9 * y) + 27 * (y * y) := Bij27w.even_rep (r - a - 2 * y) y
      _ = (3 * a + 1) * (3 * a + 1) + 27 * (y * y) := by rw [hx]
      _ = Int.ofNat (2 * s + 1) := h
  obtain ⟨bj, bk⟩ := Bij27wB.box_bound (r - a - 2 * y) (r - a) (2 * s + 1) hexp
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j (r - a - 2 * y)) (sumK Z (fun k => delta Z k (r - a)) (zl N))) (fun j => by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun k => rE_delta _ _ _ _ h0 j k) _)]
  rw [sumK_ext Z _ (fun j => Z.mul (delta Z j (r - a - 2 * y)) Z.one) (fun j => by rw [count_zl Z (r - a) N (Nat.le_trans bk hN)]),
    ← sumK_mul, count_zl Z (r - a - 2 * y) N (Nat.le_trans bj hN)]
  rfl

end All27w

#print axioms All27w.RE_uniq
#print axioms All27w.rE_delta
#print axioms All27w.count_even
