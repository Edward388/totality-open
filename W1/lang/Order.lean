/-
  lang/Order — T43, cycle 14: orders of units, in any commutative ring with decidable equality.

  For x with x^n = 1 (n ≥ 1):
    exp_sub       x^a = 1 and x^(a + b) = 1  ⇒  x^b = 1
    pw_qe         x^e = 1  ⇒  x^(q e + r) = x^r;   divmod: f = q (d+1) + r, r ≤ d (no %)
    ord_exists    there is a least d ≥ 1 with x^d = 1 (bounded search up to n)
    ord_dvd       x^f = 1  ⇒  d | f
  Next cycle: a prime p ≠ q dividing 1 + a + … + a^(q−1) has ord(a) = q, so q | p − 1.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.TwoPower

namespace Order

open FTAChain TwoPower

variable {R : Type} (K : DetChain.CRing R)

theorem exp_sub (x : R) (a b : Nat)
    (ha : Frobenius.pw K x a = K.one) (hab : Frobenius.pw K x (a + b) = K.one) : Frobenius.pw K x b = K.one := by
  have hadd : Frobenius.pw K x (a + b) = K.mul (Frobenius.pw K x a) (Frobenius.pw K x b) :=
    LinkIntegralZN.pw_add K x a b
  rw [hadd, ha, K.one_mul] at hab
  exact hab

/-- If `x^e = 1` then `x^(q e + r) = x^r`. -/
theorem pw_qe (x : R) (e r : Nat) (he : Frobenius.pw K x e = K.one) :
    ∀ q, Frobenius.pw K x (q * e + r) = Frobenius.pw K x r
  | 0 => by rw [nzero_mul, Nat.zero_add]
  | q + 1 => by
    rw [nsucc_mul, nadd_assoc, Nat.add_comm e r, ← nadd_assoc]
    show LinkIntegralZN.pw K x (q * e + r + e) = _
    rw [LinkIntegralZN.pw_add K x (q * e + r) e]
    show K.mul (Frobenius.pw K x (q * e + r)) (Frobenius.pw K x e) = _
    rw [he, pw_qe x e r he q, K.mul_comm, K.one_mul]

/-- Division with remainder by `d + 1`, without `%`: `f = q (d+1) + r`, `r ≤ d`. -/
theorem divmod (d : Nat) : ∀ f, ∃ q r, f = q * (d + 1) + r ∧ r < d + 1
  | 0 => ⟨0, 0, by rw [nzero_mul], Nat.zero_lt_succ d⟩
  | f + 1 => by
    obtain ⟨q, r, hf, hr⟩ := divmod d f
    cases Nat.lt_or_ge (r + 1) (d + 1) with
    | inl h => exact ⟨q, r + 1, by rw [hf]; rfl, h⟩
    | inr h =>
      -- r + 1 = d + 1
      have hr' : r = d := Nat.le_antisymm (Nat.le_of_lt_succ hr) (Nat.le_of_succ_le_succ h)
      refine ⟨q + 1, 0, ?_, Nat.zero_lt_succ d⟩
      rw [hf, hr', nsucc_mul]
      rfl

/-- **Orders divide exponents.** If `d + 1` is the least positive exponent with `x^(d+1) = 1`, every `f`
    with `x^f = 1` is a multiple of `d + 1`. -/
theorem ord_dvd (x : R) (d : Nat) (hd : Frobenius.pw K x (d + 1) = K.one)
    (hmin : ∀ r, 0 < r → r < d + 1 → Frobenius.pw K x r ≠ K.one) (f : Nat) (hf : Frobenius.pw K x f = K.one) :
    Dv (d + 1) f := by
  obtain ⟨q, r, hqr, hr⟩ := divmod d f
  have hxr : Frobenius.pw K x r = K.one := by
    rw [← pw_qe K x (d + 1) r hd q, ← hqr]; exact hf
  cases r with
  | zero => exact ⟨q, by rw [hqr]; rfl⟩
  | succ r => exact absurd hxr (hmin (r + 1) (Nat.zero_lt_succ r) hr)

/-- **The order exists**: a least positive exponent below any given `n + 1` with `x^(n+1) = 1`. -/
theorem ord_exists [DecidableEq R] (x : R) (n : Nat) (hn : Frobenius.pw K x (n + 1) = K.one) :
    ∃ d, Frobenius.pw K x (d + 1) = K.one ∧ ∀ r, 0 < r → r < d + 1 → Frobenius.pw K x r ≠ K.one := by
  -- search the least d ≤ n
  have search : ∀ m, (∃ d, d < m ∧ Frobenius.pw K x (d + 1) = K.one ∧ ∀ r, 0 < r → r < d + 1 → Frobenius.pw K x r ≠ K.one) ∨
      (∀ r, 0 < r → r < m + 1 → Frobenius.pw K x r ≠ K.one) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun r h0 h1 => absurd h0 (by rw [Nat.le_zero.mp (Nat.le_of_lt_succ h1)]; exact Nat.lt_irrefl 0))
    | succ m ih =>
      cases ih with
      | inl h => obtain ⟨d, hd, h2⟩ := h; exact Or.inl ⟨d, Nat.lt_succ_of_lt hd, h2⟩
      | inr h =>
        by_cases hm : Frobenius.pw K x (m + 1) = K.one
        · exact Or.inl ⟨m, Nat.lt_succ_self m, hm, h⟩
        · refine Or.inr (fun r h0 h1 => ?_)
          cases Nat.lt_or_ge r (m + 1) with
          | inl hlt => exact h r h0 hlt
          | inr hge =>
            have : r = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h1) hge
            rw [this]; exact hm
  cases search (n + 1) with
  | inl h => obtain ⟨d, _, h2⟩ := h; exact ⟨d, h2⟩
  | inr h => exact absurd hn (h (n + 1) (Nat.zero_lt_succ n) (Nat.lt_succ_self (n + 1)))

end Order

#print axioms Order.exp_sub
#print axioms Order.pw_qe
#print axioms Order.divmod
#print axioms Order.ord_dvd
#print axioms Order.ord_exists
