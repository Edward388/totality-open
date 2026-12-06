/-
  lang/TwoSupp — T43, cycle 31 (GL1 for ℚ(√2)): 2 is a square mod p ⇔ p ≡ ±1 (mod 8).

  p = h + h + 1 prime. By Gauss's lemma (QRChain.gauss_lemma) 2 is a square iff μ(h, 2) is even, where μ counts
  k ∈ [1, h] with 2k > h. Writing h = n + (n + r), r ∈ {0, 1}:
    lk_two         for k ≤ h:  lk h 2 k = [2k > h]
    sum_low, sum_high, mu_two    μ(h, 2) = n + r
    two_sq_iff     2 is a square mod p ⇔ n + r is even
    two_8m1, two_8m3, two_8m5, two_8m7   p = 8m+1, 8m+7: square;  p = 8m+3, 8m+5: not a square
  So the Frobenius of p in ℚ(√2)/ℚ is the Dirichlet character χ₈ of conductor 8 — GL1 reciprocity for ℚ(√2),
  the real subfield of ℚ(ζ₈) (CycloPow at ℓ^e = 8).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.QRChain

namespace TwoSupp

open FTAChain QRChain

theorem lk_two (h k : Nat) (hk : k ≤ h) : lk h 2 k = (if 2 * k ≤ h then 0 else 1) := by
  have hr : rk h 2 k = 2 * k := by
    show rem (h + h + 1) (2 * k) = 2 * k
    apply rem_of_lt (h + h) (2 * k)
    rw [Nat.two_mul]
    exact Nat.lt_succ_of_le (Nat.add_le_add hk hk)
  show (if rk h 2 k ≤ h then 0 else 1) = _
  rw [hr]

theorem sum_low (h : Nat) : ∀ j, 2 * j ≤ h → sum1 j (lk h 2) = 0
  | 0, _ => rfl
  | j + 1, hj => by
    show sum1 j (lk h 2) + lk h 2 (j + 1) = 0
    have hj' : 2 * j ≤ h := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ j)) hj
    have hk : j + 1 ≤ h := Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_left (j + 1) (j + 1)) hj
    rw [sum_low h j hj', lk_two h (j + 1) hk, ite_pos' _ _ hj]
where
  ite_pos' {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : c) : @ite α c d a b = a := by
    cases d with
    | isTrue _ => rfl
    | isFalse hn => exact absurd h hn

theorem ite_neg'' {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : ¬ c) : @ite α c d a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

theorem sum_high (h n : Nat) (h0 : sum1 n (lk h 2) = 0) (hn : h < 2 * (n + 1)) :
    ∀ i, n + i ≤ h → sum1 (n + i) (lk h 2) = i
  | 0, _ => h0
  | i + 1, hi => by
    show sum1 (n + i) (lk h 2) + lk h 2 (n + i + 1) = i + 1
    rw [sum_high h n h0 hn i (Nat.le_of_succ_le hi), lk_two h (n + i + 1) hi]
    have hlt : ¬ 2 * (n + i + 1) ≤ h := fun hle =>
      Nat.lt_irrefl h (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.mul_le_mul_left 2
        (Nat.succ_le_succ (Nat.le_add_right n i))) hle))
    rw [ite_neg'' _ _ hlt]

/-- `μ(n + (n + r), 2) = n + r` for `r ≤ 1`. -/
theorem mu_two (n r : Nat) (hr : r ≤ 1) : mu (n + (n + r)) 2 = n + r := by
  have h2n : 2 * n ≤ n + (n + r) := by rw [Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_add_right n r) n
  have h0 := sum_low (n + (n + r)) n h2n
  have hn : n + (n + r) < 2 * (n + 1) := by
    show n + (n + r) < 2 * n + 2
    rw [Nat.two_mul, Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.add_le_add_left hr n)) n
  exact sum_high (n + (n + r)) n h0 hn (n + r) (Nat.le_refl _)

theorem not_dv_two (h : Nat) (h1 : 1 ≤ h) : ¬ Dv (h + h + 1) 2 := fun ⟨q, e⟩ => by
  cases q with
  | zero => exact Nat.noConfusion (e.trans (Nat.zero_mul _))
  | succ q =>
    have a : h + h + 1 ≤ 2 := by rw [e, Nat.succ_mul]; exact Nat.le_add_left _ _
    have b : 1 + 1 + 1 ≤ h + h + 1 := Nat.succ_le_succ (Nat.add_le_add h1 h1)
    exact Nat.not_succ_le_self 2 (Nat.le_trans b a)

/-- **2 is a square mod p ⇔ n + r is even** (p = 2(n + (n + r)) + 1). -/
theorem two_sq_iff (n r : Nat) (hr : r ≤ 1) (h1 : 1 ≤ n + (n + r)) (hp : Pr (n + (n + r) + (n + (n + r)) + 1)) :
    (∃ x, rem (n + (n + r) + (n + (n + r)) + 1) (x * x) = rem (n + (n + r) + (n + (n + r)) + 1) 2)
      ↔ par (n + r) = false := by
  have g := gauss_lemma (n + (n + r)) 2 hp (not_dv_two _ h1)
  have e := mu_two n r hr
  exact ⟨fun hx => e ▸ g.mp hx, fun hpar => g.mpr (e.symm ▸ hpar)⟩

theorem par_mm (m : Nat) : par (m + m) = false := par_double m

theorem par_mm1 (m : Nat) : par (m + m + 1) = true := by
  show (!par (m + m)) = true
  rw [par_double]
  rfl

/-- p = 8m + 9 (≡ 1 mod 8): 2 is a square. -/
theorem two_8m1 (m : Nat) (hp : Pr ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0) + ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0)) + 1)) :
    ∃ x, rem ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0) + ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0)) + 1) (x * x)
      = rem ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0) + ((m + 1 + (m + 1)) + ((m + 1 + (m + 1)) + 0)) + 1) 2 :=
  (two_sq_iff (m + 1 + (m + 1)) 0 (Nat.zero_le 1) (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.succ_le_succ (Nat.zero_le m)))) hp).mpr
    (par_mm (m + 1))

/-- p = 8m + 3: 2 is not a square. -/
theorem two_8m3 (m : Nat) (hp : Pr ((m + m) + ((m + m) + 1) + ((m + m) + ((m + m) + 1)) + 1)) :
    ¬ ∃ x, rem ((m + m) + ((m + m) + 1) + ((m + m) + ((m + m) + 1)) + 1) (x * x)
      = rem ((m + m) + ((m + m) + 1) + ((m + m) + ((m + m) + 1)) + 1) 2 := fun hx => by
  have := (two_sq_iff (m + m) 1 (Nat.le_refl 1) (Nat.le_add_left 1 _) hp).mp hx
  rw [par_mm1] at this
  exact Bool.noConfusion this

/-- p = 8m + 5: 2 is not a square. -/
theorem two_8m5 (m : Nat) (hp : Pr ((m + m + 1) + ((m + m + 1) + 0) + ((m + m + 1) + ((m + m + 1) + 0)) + 1)) :
    ¬ ∃ x, rem ((m + m + 1) + ((m + m + 1) + 0) + ((m + m + 1) + ((m + m + 1) + 0)) + 1) (x * x)
      = rem ((m + m + 1) + ((m + m + 1) + 0) + ((m + m + 1) + ((m + m + 1) + 0)) + 1) 2 := fun hx => by
  have := (two_sq_iff (m + m + 1) 0 (Nat.zero_le 1) (Nat.le_add_right_of_le (Nat.le_add_left 1 _)) hp).mp hx
  rw [show m + m + 1 + 0 = m + m + 1 from rfl, par_mm1] at this
  exact Bool.noConfusion this

/-- p = 8m + 7: 2 is a square. -/
theorem two_8m7 (m : Nat) (hp : Pr ((m + m + 1) + ((m + m + 1) + 1) + ((m + m + 1) + ((m + m + 1) + 1)) + 1)) :
    ∃ x, rem ((m + m + 1) + ((m + m + 1) + 1) + ((m + m + 1) + ((m + m + 1) + 1)) + 1) (x * x)
      = rem ((m + m + 1) + ((m + m + 1) + 1) + ((m + m + 1) + ((m + m + 1) + 1)) + 1) 2 :=
  (two_sq_iff (m + m + 1) 1 (Nat.le_refl 1) (Nat.le_add_right_of_le (Nat.le_add_left 1 _)) hp).mpr (by
    show (!(!par (m + m))) = false
    rw [par_mm]
    rfl)

end TwoSupp

#print axioms TwoSupp.lk_two
#print axioms TwoSupp.sum_low
#print axioms TwoSupp.ite_neg''
#print axioms TwoSupp.sum_high
#print axioms TwoSupp.mu_two
#print axioms TwoSupp.not_dv_two
#print axioms TwoSupp.two_sq_iff
#print axioms TwoSupp.par_mm
#print axioms TwoSupp.par_mm1
#print axioms TwoSupp.two_8m1
#print axioms TwoSupp.two_8m3
#print axioms TwoSupp.two_8m5
#print axioms TwoSupp.two_8m7
