/-
  lang/QChar — T43, cycle 41: the quadratic character of 𝔽_p with integer values.

  p = 2m + 3 prime, ℤ/p = ring (2m + 2), χ(x) = 0, 1, −1 ∈ ℤ (x = 0, x^((p−1)/2) = 1, otherwise).
    chi_zero, chi_unit     χ(0) = 0;  x ≠ 0 ⇒ χ(x) = ±1 with χ(x) = 1 ⇔ x^((p−1)/2) = 1   (Euler.euler_pm)
    chi_mul                χ(xy) = χ(x) χ(y)
    chi_sq                 χ(y²) = 1 for y ≠ 0
    exists_nonres          some n has χ(n) = −1                                   (PowerSum.exists_nonroot)
    chi_sum                Σ_x χ(x) = 0                                           (reindex x ↦ n x)
  Integer-valued, so that character sums can be compared with integers (Jacobsthal sums, a_p = ±2u for y² = x³ − x).

  Lean 4 core only, proofs by hand (LibInt.intR, lib_int from lib_shared), no axioms.
-/
import W1.lang.Euler
import W1.lang.PowerSum
import W1.lib.IntRing

namespace QChar

open FTAChain ZMod YMChain FiniteRecChain
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def chi (x : Zp (2 * m + 1 + 1)) : Int :=
  if x = (ring (2 * m + 1 + 1)).zero then 0 else if Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one then 1 else -1

theorem chi_zero : chi m (ring (2 * m + 1 + 1)).zero = 0 := ite_pos' _ _ rfl

theorem chi_one_of (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (h : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one) :
    chi m x = 1 := by
  unfold chi; rw [ite_neg' _ _ hx, ite_pos' _ _ h]

theorem chi_neg_of (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (h : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) ≠ (ring (2 * m + 1 + 1)).one) :
    chi m x = -1 := by
  unfold chi; rw [ite_neg' _ _ hx, ite_neg' _ _ h]

theorem ne_pm : (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).one :=
  TwoPower.neg_one_ne_one (2 * m + 1) (Nat.le_add_left 1 _)

theorem chi_mul (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (x y : Zp (2 * m + 1 + 1)) : chi m ((ring (2 * m + 1 + 1)).mul x y) = chi m x * chi m y := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, DetChain.zero_mul', chi_zero]; lib_int
  by_cases hy : y = (ring (2 * m + 1 + 1)).zero
  · rw [hy, DetChain.mul_zero, chi_zero]; lib_int
  have hxy : (ring (2 * m + 1 + 1)).mul x y ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    cases nozd (2 * m + 1) hpr _ _ e with
    | inl h => exact hx h
    | inr h => exact hy h
  have hp : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).mul x y) (m + 1) = (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) y (m + 1)) :=
    Euler.legendre_mul m x y
  cases Euler.euler_pm m hpr x hx with
  | inl ex =>
    cases Euler.euler_pm m hpr y hy with
    | inl ey =>
      rw [chi_one_of m x hx ex, chi_one_of m y hy ey, chi_one_of m _ hxy (by rw [hp, ex, ey, (ring (2 * m + 1 + 1)).one_mul])]; rfl
    | inr ey =>
      have ey' : Frobenius.pw (ring (2 * m + 1 + 1)) y (m + 1) ≠ (ring (2 * m + 1 + 1)).one := fun e => ne_pm m (ey.symm.trans e)
      rw [chi_one_of m x hx ex, chi_neg_of m y hy ey', chi_neg_of m _ hxy (by rw [hp, ex, ey, (ring (2 * m + 1 + 1)).one_mul]; exact ne_pm m)]; rfl
  | inr ex =>
    have ex' : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) ≠ (ring (2 * m + 1 + 1)).one := fun e => ne_pm m (ex.symm.trans e)
    cases Euler.euler_pm m hpr y hy with
    | inl ey =>
      rw [chi_neg_of m x hx ex', chi_one_of m y hy ey,
        chi_neg_of m _ hxy (by rw [hp, ex, ey, (ring (2 * m + 1 + 1)).mul_comm, (ring (2 * m + 1 + 1)).one_mul]; exact ne_pm m)]; rfl
    | inr ey =>
      have ey' : Frobenius.pw (ring (2 * m + 1 + 1)) y (m + 1) ≠ (ring (2 * m + 1 + 1)).one := fun e => ne_pm m (ey.symm.trans e)
      rw [chi_neg_of m x hx ex', chi_neg_of m y hy ey',
        chi_one_of m _ hxy (by rw [hp, ex, ey]; exact TwoPower.negone_sq' (2 * m + 1))]; rfl

theorem chi_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (y : Zp (2 * m + 1 + 1))
    (hy : y ≠ (ring (2 * m + 1 + 1)).zero) : chi m ((ring (2 * m + 1 + 1)).mul y y) = 1 := by
  have hyy : (ring (2 * m + 1 + 1)).mul y y ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    cases nozd (2 * m + 1) hpr _ _ e with
    | inl h => exact hy h
    | inr h => exact hy h
  exact chi_one_of m _ hyy (Euler.euler_square m hpr y hy)

theorem exists_nonres (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    ∃ n : Zp (2 * m + 1 + 1), n ≠ (ring (2 * m + 1 + 1)).zero ∧ chi m n = -1 :=
  match PowerSum.exists_nonroot (2 * m + 1) hpr m (by rw [Nat.two_mul]; exact Nat.succ_le_succ (Nat.le_add_left m m)) with
  | ⟨n, hn0, hn⟩ => ⟨n, hn0, chi_neg_of m n hn0 hn⟩

theorem int_two_zero (S : Int) (h : S + S = 0) : S = 0 := by
  have e : (2 : Int) * S = 0 := by rw [← h]; lib_int
  cases LibInt.int_noZD _ _ e with
  | inl h2 =>
    have h2' : Int.ofNat 2 = Int.ofNat 0 := h2
    exact absurd (Int.ofNat.inj h2') (fun h => Nat.noConfusion h)
  | inr h' => exact h'

/-- **Σ_x χ(x) = 0.** -/
theorem chi_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (chi m) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = 0 := by
  match exists_nonres m hpr with
  | ⟨n, hn0, hn⟩ =>
    have hre := reindex LibInt.intR _ (CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR) ((ring (2 * m + 1 + 1)).mul n)
      ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) n (2 * m + 1)))
      (fun x => by rw [← (ring (2 * m + 1 + 1)).mul_assoc, inv_exists (2 * m + 1) hpr n hn0, (ring (2 * m + 1 + 1)).one_mul])
      (fun y => by rw [← (ring (2 * m + 1 + 1)).mul_assoc, (ring (2 * m + 1 + 1)).mul_comm n, inv_exists (2 * m + 1) hpr n hn0, (ring (2 * m + 1 + 1)).one_mul]) (chi m)
    have e : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul n x)) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))
        = LibInt.intR.mul (-1) (sumK LibInt.intR (chi m) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))) := by
      rw [mul_sumK]
      exact sumK_ext LibInt.intR _ _ (fun x => by rw [chi_mul m hpr, hn]; rfl) _
    rw [e] at hre
    apply int_two_zero
    have : LibInt.intR.mul (-1) (sumK LibInt.intR (chi m) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)))
        + sumK LibInt.intR (chi m) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))
        = 0 := by
      show -1 * sumK LibInt.intR (chi m) _ + sumK LibInt.intR (chi m) _ = 0
      lib_int
    rw [hre] at this
    exact this

end QChar

#print axioms QChar.chi_zero
#print axioms QChar.chi_one_of
#print axioms QChar.chi_neg_of
#print axioms QChar.ne_pm
#print axioms QChar.chi_mul
#print axioms QChar.chi_sq
#print axioms QChar.exists_nonres
#print axioms QChar.int_two_zero
#print axioms QChar.chi_sum
