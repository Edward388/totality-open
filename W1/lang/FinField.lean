/-
  lang/FinField — T43, cycle 65: an interface for finite fields of odd order and their integer-valued quadratic character.

  FF R bundles a commutative ring K on R with a complete list of its q = 2h + 1 elements and the facts used by character
  sums: no zero divisors, inverses, Euler's criterion (x^h = ±1, squares give 1, x^h = 1 ⇒ square), a non-residue,
  −1 ≠ 1. 𝔽_p (lang/ZMod, Euler, EulerHard) and 𝔽_{p²} (lang/QuadFrob) are instances (next cycles).
    chi                 χ(x) ∈ {0, ±1}
    chi_mul, chi_sq     χ(xy) = χ(x)χ(y), χ(y²) = 1 (y ≠ 0)
    chi_sum             Σ_x χ(x) = 0
  The aim: the Jacobsthal chain over any finite field, then the base change of the CM form of y² = x³ − x to ℚ(i) at the
  inert primes (point counts over 𝔽_{p²}) — GL2 over the CM field ℚ(i).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.QChar
import W1.lang.JacobMoment
import W1.lang.EulerHard
import W1.lib.Semi

namespace FinField

open YMChain FiniteRecChain

structure FF (R : Type) [DecidableEq R] where
  K : DetChain.CRing R
  els : List R
  comp : Complete LibInt.intR els
  h : Nat
  card : sumK LibInt.intR (fun _ => (1 : Int)) els = Int.ofNat (2 * h + 1)
  nozd : DetChain.NoZD K
  inv : ∀ x, x ≠ K.zero → ∃ y, K.mul x y = K.one
  euler_pm : ∀ x, x ≠ K.zero → Frobenius.pw K x h = K.one ∨ Frobenius.pw K x h = K.neg K.one
  euler_sq : ∀ y, y ≠ K.zero → Frobenius.pw K (K.mul y y) h = K.one
  euler_hard : ∀ x, Frobenius.pw K x h = K.one → ∃ y, K.mul y y = x
  ne_pm : K.neg K.one ≠ K.one
  nonres : ∃ n, n ≠ K.zero ∧ Frobenius.pw K n h ≠ K.one
  iv : R → R
  iv_mul : ∀ x, x ≠ K.zero → K.mul (iv x) x = K.one
  iv_zero : iv K.zero = K.zero
  iv_hom : ∀ x y, iv (K.mul x y) = K.mul (iv x) (iv y)

variable {R : Type} [DecidableEq R] (F : FF R)

def chi (x : R) : Int := if x = F.K.zero then 0 else if Frobenius.pw F.K x F.h = F.K.one then 1 else -1

theorem chi_zero : chi F F.K.zero = 0 := ite_pos' _ _ rfl

theorem chi_one_of (x : R) (hx : x ≠ F.K.zero) (h : Frobenius.pw F.K x F.h = F.K.one) : chi F x = 1 := by
  unfold chi; rw [ite_neg' _ _ hx, ite_pos' _ _ h]

theorem chi_neg_of (x : R) (hx : x ≠ F.K.zero) (h : Frobenius.pw F.K x F.h ≠ F.K.one) : chi F x = -1 := by
  unfold chi; rw [ite_neg' _ _ hx, ite_neg' _ _ h]

theorem chi_mul (x y : R) : chi F (F.K.mul x y) = chi F x * chi F y := by
  by_cases hx : x = F.K.zero
  · rw [hx, DetChain.zero_mul', chi_zero]; lib_int
  by_cases hy : y = F.K.zero
  · rw [hy, DetChain.mul_zero, chi_zero]; lib_int
  have hxy : F.K.mul x y ≠ F.K.zero := fun e => by
    cases F.nozd _ _ e with
    | inl h => exact hx h
    | inr h => exact hy h
  have hp := Frobenius.pw_mul F.K x y F.h
  cases F.euler_pm x hx with
  | inl ex =>
    cases F.euler_pm y hy with
    | inl ey => rw [chi_one_of F x hx ex, chi_one_of F y hy ey, chi_one_of F _ hxy (by rw [hp, ex, ey, F.K.one_mul])]; rfl
    | inr ey =>
      have ey' : Frobenius.pw F.K y F.h ≠ F.K.one := fun e => F.ne_pm (ey.symm.trans e)
      rw [chi_one_of F x hx ex, chi_neg_of F y hy ey', chi_neg_of F _ hxy (by rw [hp, ex, ey, F.K.one_mul]; exact F.ne_pm)]; rfl
  | inr ex =>
    have ex' : Frobenius.pw F.K x F.h ≠ F.K.one := fun e => F.ne_pm (ex.symm.trans e)
    cases F.euler_pm y hy with
    | inl ey =>
      rw [chi_neg_of F x hx ex', chi_one_of F y hy ey,
        chi_neg_of F _ hxy (by rw [hp, ex, ey, F.K.mul_comm, F.K.one_mul]; exact F.ne_pm)]; rfl
    | inr ey =>
      have ey' : Frobenius.pw F.K y F.h ≠ F.K.one := fun e => F.ne_pm (ey.symm.trans e)
      have nn : F.K.mul (F.K.neg F.K.one) (F.K.neg F.K.one) = F.K.one := by
        rw [DetChain.neg_mul_left, F.K.one_mul, DetChain.neg_neg']
      rw [chi_neg_of F x hx ex', chi_neg_of F y hy ey', chi_one_of F _ hxy (by rw [hp, ex, ey]; exact nn)]; rfl

theorem chi_sq (y : R) (hy : y ≠ F.K.zero) : chi F (F.K.mul y y) = 1 := by
  have hyy : F.K.mul y y ≠ F.K.zero := fun e => by
    cases F.nozd _ _ e with
    | inl h => exact hy h
    | inr h => exact hy h
  exact chi_one_of F _ hyy (F.euler_sq y hy)

theorem chi_sum : sumK LibInt.intR (chi F) F.els = 0 := by
  match F.nonres with
  | ⟨n, hn0, hn⟩ =>
    match F.inv n hn0 with
    | ⟨ni, hni⟩ =>
      have hre := reindex LibInt.intR F.els F.comp (F.K.mul n) (F.K.mul ni)
        (fun x => by rw [← F.K.mul_assoc, F.K.mul_comm ni, hni, F.K.one_mul])
        (fun y => by rw [← F.K.mul_assoc, hni, F.K.one_mul]) (chi F)
      have hc : chi F n = -1 := chi_neg_of F n hn0 hn
      have e : sumK LibInt.intR (fun x => chi F (F.K.mul n x)) F.els
          = LibInt.intR.mul (-1) (sumK LibInt.intR (chi F) F.els) := by
        rw [mul_sumK]
        exact sumK_ext LibInt.intR _ _ (fun x => by rw [chi_mul F, hc]; rfl) _
      rw [e] at hre
      apply QChar.int_two_zero
      have : LibInt.intR.mul (-1) (sumK LibInt.intR (chi F) F.els) + sumK LibInt.intR (chi F) F.els = 0 := by
        show -1 * sumK LibInt.intR (chi F) F.els + sumK LibInt.intR (chi F) F.els = 0
        lib_int
      rw [hre] at this
      exact this

/-- **𝔽_p is an instance** (p = 2m + 3). -/
def ffp (m : Nat) (hpr : ∀ d, FTAChain.Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    FF (ZMod.Zp (2 * m + 1 + 1)) where
  K := (ZMod.ring (2 * m + 1 + 1))
  els := ConicSum.L m
  comp := JacobMoment.compL m
  h := m + 1
  card := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat]
    exact JacobMoment.sum_one m
  nozd := ZMod.nozd (2 * m + 1) hpr
  inv := fun x hx => ⟨Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) x (2 * m + 1), by rw [(ZMod.ring (2 * m + 1 + 1)).mul_comm]; exact ZMod.inv_exists (2 * m + 1) hpr x hx⟩
  euler_pm := fun x hx => Euler.euler_pm m hpr x hx
  euler_sq := fun y hy => Euler.euler_square m hpr y hy
  euler_hard := fun x hx => EulerHard.euler_hard m hpr x hx
  ne_pm := QChar.ne_pm m
  nonres := match PowerSum.exists_nonroot (2 * m + 1) hpr m (by rw [Nat.two_mul]; exact Nat.succ_le_succ (Nat.le_add_left m m)) with
    | ⟨n, hn0, hn⟩ => ⟨n, hn0, hn⟩
  iv := ConicSum.iv m
  iv_mul := fun x hx => ConicSum.iv_mul_self m hpr x hx
  iv_zero := ConicSum.iv_zero m
  iv_hom := fun x y => ConicSum.inv_mul m x y

end FinField

#print axioms FinField.ffp
#print axioms FinField.chi_zero
#print axioms FinField.chi_one_of
#print axioms FinField.chi_neg_of
#print axioms FinField.chi_mul
#print axioms FinField.chi_sq
#print axioms FinField.chi_sum
