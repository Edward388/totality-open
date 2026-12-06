/-
  lang/FinConic — T43, cycle 66: the conic sum and Jacobsthal scaling over any finite field (FinField.FF).

    inv_inv, one_ne_zero, shift_sum, reindex_mul
    conic_sum      Σ_x χ((x + b)(x + c)) = −1 for b ≠ c
    phi_scale      φ(a t²) = χ(t) φ(a),  φ(a) = Σ_x χ(x (x² + a))
    phi_zero       φ(0) = 0
  Ports of ConicSum and Jacobsthal (𝔽_p) to every finite field of odd order, in particular 𝔽_{p²}.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.FinField

namespace FinConic

open YMChain FiniteRecChain FinField

abbrev Z := LibInt.intR

variable {R : Type} [DecidableEq R] (F : FF R)

theorem one_ne_zero : F.K.one ≠ F.K.zero := fun e => F.ne_pm (by
  rw [e]; exact (DetChain.neg_unique F.K _ _ (F.K.zero_add F.K.zero)).symm)

theorem iv_ne_zero (x : R) (hx : x ≠ F.K.zero) : F.iv x ≠ F.K.zero := fun e => by
  have := F.iv_mul x hx
  rw [e, DetChain.zero_mul'] at this
  exact one_ne_zero F this.symm

theorem inv_inv (x : R) : F.iv (F.iv x) = x := by
  by_cases hx : x = F.K.zero
  · rw [hx, F.iv_zero, F.iv_zero]
  · have h1 := F.iv_mul (F.iv x) (iv_ne_zero F x hx)
    have h2 := F.iv_mul x hx
    calc F.iv (F.iv x) = F.K.mul (F.iv (F.iv x)) (F.K.mul (F.iv x) x) := by rw [h2, F.K.mul_comm, F.K.one_mul]
      _ = F.K.mul (F.K.mul (F.iv (F.iv x)) (F.iv x)) x := by rw [F.K.mul_assoc]
      _ = x := by rw [h1, F.K.one_mul]

theorem shift_sum (G : R → Int) (c : R) : sumK Z (fun x => G (F.K.add x c)) F.els = sumK Z G F.els :=
  reindex Z _ F.comp (fun x => F.K.add x c) (fun x => F.K.add x (F.K.neg c))
    (fun x => by rw [F.K.add_assoc, F.K.add_neg, DetChain.add_zero'])
    (fun y => by rw [F.K.add_assoc, DetChain.add_neg', DetChain.add_zero']) G

theorem reindex_mul (t : R) (ht : t ≠ F.K.zero) (G : R → Int) :
    sumK Z (fun x => G (F.K.mul t x)) F.els = sumK Z G F.els :=
  reindex Z _ F.comp (F.K.mul t) (F.K.mul (F.iv t))
    (fun x => by rw [← F.K.mul_assoc, F.iv_mul t ht, F.K.one_mul])
    (fun y => by rw [← F.K.mul_assoc, F.K.mul_comm t, F.iv_mul t ht, F.K.one_mul]) G

theorem chi_one : chi F F.K.one = 1 :=
  chi_one_of F F.K.one (one_ne_zero F) (TwoPower.pwone F.K _)

theorem sum_recip (d : R) (hd : d ≠ F.K.zero) :
    sumK Z (fun x => chi F (F.K.add F.K.one (F.K.mul d (F.iv x)))) F.els = 0 := by
  have hdd : F.K.mul d (F.iv d) = F.K.one := by rw [F.K.mul_comm]; exact F.iv_mul d hd
  have inv1 : ∀ x, F.K.mul d (F.iv (F.K.mul d (F.iv x))) = x := fun x => by
    rw [F.iv_hom, inv_inv F, ← F.K.mul_assoc, hdd, F.K.one_mul]
  have hre := reindex Z F.els F.comp (fun x => F.K.mul d (F.iv x)) (fun x => F.K.mul d (F.iv x)) inv1 inv1
    (fun y => chi F (F.K.add F.K.one y))
  rw [hre]
  have h1 := shift_sum F (chi F) F.K.one
  have h2 : sumK Z (fun y => chi F (F.K.add F.K.one y)) F.els = sumK Z (fun x => chi F (F.K.add x F.K.one)) F.els :=
    sumK_ext Z _ _ (fun y => by rw [F.K.add_comm]) _
  rw [h2, h1]
  exact chi_sum F

theorem chi_pair (d x : R) (hx : x ≠ F.K.zero) :
    chi F (F.K.mul x (F.K.add x d)) = chi F (F.K.add F.K.one (F.K.mul d (F.iv x))) := by
  have e1 : F.K.mul (F.K.mul x x) (F.K.add F.K.one (F.K.mul d (F.iv x)))
      = F.K.add (F.K.mul x x) (F.K.mul (F.K.mul x d) (F.K.mul (F.iv x) x)) := by lib_ring
  rw [F.iv_mul x hx] at e1
  have e2 : F.K.add (F.K.mul x x) (F.K.mul (F.K.mul x d) F.K.one) = F.K.mul x (F.K.add x d) := by lib_ring
  rw [e2] at e1
  rw [← e1, chi_mul F, chi_sq F x hx]
  lib_int

theorem sum_xxd (d : R) (hd : d ≠ F.K.zero) : sumK Z (fun x => chi F (F.K.mul x (F.K.add x d))) F.els = -1 := by
  have pt : ∀ x, chi F (F.K.mul x (F.K.add x d))
      = Z.add (chi F (F.K.add F.K.one (F.K.mul d (F.iv x)))) (Z.mul (-1) (delta Z x F.K.zero)) := fun x => by
    by_cases hx : x = F.K.zero
    · rw [hx, DetChain.zero_mul', chi_zero, F.iv_zero, DetChain.mul_zero, DetChain.add_zero', chi_one]
      show (0 : Int) = 1 + -1 * (if F.K.zero = F.K.zero then 1 else 0)
      rw [ite_pos' _ _ rfl]; rfl
    · rw [chi_pair F d x hx]
      show _ = chi F _ + -1 * (if x = F.K.zero then 1 else 0)
      rw [ite_neg' _ _ hx]; lib_int
  rw [sumK_ext Z _ _ pt, sumK_add, sum_recip F d hd, ← mul_sumK]
  show (0 : Int) + -1 * sumK Z (fun y => delta Z y F.K.zero) F.els = -1
  rw [show sumK Z (fun y => delta Z y F.K.zero) F.els = 1 from F.comp F.K.zero]
  rfl

/-- **The conic sum over any finite field.** -/
theorem conic_sum (b c : R) (hbc : b ≠ c) :
    sumK Z (fun x => chi F (F.K.mul (F.K.add x b) (F.K.add x c))) F.els = -1 := by
  have hd : F.K.add b (F.K.neg c) ≠ F.K.zero := fun e => by
    apply hbc
    have := congrArg (fun z => F.K.add z c) e
    have e2 : F.K.add (F.K.add b (F.K.neg c)) c = b := by rw [F.K.add_assoc, DetChain.add_neg', DetChain.add_zero']
    rw [← e2]; exact this.trans (F.K.zero_add c)
  have e : sumK Z (fun x => chi F (F.K.mul (F.K.add x b) (F.K.add x c))) F.els
      = sumK Z (fun x => (fun y => chi F (F.K.mul y (F.K.add y (F.K.add b (F.K.neg c))))) (F.K.add x c)) F.els :=
    sumK_ext Z _ _ (fun x => by
      show chi F _ = chi F _
      have : F.K.mul (F.K.add x b) (F.K.add x c) = F.K.mul (F.K.add x c) (F.K.add (F.K.add x c) (F.K.add b (F.K.neg c))) := by
        lib_ring
      rw [this]) _
  rw [e, shift_sum F (fun y => chi F (F.K.mul y (F.K.add y (F.K.add b (F.K.neg c))))) c]
  exact sum_xxd F _ hd

def phi (a : R) : Int := sumK Z (fun x => chi F (F.K.mul x (F.K.add (F.K.mul x x) a))) F.els

theorem chi_cube (t : R) : chi F (F.K.mul t (F.K.mul t t)) = chi F t := by
  by_cases ht : t = F.K.zero
  · rw [ht, DetChain.zero_mul']
  · rw [chi_mul F, chi_sq F t ht]; lib_int

theorem phi_scale (a t : R) (ht : t ≠ F.K.zero) : phi F (F.K.mul a (F.K.mul t t)) = chi F t * phi F a := by
  have h := reindex_mul F t ht (fun x => chi F (F.K.mul x (F.K.add (F.K.mul x x) (F.K.mul a (F.K.mul t t)))))
  show sumK Z _ F.els = _
  rw [← h]
  have pt : ∀ x, chi F (F.K.mul (F.K.mul t x) (F.K.add (F.K.mul (F.K.mul t x) (F.K.mul t x)) (F.K.mul a (F.K.mul t t))))
      = Z.mul (chi F t) (chi F (F.K.mul x (F.K.add (F.K.mul x x) a))) := fun x => by
    have e : F.K.mul (F.K.mul t x) (F.K.add (F.K.mul (F.K.mul t x) (F.K.mul t x)) (F.K.mul a (F.K.mul t t)))
        = F.K.mul (F.K.mul t (F.K.mul t t)) (F.K.mul x (F.K.add (F.K.mul x x) a)) := by lib_ring
    rw [e, chi_mul F, chi_cube F]
    rfl
  rw [sumK_ext Z _ _ pt, ← mul_sumK]
  rfl

theorem phi_zero : phi F F.K.zero = 0 := by
  show sumK Z _ F.els = 0
  have pt : ∀ x, chi F (F.K.mul x (F.K.add (F.K.mul x x) F.K.zero)) = chi F x := fun x => by
    rw [DetChain.add_zero', ← F.K.mul_assoc]
    have : F.K.mul (F.K.mul x x) x = F.K.mul x (F.K.mul x x) := by lib_ring
    rw [this, chi_cube F]
  rw [sumK_ext Z _ _ pt]
  exact chi_sum F

end FinConic

#print axioms FinConic.one_ne_zero
#print axioms FinConic.iv_ne_zero
#print axioms FinConic.inv_inv
#print axioms FinConic.shift_sum
#print axioms FinConic.reindex_mul
#print axioms FinConic.chi_one
#print axioms FinConic.sum_recip
#print axioms FinConic.chi_pair
#print axioms FinConic.sum_xxd
#print axioms FinConic.conic_sum
#print axioms FinConic.chi_cube
#print axioms FinConic.phi_scale
#print axioms FinConic.phi_zero
