/-
  lang/FinMoment — T43, cycle 67: the second moment of Jacobsthal sums over any finite field (port of JacobMoment):
    Σ_a φ(a)² = q (q − 1)(1 + χ(−1)),  q = |F|.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.FinConic
import W1.lang.Thue

namespace FinMoment

open YMChain FiniteRecChain FinField FinConic

variable {R : Type} [DecidableEq R] (F : FF R)


def PP : Int := Int.ofNat (2 * F.h + 1)

theorem eq_of_sub_zero (a b : R) (h : F.K.add a (F.K.neg b) = F.K.zero) : a = b := by
  have := congrArg (fun z => F.K.add z b) h
  have e : F.K.add (F.K.add a (F.K.neg b)) b = a := by rw [F.K.add_assoc, DetChain.add_neg', DetChain.add_zero']
  rw [← e]
  exact this.trans (F.K.zero_add b)

theorem sum_one : sumK Z (fun _ => (1 : Int)) F.els = PP F := F.card

omit F in
theorem delta_one (y z : R) (h : y = z) : delta Z y z = (1 : Int) := ite_pos' _ _ h
omit F in
theorem delta_zero (y z : R) (h : y ≠ z) : delta Z y z = (0 : Int) := ite_neg' _ _ h

theorem sq_delta (z : R) :
    chi F (F.K.mul z z) = 1 + -1 * delta Z z F.K.zero := by
  by_cases hz : z = F.K.zero
  · rw [hz, DetChain.zero_mul', chi_zero, delta_one _ _ rfl]; rfl
  · rw [chi_sq F z hz, delta_zero _ _ hz]; rfl

theorem sum_delta_shift (b : R) : sumK Z (fun a => delta Z (F.K.add a b) F.K.zero) F.els = 1 := by
  rw [FinConic.shift_sum F (fun y => delta Z y F.K.zero) b]
  exact F.comp F.K.zero

/-- **Σ_a χ((a + b)(a + c)) = −1 + p δ(b, c).** -/
theorem inner (b c : R) :
    sumK Z (fun a => chi F (F.K.mul (F.K.add a b) (F.K.add a c))) F.els = -1 + PP F * delta Z b c := by
  by_cases hbc : b = c
  · rw [← hbc, delta_one _ _ rfl]
    rw [sumK_ext Z _ _ (fun a => sq_delta F (F.K.add a b))]
    show sumK Z (fun a => Z.add 1 (Z.mul (-1) (delta Z (F.K.add a b) F.K.zero))) F.els = _
    rw [sumK_add, ← mul_sumK, sum_delta_shift, sum_one]
    show PP F + -1 * 1 = -1 + PP F * 1
    lib_int
  · rw [FinConic.conic_sum F b c hbc, delta_zero _ _ hbc]
    lib_int

theorem pair (x y a : R) :
    chi F (F.K.mul x (F.K.add (F.K.mul x x) a)) * chi F (F.K.mul y (F.K.add (F.K.mul y y) a))
      = chi F (F.K.mul x y) * chi F (F.K.mul (F.K.add a (F.K.mul x x)) (F.K.add a (F.K.mul y y))) := by
  rw [← chi_mul F, ← chi_mul F]
  have e : F.K.mul (F.K.mul x (F.K.add (F.K.mul x x) a)) (F.K.mul y (F.K.add (F.K.mul y y) a))
      = F.K.mul (F.K.mul x y) (F.K.mul (F.K.add a (F.K.mul x x)) (F.K.add a (F.K.mul y y))) := by lib_ring
  rw [e]

theorem zsum {A : Type} : ∀ l : List A, sumK Z (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by
    show (0 : Int) + sumK Z (fun _ => (0 : Int)) l = 0
    rw [zsum l]; rfl

theorem compL : Complete Z F.els := F.comp

theorem two_ne (x : R)
    (hx : x ≠ F.K.zero) : x ≠ F.K.neg x := fun e => by
  have h2 : F.K.mul (F.K.add F.K.one F.K.one) x = F.K.zero := by
    have : F.K.mul (F.K.add F.K.one F.K.one) x = F.K.add x x := by lib_ring
    rw [this]; conv => lhs; rhs; rw [e]
    exact F.K.add_neg x
  cases F.nozd _ _ h2 with
  | inl h =>
    exact F.ne_pm (DetChain.neg_unique F.K _ _ h).symm
  | inr h => exact hx h

theorem roots_sq (x y : R)
    (hx : x ≠ F.K.zero) : delta Z (F.K.mul x x) (F.K.mul y y) = delta Z y x + delta Z y (F.K.neg x) := by
  have hxn := two_ne F x hx
  by_cases h1 : y = x
  · rw [h1, delta_one _ _ rfl, delta_one _ _ rfl, delta_zero _ _ hxn]; rfl
  by_cases h2 : y = F.K.neg x
  · rw [h2, Thue.negsq F.K, delta_one _ _ rfl, delta_one _ _ rfl, delta_zero _ _ (fun e => hxn e.symm)]; rfl
  · have hne : F.K.mul x x ≠ F.K.mul y y := fun e => by
      have f : F.K.mul (F.K.add y (F.K.neg x)) (F.K.add y x) = F.K.add (F.K.mul y y) (F.K.neg (F.K.mul x x)) := by lib_ring
      rw [← e, F.K.add_neg] at f
      cases F.nozd _ _ f with
      | inl h => exact h1 (eq_of_sub_zero F y x h)
      | inr h =>
        apply h2
        have := congrArg (fun z => F.K.add z (F.K.neg x)) h
        have e2 : F.K.add (F.K.add y x) (F.K.neg x) = y := by rw [F.K.add_assoc, F.K.add_neg, DetChain.add_zero']
        rw [← e2]
        exact this.trans (F.K.zero_add _)
    rw [delta_zero _ _ hne, delta_zero _ _ h1, delta_zero _ _ h2]; rfl

theorem chi_neg_sq (x : R)
    (hx : x ≠ F.K.zero) : chi F (F.K.mul x (F.K.neg x)) = chi F (F.K.neg F.K.one) := by
  have e : F.K.mul x (F.K.neg x) = F.K.mul (F.K.neg F.K.one) (F.K.mul x x) := by lib_ring
  rw [e, chi_mul F, chi_sq F x hx]; lib_int

theorem diag_x (x : R) :
    sumK Z (fun y => chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y)) F.els
      = (1 + chi F (F.K.neg F.K.one)) * (1 + -1 * delta Z x F.K.zero) := by
  by_cases hx : x = F.K.zero
  · rw [hx, delta_one _ _ rfl]
    have : sumK Z (fun y => chi F (F.K.mul F.K.zero y) * delta Z (F.K.mul F.K.zero F.K.zero) (F.K.mul y y)) F.els = 0 := by
      rw [sumK_ext Z _ (fun _ => (0 : Int)) (fun y => by rw [DetChain.zero_mul', chi_zero]; lib_int)]
      exact zsum F.els
    rw [this]; lib_int
  · rw [delta_zero _ _ hx]
    have pt : ∀ y, chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y)
        = Z.add (Z.mul (delta Z y x) (chi F (F.K.mul x y))) (Z.mul (delta Z y (F.K.neg x)) (chi F (F.K.mul x y))) := fun y => by
      rw [roots_sq F x y hx]
      show _ = delta Z y x * chi F _ + delta Z y (F.K.neg x) * chi F _
      lib_int
    rw [sumK_ext Z _ _ pt, sumK_add, pick Z F.els (F.comp) (fun y => chi F (F.K.mul x y)) x,
      pick Z F.els (F.comp) (fun y => chi F (F.K.mul x y)) (F.K.neg x), chi_sq F x hx,
      chi_neg_sq F x hx]
    show 1 + chi F (F.K.neg F.K.one) = _
    lib_int

theorem diag :
    sumK Z (fun x => sumK Z (fun y => chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y)) F.els) F.els
      = (1 + chi F (F.K.neg F.K.one)) * (PP F + -1) := by
  rw [sumK_ext Z _ _ (diag_x F)]
  show sumK Z (fun x => Z.mul (1 + chi F (F.K.neg F.K.one)) (Z.add 1 (Z.mul (-1) (delta Z x F.K.zero)))) F.els = _
  rw [← mul_sumK, sumK_add, ← mul_sumK, sum_one, show sumK Z (fun x => delta Z x F.K.zero) F.els = 1 from F.comp F.K.zero]
  show (1 + chi F (F.K.neg F.K.one)) * (PP F + -1 * 1) = _
  lib_int

theorem sum_chi_xy (x : R) :
    sumK Z (fun y => chi F (F.K.mul x y)) F.els = 0 := by
  rw [sumK_ext Z _ (fun y => Z.mul (chi F x) (chi F y)) (fun y => chi_mul F x y), ← mul_sumK,
    show sumK Z (chi F) F.els = 0 from chi_sum F]
  show chi F x * 0 = 0
  lib_int

/-- **Σ_a φ(a)² = p (p − 1)(1 + χ(−1)).** -/
theorem moment :
    sumK Z (fun a => phi F a * phi F a) F.els = PP F * ((1 + chi F (F.K.neg F.K.one)) * (PP F + -1)) := by
  -- expand the square
  have e1 : ∀ a, phi F a * phi F a = sumK Z (fun x => sumK Z (fun y =>
      chi F (F.K.mul x (F.K.add (F.K.mul x x) a)) * chi F (F.K.mul y (F.K.add (F.K.mul y y) a))) F.els) F.els := fun a => by
    show Z.mul (sumK Z _ F.els) (sumK Z _ F.els) = _
    rw [sumK_mul]
    exact sumK_ext Z _ _ (fun x => mul_sumK Z _ _ F.els) _
  rw [sumK_ext Z _ _ e1, sumK_swap]
  -- swap a and y for each x, then use pair and inner
  have e2 : ∀ x, sumK Z (fun a => sumK Z (fun y =>
      chi F (F.K.mul x (F.K.add (F.K.mul x x) a)) * chi F (F.K.mul y (F.K.add (F.K.mul y y) a))) F.els) F.els
      = sumK Z (fun y => Z.add (Z.mul (-1) (chi F (F.K.mul x y)))
          (Z.mul (PP F) (chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y)))) F.els := fun x => by
    rw [sumK_swap]
    apply sumK_ext
    intro y
    rw [sumK_ext Z _ (fun a => Z.mul (chi F (F.K.mul x y))
      (chi F (F.K.mul (F.K.add a (F.K.mul x x)) (F.K.add a (F.K.mul y y))))) (fun a => pair F x y a),
      ← mul_sumK, inner F]
    show chi F (F.K.mul x y) * (-1 + PP F * delta Z (F.K.mul x x) (F.K.mul y y)) = _
    show _ = -1 * chi F (F.K.mul x y) + PP F * (chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y))
    lib_int
  rw [sumK_ext Z _ _ e2]
  have e3 : ∀ x, sumK Z (fun y => Z.add (Z.mul (-1) (chi F (F.K.mul x y)))
      (Z.mul (PP F) (chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y)))) F.els
      = Z.mul (PP F) (sumK Z (fun y => chi F (F.K.mul x y) * delta Z (F.K.mul x x) (F.K.mul y y)) F.els) := fun x => by
    rw [sumK_add, ← mul_sumK, ← mul_sumK, sum_chi_xy F x]
    show -1 * 0 + _ = _
    lib_int
  rw [sumK_ext Z _ _ e3, ← mul_sumK, diag F]
  rfl

end FinMoment

#print axioms FinMoment.eq_of_sub_zero
#print axioms FinMoment.sum_one
#print axioms FinMoment.delta_one
#print axioms FinMoment.delta_zero
#print axioms FinMoment.sq_delta
#print axioms FinMoment.sum_delta_shift
#print axioms FinMoment.inner
#print axioms FinMoment.pair
#print axioms FinMoment.zsum
#print axioms FinMoment.compL
#print axioms FinMoment.two_ne
#print axioms FinMoment.roots_sq
#print axioms FinMoment.chi_neg_sq
#print axioms FinMoment.diag_x
#print axioms FinMoment.diag
#print axioms FinMoment.sum_chi_xy
#print axioms FinMoment.moment
