/-
  lang/JacobMoment — T43, cycle 44: the second moment of Jacobsthal sums, Σ_a φ(a)² = p (p − 1)(1 + χ(−1)).

  p = 2m + 3, sums over 𝔽_p with values in ℤ (LibInt.intR), P = p as an integer.
    sum_one          Σ_a 1 = p
    sq_delta         χ(z²) = 1 − δ(z, 0)
    inner            Σ_a χ((a + b)(a + c)) = −1 + p δ(b, c)        (ConicSum.conic_sum for b ≠ c)
    pair             χ(x(x² + a)) χ(y(y² + a)) = χ(xy) χ((a + x²)(a + y²))
    roots_sq         x ≠ 0 ⇒ δ(x², y²) = δ(y, x) + δ(y, −x)
    diag             Σ_x Σ_y χ(xy) δ(x², y²) = (p − 1)(1 + χ(−1))
    moment           Σ_a φ(a)² = p (p − 1)(1 + χ(−1))
  For p ≡ 1 (mod 4) (χ(−1) = 1): Σ_a φ(a)² = 2p(p − 1); with φ(a t²) = χ(t)φ(a) (Jacobsthal) this gives
  φ(1)² + φ(n)² = 4p (next cycle).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.Jacobsthal
import W1.lang.Thue
import W1.lang.Eisen

namespace JacobMoment

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal

variable (m : Nat)

abbrev Z := LibInt.intR

def P : Int := Int.ofNat (2 * m + 1 + 1 + 1)

theorem sum_one_n : ∀ n, sumK Z (fun _ => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) n) = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show sumK Z _ (CMInert.allZ (2 * m + 1 + 1) n ++ [mk _ n]) = _
    rw [CMInert.sumK_app', sum_one_n n]
    rfl

theorem sum_one : sumK Z (fun _ => (1 : Int)) (L m) = P m := sum_one_n m _

theorem delta_one (y z : Zp (2 * m + 1 + 1)) (h : y = z) : delta Z y z = 1 := ite_pos' _ _ h
theorem delta_zero (y z : Zp (2 * m + 1 + 1)) (h : y ≠ z) : delta Z y z = 0 := ite_neg' _ _ h

theorem sq_delta (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (z : Zp (2 * m + 1 + 1)) :
    chi m ((ring (2 * m + 1 + 1)).mul z z) = 1 + -1 * delta Z z (ring (2 * m + 1 + 1)).zero := by
  by_cases hz : z = (ring (2 * m + 1 + 1)).zero
  · rw [hz, DetChain.zero_mul', chi_zero, delta_one m _ _ rfl]; rfl
  · rw [chi_sq m hpr z hz, delta_zero m _ _ hz]; rfl

theorem sum_delta_shift (b : Zp (2 * m + 1 + 1)) : sumK Z (fun a => delta Z ((ring (2 * m + 1 + 1)).add a b) (ring (2 * m + 1 + 1)).zero) (L m) = 1 := by
  rw [shift_sum m (fun y => delta Z y (ring (2 * m + 1 + 1)).zero) b]
  exact CMInert.complete_allZ (2 * m + 1 + 1) Z (ring (2 * m + 1 + 1)).zero

/-- **Σ_a χ((a + b)(a + c)) = −1 + p δ(b, c).** -/
theorem inner (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1)) :
    sumK Z (fun a => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a b) ((ring (2 * m + 1 + 1)).add a c))) (L m) = -1 + P m * delta Z b c := by
  by_cases hbc : b = c
  · rw [← hbc, delta_one m _ _ rfl]
    rw [sumK_ext Z _ _ (fun a => sq_delta m hpr ((ring (2 * m + 1 + 1)).add a b))]
    show sumK Z (fun a => Z.add 1 (Z.mul (-1) (delta Z ((ring (2 * m + 1 + 1)).add a b) (ring (2 * m + 1 + 1)).zero))) (L m) = _
    rw [sumK_add, ← mul_sumK, sum_delta_shift, sum_one]
    show P m + -1 * 1 = -1 + P m * 1
    lib_int
  · rw [conic_sum m hpr b c hbc, delta_zero m _ _ hbc]
    lib_int

theorem pair (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y a : Zp (2 * m + 1 + 1)) :
    chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)) * chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) a))
      = chi m ((ring (2 * m + 1 + 1)).mul x y) * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).mul y y))) := by
  rw [← chi_mul m hpr, ← chi_mul m hpr]
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) a))
      = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).mul y y))) := by lib_ring
  rw [e]

theorem zsum {A : Type} : ∀ l : List A, sumK Z (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by
    show (0 : Int) + sumK Z (fun _ => (0 : Int)) l = 0
    rw [zsum l]; rfl

theorem compL : Complete Z (L m) := CMInert.complete_allZ (2 * m + 1 + 1) Z

theorem two_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : x ≠ (ring (2 * m + 1 + 1)).neg x := fun e => by
  have h2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) x = (ring (2 * m + 1 + 1)).zero := by
    have : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) x = (ring (2 * m + 1 + 1)).add x x := by lib_ring
    rw [this]; conv => lhs; rhs; rw [e]
    exact (ring (2 * m + 1 + 1)).add_neg x
  cases nozd (2 * m + 1) hpr _ _ h2 with
  | inl h =>
    have := congrArg Subtype.val h
    have v : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one).val = 2 := by
      show md (2 * m + 1 + 1) (md (2 * m + 1 + 1) 1 + md (2 * m + 1 + 1) 1) = 2
      rw [md_small _ 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))]
      exact md_small _ 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
    rw [v] at this
    exact Nat.noConfusion this
  | inr h => exact hx h

theorem roots_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y) = delta Z y x + delta Z y ((ring (2 * m + 1 + 1)).neg x) := by
  have hxn := two_ne m hpr x hx
  by_cases h1 : y = x
  · rw [h1, delta_one m _ _ rfl, delta_one m _ _ rfl, delta_zero m _ _ hxn]; rfl
  by_cases h2 : y = (ring (2 * m + 1 + 1)).neg x
  · rw [h2, Thue.negsq (ring (2 * m + 1 + 1)), delta_one m _ _ rfl, delta_one m _ _ rfl, delta_zero m _ _ (fun e => hxn e.symm)]; rfl
  · have hne : (ring (2 * m + 1 + 1)).mul x x ≠ (ring (2 * m + 1 + 1)).mul y y := fun e => by
      have f : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).add y x) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)) := by lib_ring
      rw [← e, (ring (2 * m + 1 + 1)).add_neg] at f
      cases nozd (2 * m + 1) hpr _ _ f with
      | inl h => exact h1 (Eisen.eq_of_sub_zero (2 * m + 1) y x h)
      | inr h =>
        apply h2
        have := congrArg (fun z => (ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg x)) h
        have e2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y x) ((ring (2 * m + 1 + 1)).neg x) = y := by rw [(ring (2 * m + 1 + 1)).add_assoc, (ring (2 * m + 1 + 1)).add_neg, DetChain.add_zero']
        rw [← e2]
        exact this.trans ((ring (2 * m + 1 + 1)).zero_add _)
    rw [delta_zero m _ _ hne, delta_zero m _ _ h1, delta_zero m _ _ h2]; rfl

theorem chi_neg_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).neg x)) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have e : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).neg x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul x x) := by lib_ring
  rw [e, chi_mul m hpr, chi_sq m hpr x hx]; lib_int

theorem diag_x (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    sumK Z (fun y => chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)) (L m)
      = (1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (1 + -1 * delta Z x (ring (2 * m + 1 + 1)).zero) := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, delta_one m _ _ rfl]
    have : sumK Z (fun y => chi m ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero y) * delta Z ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul y y)) (L m) = 0 := by
      rw [sumK_ext Z _ (fun _ => (0 : Int)) (fun y => by rw [DetChain.zero_mul', chi_zero]; lib_int)]
      exact zsum (L m)
    rw [this]; lib_int
  · rw [delta_zero m _ _ hx]
    have pt : ∀ y, chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)
        = Z.add (Z.mul (delta Z y x) (chi m ((ring (2 * m + 1 + 1)).mul x y))) (Z.mul (delta Z y ((ring (2 * m + 1 + 1)).neg x)) (chi m ((ring (2 * m + 1 + 1)).mul x y))) := fun y => by
      rw [roots_sq m hpr x y hx]
      show _ = delta Z y x * chi m _ + delta Z y ((ring (2 * m + 1 + 1)).neg x) * chi m _
      lib_int
    rw [sumK_ext Z _ _ pt, sumK_add, pick Z (L m) (compL m) (fun y => chi m ((ring (2 * m + 1 + 1)).mul x y)) x,
      pick Z (L m) (compL m) (fun y => chi m ((ring (2 * m + 1 + 1)).mul x y)) ((ring (2 * m + 1 + 1)).neg x), chi_sq m hpr x hx,
      chi_neg_sq m hpr x hx]
    show 1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = _
    lib_int

theorem diag (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK Z (fun x => sumK Z (fun y => chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)) (L m)) (L m)
      = (1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (P m + -1) := by
  rw [sumK_ext Z _ _ (diag_x m hpr)]
  show sumK Z (fun x => Z.mul (1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (Z.add 1 (Z.mul (-1) (delta Z x (ring (2 * m + 1 + 1)).zero)))) (L m) = _
  rw [← mul_sumK, sumK_add, ← mul_sumK, sum_one, show sumK Z (fun x => delta Z x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from compL m (ring (2 * m + 1 + 1)).zero]
  show (1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (P m + -1 * 1) = _
  lib_int

theorem sum_chi_xy (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    sumK Z (fun y => chi m ((ring (2 * m + 1 + 1)).mul x y)) (L m) = 0 := by
  rw [sumK_ext Z _ (fun y => Z.mul (chi m x) (chi m y)) (fun y => chi_mul m hpr x y), ← mul_sumK,
    show sumK Z (chi m) (L m) = 0 from chi_sum m hpr]
  show chi m x * 0 = 0
  lib_int

/-- **Σ_a φ(a)² = p (p − 1)(1 + χ(−1)).** -/
theorem moment (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK Z (fun a => phi m a * phi m a) (L m) = P m * ((1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (P m + -1)) := by
  -- expand the square
  have e1 : ∀ a, phi m a * phi m a = sumK Z (fun x => sumK Z (fun y =>
      chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)) * chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) a))) (L m)) (L m) := fun a => by
    show Z.mul (sumK Z _ (L m)) (sumK Z _ (L m)) = _
    rw [sumK_mul]
    exact sumK_ext Z _ _ (fun x => mul_sumK Z _ _ (L m)) _
  rw [sumK_ext Z _ _ e1, sumK_swap]
  -- swap a and y for each x, then use pair and inner
  have e2 : ∀ x, sumK Z (fun a => sumK Z (fun y =>
      chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)) * chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) a))) (L m)) (L m)
      = sumK Z (fun y => Z.add (Z.mul (-1) (chi m ((ring (2 * m + 1 + 1)).mul x y)))
          (Z.mul (P m) (chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)))) (L m) := fun x => by
    rw [sumK_swap]
    apply sumK_ext
    intro y
    rw [sumK_ext Z _ (fun a => Z.mul (chi m ((ring (2 * m + 1 + 1)).mul x y))
      (chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).mul y y))))) (fun a => pair m hpr x y a),
      ← mul_sumK, inner m hpr]
    show chi m ((ring (2 * m + 1 + 1)).mul x y) * (-1 + P m * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)) = _
    show _ = -1 * chi m ((ring (2 * m + 1 + 1)).mul x y) + P m * (chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y))
    lib_int
  rw [sumK_ext Z _ _ e2]
  have e3 : ∀ x, sumK Z (fun y => Z.add (Z.mul (-1) (chi m ((ring (2 * m + 1 + 1)).mul x y)))
      (Z.mul (P m) (chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)))) (L m)
      = Z.mul (P m) (sumK Z (fun y => chi m ((ring (2 * m + 1 + 1)).mul x y) * delta Z ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y y)) (L m)) := fun x => by
    rw [sumK_add, ← mul_sumK, ← mul_sumK, sum_chi_xy m hpr x]
    show -1 * 0 + _ = _
    lib_int
  rw [sumK_ext Z _ _ e3, ← mul_sumK, diag m hpr]
  rfl

end JacobMoment

#print axioms JacobMoment.sum_one_n
#print axioms JacobMoment.sum_one
#print axioms JacobMoment.delta_one
#print axioms JacobMoment.delta_zero
#print axioms JacobMoment.sq_delta
#print axioms JacobMoment.sum_delta_shift
#print axioms JacobMoment.inner
#print axioms JacobMoment.pair
#print axioms JacobMoment.zsum
#print axioms JacobMoment.compL
#print axioms JacobMoment.two_ne
#print axioms JacobMoment.roots_sq
#print axioms JacobMoment.chi_neg_sq
#print axioms JacobMoment.diag_x
#print axioms JacobMoment.diag
#print axioms JacobMoment.sum_chi_xy
#print axioms JacobMoment.moment
