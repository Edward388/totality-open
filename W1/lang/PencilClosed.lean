/-
  lang/PencilClosed — T43, cycle 305: the second moment over the pencil b ↦ y² = x³ + ax + b in closed form (p > 3, a ≠ 0).

  p = 2m + 3 ≠ 3, χ the Legendre symbol.
    sum_y2c      Σ_y χ(y² + c) = −1 for c ≠ 0                       (QuadDiagonal.conv, ConicSum.sum_xxd)
    delta_sub    δ(z − d, 0) = δ(z, d)
    quad_count   #{x : x² + xy + y² + a = 0} = 1 + χ(−3y² − 4a)      (complete the square)
    conic_count  #{(x, y) : x² + xy + y² + a = 0} = p − χ(−3)       (a ≠ 0)
    diag_count   #{x : 3x² + a = 0} = 1 + χ(−3a)
    N_closed     #{(x, y) : x³ + ax = y³ + ay} = 2p − 1 − χ(−3) − χ(−3a)
    pencil_closed  Σ_b (Σ_x χ(x³ + ax + b))² = p² − p − p χ(−3) − p χ(−3a)
    pencil_zero    a = 0, p ≡ 2 (mod 3): Σ_b (Σ_x χ(x³ + b))² = 0
    pencil_zero_all  a = 0, every p > 3: Σ_b (Σ_x χ(x³ + b))² = p(p − 1)(1 + χ(−3))
    quad_sum, quad_sum0  Σ_x χ(x² + bx + c) = −1 if b² − 4c ≠ 0, p − 1 if b² − 4c = 0
    conic_points, conic_points0  #{y² = x² + bx + c} = p − 1, resp. 2p − 1
    quad_sum_a, quad_sum_a0, conic_points_a   a ≠ 0: Σ_x χ(ax² + bx + c) = −χ(a), resp. (p − 1)χ(a); #{y² = ax² + bx + c} = p − χ(a)
    binary_form   a, b, c ≠ 0: #{ax² + by² = c} = p − χ(−ab)
    binary_form0  b ≠ 0: #{ax² + by² = 0} = p + (p − 1)χ(−ab)
    ternary_form  a, b, c ≠ 0, any d: #{ax² + by² + cz² = d} = p² + pχ(−abcd)
    quaternary_form  a, b, c, d, e ≠ 0: #{ax² + by² + cz² + dw² = e} = p³ − pχ(abcd)
    quaternary_form0  a, b, c, d ≠ 0: #{ax² + by² + cz² + dw² = 0} = p³ + (p² − p)χ(abcd)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.PencilMoment
import W1.lang.QuadDiagonal
import W1.lang.CMEisen

namespace PencilClosed

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal QuadTwist JacobMoment PencilMoment
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

theorem nzm (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul x y ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  cases nz2 m hpr _ _ e with
  | inl h => exact hx h
  | inr h => exact hy h

theorem negnz (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).neg x ≠ (ring (2 * m + 1 + 1)).zero := fun e => hx (by
  calc x = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg x) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)

theorem chi_unit (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : chi m t * chi m t = 1 :=
  QuadDiagonal.chi_sq_val m hpr t ht

theorem chi_iv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : chi m (iv m t) = chi m t := by
  have h1 : chi m (iv m t) * chi m t = 1 := by rw [← chi_mul m hpr, iv_mul_self m hpr t ht]; exact chi_one m
  calc chi m (iv m t) = chi m (iv m t) * (chi m t * chi m t) := by rw [chi_unit m hpr t ht]; lib_int
    _ = (chi m (iv m t) * chi m t) * chi m t := by lib_int
    _ = chi m t := by rw [h1]; lib_int

/-- **Σ_y χ(y² + c) = −1** for c ≠ 0. -/
theorem sum_y2c (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) c)) (L m) = -1 := by
  rw [QuadDiagonal.conv m hpr (fun t => chi m ((ring (2 * m + 1 + 1)).add t c))]
  rw [sumK_ext LibInt.intR _ (fun t => chi m ((ring (2 * m + 1 + 1)).add t c) + chi m ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).add t c))) (fun t => by
    rw [chi_mul m hpr]; show (1 + chi m t) * chi m ((ring (2 * m + 1 + 1)).add t c) = _; lib_int)]
  rw [QuadDiagonal.sI_add, shift_sum m (chi m) c, show sumK LibInt.intR (chi m) (L m) = 0 from chi_sum m hpr, sum_xxd m hpr c hc]
  lib_int

theorem delta_sub (z d : Zp (2 * m + 1 + 1)) : delta LibInt.intR ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg d)) (ring (2 * m + 1 + 1)).zero = delta LibInt.intR z d := by
  by_cases h : z = d
  · rw [delta_one m _ _ h, delta_one m _ _ (by rw [h]; lib_ring)]
  · rw [delta_zero m _ _ h, delta_zero m _ _ (fun e => h (by
      calc z = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add z ((ring (2 * m + 1 + 1)).neg d)) d := by lib_ring
        _ = d := by rw [e]; lib_ring))]

theorem iv_nz (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : iv m t ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  have h := iv_mul_self m hpr t ht
  rw [e] at h
  exact PowerSum.one_ne_zero' (2 * m + 1) (by rw [← h]; lib_ring)

/-- **#{y : y² + xy + x² + a = 0} = 1 + χ(−3x² − 4a).** -/
theorem quad_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) a)) := by
  have h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := QuadDiagonal.two_ne m
  have e2 : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  have hS : ∀ y, (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x)) ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x)))
      ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)))) := fun y => by
    calc (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y))) = (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul y y))) := by rw [e2]; lib_ring
      _ = _ := by lib_ring
  rw [sumK_ext LibInt.intR _ _ (fun y => by rw [hS y, delta_sub])]
  rw [shift_sum m (fun z => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a))))]
  rw [QuadDiagonal.sq_count m hpr]
  have h4 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)))
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) a) := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul x x))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a))) := by lib_ring
      _ = _ := by rw [e2]; lib_ring
  rw [← h4, chi_mul m hpr, chi_sq m hpr _ h2]
  lib_int

/-- **#{(x, y) : x² + xy + y² + a = 0} = p − χ(−3)** for a ≠ 0, p ≠ 3. -/
theorem conic_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h3 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) (L m)) (L m) = P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) := by
  have h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := QuadDiagonal.two_ne m
  have e3 : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h3
  have hc : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ≠ (ring (2 * m + 1 + 1)).zero := nzm m hpr _ _ (nzm m hpr _ _ h2 h2) (nzm m hpr _ _ ha (iv_nz m hpr _ h3))
  rw [sumK_ext LibInt.intR _ _ (fun x => quad_count m hpr a x)]
  have hT : ∀ x, chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) a)) = chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))))) := fun x => by
    have hTe : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))))) := by
      symm
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) := by lib_ring
        _ = _ := by rw [e3]; lib_ring
    rw [hTe, chi_mul m hpr]
  rw [sumK_ext LibInt.intR _ (fun x => 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))))) (fun x => by rw [hT x]),
    QuadDiagonal.sI_add, QuadDiagonal.sI_mul, sum_one, sum_y2c m hpr _ hc]
  lib_int

/-- **#{x : 3x² + a = 0} = 1 + χ(−3a).** -/
theorem diag_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h3 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) (a : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (ring (2 * m + 1 + 1)).zero) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a)) := by
  have e3 : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h3
  have hi3 := iv_nz m hpr _ h3
  have hpt : ∀ x, delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (ring (2 * m + 1 + 1)).zero = delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) := fun x => by
    have hS : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))))) := by
      symm
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x))) := by lib_ring
        _ = _ := by rw [e3]; lib_ring
    rw [hS, ← delta_sub m ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))))]
    by_cases hz : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))))) = (ring (2 * m + 1 + 1)).zero
    · rw [hz, delta_one m _ _ rfl, delta_one m _ _ (by lib_ring)]
    · rw [delta_zero m _ _ hz, delta_zero m _ _ (nzm m hpr _ _ h3 hz)]
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sq_count m hpr]
  have : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a)) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) := by
    symm
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) := by lib_ring
      _ = _ := by rw [e3]; lib_ring
  rw [this, chi_mul m hpr, chi_mul m hpr, chi_unit m hpr _ hi3]
  lib_int

theorem split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x y : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR (u m a x) (u m a y) = delta LibInt.intR y x + delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero + -(delta LibInt.intR y x * delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) := by
  by_cases hxy : y = x
  · rw [hxy, delta_one m _ _ rfl, delta_one m _ _ rfl]
    generalize delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (ring (2 * m + 1 + 1)).zero = d
    lib_int
  · rw [delta_zero m _ _ hxy]
    have hs : delta LibInt.intR (u m a x) (u m a y) = delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero := by
      by_cases ha : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y))) = (ring (2 * m + 1 + 1)).zero
      · rw [delta_one m _ _ ha, delta_one m _ _ (by
          unfold u
          calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x)
              = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y y)) ((ring (2 * m + 1 + 1)).mul a y)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg y)) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y))))) := by lib_ring
            _ = _ := by rw [ha]; lib_ring)]
      · rw [delta_zero m _ _ ha, delta_zero m _ _ (fun e => by
          unfold u at e
          have e2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg y)) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) = (ring (2 * m + 1 + 1)).zero := by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y y)) ((ring (2 * m + 1 + 1)).mul a y))) := by lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring
          cases nz2 m hpr _ _ e2 with
          | inl h => exact hxy (by
              calc y = (ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg y)) := by rw [h]; lib_ring
                _ = x := by lib_ring)
          | inr h => exact ha h)]
    rw [hs]
    generalize delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero = d
    lib_int

theorem inner_eq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a x : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a y)) (L m)
      = 1 + sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) (L m) + -(delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (ring (2 * m + 1 + 1)).zero) := by
  rw [sumK_ext LibInt.intR _ _ (split m hpr a x)]
  rw [sumK_ext LibInt.intR _ (fun y => (delta LibInt.intR y x + delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) + (-1) * LibInt.intR.mul (delta LibInt.intR y x) (delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero)) (fun y => by
    show _ = _ + -1 * (delta LibInt.intR y x * delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero); generalize delta LibInt.intR y x = e; generalize delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero = d; lib_int)]
  rw [QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_mul,
    FiniteRecChain.pick LibInt.intR (L m) (QuadDiagonal.hcomp m) (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) x,
    show sumK LibInt.intR (fun y => delta LibInt.intR y x) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR x]
  lib_int

/-- **#{(x, y) : x³ + ax = y³ + ay} = 2p − 1 − χ(−3) − χ(−3a)** for a ≠ 0, p ≠ 3. -/
theorem N_closed (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h3 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a y)) (L m)) (L m)
      = P m + P m + -1 + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a)) := by
  rw [sumK_ext LibInt.intR _ _ (inner_eq m hpr a)]
  rw [sumK_ext LibInt.intR _ (fun x => (1 + sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) (L m)) + (-1) * delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (ring (2 * m + 1 + 1)).zero) (fun x => by
    show _ = _ + -1 * _; generalize sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero) (L m) = c; generalize delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul x x)))) (ring (2 * m + 1 + 1)).zero = d; lib_int)]
  rw [QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_mul, sum_one, conic_count m hpr h3 a ha, diag_count m hpr h3 a]
  lib_int

/-- **The second moment over the pencil, in closed form**: Σ_b (Σ_x χ(x³ + ax + b))² = p² − p − pχ(−3) − pχ(−3a), a ≠ 0, p > 3. -/
theorem pencil_closed (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h3 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun b => W m a b * W m a b) (L m)
      = P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a))) := by
  rw [pencil_moment m hpr a, N_closed m hpr h3 a ha]
  lib_int

theorem cube_pw (z : Zp (2 * m + 1 + 1)) : Frobenius.pw (ring (2 * m + 1 + 1)) z 3 = (ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).mul z z) := by
  show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one z) z) z = _; lib_ring

/-- **The pencil b ↦ y² = x³ + b at p ≡ 2 (mod 3)**: Σ_b (Σ_x χ(x³ + b))² = 0 (x ↦ x³ is a bijection, 3e = 2(p − 1) + 1). -/
theorem pencil_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (e : Nat) (he : 3 * e = 2 * (2 * m + 1 + 1) + 1) :
    sumK LibInt.intR (fun b => W m (ring (2 * m + 1 + 1)).zero b * W m (ring (2 * m + 1 + 1)).zero b) (L m) = 0 := by
  rw [pencil_moment m hpr (ring (2 * m + 1 + 1)).zero]
  have hpt : ∀ x y, delta LibInt.intR (u m (ring (2 * m + 1 + 1)).zero x) (u m (ring (2 * m + 1 + 1)).zero y) = delta LibInt.intR y x := fun x y => by
    by_cases hxy : y = x
    · rw [hxy, delta_one m _ _ rfl, delta_one m _ _ rfl]
    · rw [delta_zero m _ _ hxy, delta_zero m _ _ (fun h => hxy (by
        have h' : Frobenius.pw (ring (2 * m + 1 + 1)) x 3 = Frobenius.pw (ring (2 * m + 1 + 1)) y 3 := by
          rw [cube_pw, cube_pw]
          calc (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x) = u m (ring (2 * m + 1 + 1)).zero x := by unfold u; lib_ring
            _ = u m (ring (2 * m + 1 + 1)).zero y := h
            _ = _ := by unfold u; lib_ring
        calc y = Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) y 3) e := (CMEisen.cube_inv (2 * m + 1) hpr e he y).symm
          _ = Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) x 3) e := by rw [h']
          _ = x := CMEisen.cube_inv (2 * m + 1) hpr e he x))]
  rw [sumK_ext LibInt.intR _ (fun _ => (1 : Int)) (fun x => by
    rw [sumK_ext LibInt.intR _ _ (hpt x)]; exact CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR x), sum_one]
  lib_int

/-- **The pencil y² = x³ + b, every p > 3**: Σ_b (Σ_x χ(x³ + b))² = p(p − 1)(1 + χ(−3)) (Birch's total minus the closed forms a ≠ 0). -/
theorem pencil_zero_all (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h3 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun b => W m (ring (2 * m + 1 + 1)).zero b * W m (ring (2 * m + 1 + 1)).zero b) (L m) = (P m * P m + -(P m)) * (1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) := by
  have hb := birch_moment2 m hpr
  generalize hS0 : sumK LibInt.intR (fun b => W m (ring (2 * m + 1 + 1)).zero b * W m (ring (2 * m + 1 + 1)).zero b) (L m) = S0
  have hpt : ∀ a, sumK LibInt.intR (fun b => W m a b * W m a b) (L m)
      = (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a)))) + delta LibInt.intR a (ring (2 * m + 1 + 1)).zero * (S0 + -(P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero))))) := fun a => by
    by_cases ha : a = (ring (2 * m + 1 + 1)).zero
    · rw [ha, delta_one m _ _ rfl, hS0]; show S0 = _ + 1 * (S0 + -_); lib_int
    · rw [pencil_closed m hpr h3 a ha, delta_zero m _ _ ha]; show _ = _ + 0 * _; lib_int
  rw [sumK_ext LibInt.intR _ (fun a => LibInt.intR.add ((P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a))))) (LibInt.intR.mul (delta LibInt.intR a (ring (2 * m + 1 + 1)).zero) (S0 + -(P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero))))))) hpt] at hb
  rw [sumK_add, ← sumK_mul, show sumK LibInt.intR (fun a => delta LibInt.intR a (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero] at hb
  have hf : sumK LibInt.intR (fun a => P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a)))) (L m) = (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * P m := by
    rw [sumK_ext LibInt.intR _ (fun a => (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * 1 + (-(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * chi m a) (fun a => by
      show _ = _
      rw [show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) a by lib_ring, chi_mul m hpr]; lib_int)]
    rw [QuadDiagonal.sI_add, QuadDiagonal.sI_mul, QuadDiagonal.sI_mul, sum_one, show sumK LibInt.intR (chi m) (L m) = 0 from chi_sum m hpr]
    lib_int
  rw [hf] at hb
  have hf0 : (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero)))) = P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * 0) := by
    rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero by lib_ring, show (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero by lib_ring, chi_zero]
  rw [hf0] at hb
  have hb' : (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * P m + 1 * (S0 + -(P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * 0))) = P m * P m * P m + -(P m * P m) := hb
  calc S0 = ((P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * P m + 1 * (S0 + -(P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * 0)))) + -((P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * P m) + (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * 0)) := by lib_int
    _ = (P m * P m * P m + -(P m * P m)) + -((P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) * P m) + (P m * P m + -(P m) + -(P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) + -(P m * 0)) := by rw [hb']
    _ = _ := by lib_int

theorem quad_shift (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c x : Zp (2 * m + 1 + 1)) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ((ring (2 * m + 1 + 1)).neg c))) := by
  have e2 : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ (QuadDiagonal.two_ne m)
  symm
  calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b x) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) c) := by lib_ring
    _ = _ := by rw [e2]; lib_ring

theorem disc4 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1)) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ((ring (2 * m + 1 + 1)).neg c)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) c)) := by
  have e2 : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ (QuadDiagonal.two_ne m)
  calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul b b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) c)) := by lib_ring
    _ = _ := by rw [e2]; lib_ring

/-- **Σ_x χ(x² + bx + c) = −1** when b² − 4c ≠ 0. -/
theorem quad_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1)) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) c)) ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m) = -1 := by
  have hd : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ((ring (2 * m + 1 + 1)).neg c) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hD (by rw [← disc4 m hpr b c, e]; lib_ring)
  rw [sumK_ext LibInt.intR _ _ (fun x => by rw [quad_shift m hpr b c x])]
  rw [shift_sum m (fun z => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ((ring (2 * m + 1 + 1)).neg c))))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)]
  exact sum_y2c m hpr _ (negnz m _ hd)

/-- **Σ_x χ(x² + bx + c) = p − 1** when b² − 4c = 0. -/
theorem quad_sum0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1)) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) c)) = (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m) = P m + -1 := by
  have hd : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ((ring (2 * m + 1 + 1)).neg c) = (ring (2 * m + 1 + 1)).zero := by
    have h4 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := nzm m hpr _ _ (QuadDiagonal.two_ne m) (QuadDiagonal.two_ne m)
    have := disc4 m hpr b c
    rw [hD] at this
    cases nz2 m hpr _ _ this with
    | inl h => exact absurd h h4
    | inr h => exact h
  rw [sumK_ext LibInt.intR _ _ (fun x => by rw [quad_shift m hpr b c x, hd])]
  rw [shift_sum m (fun z => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)]
  rw [sumK_ext LibInt.intR _ (fun z => 1 + -1 * delta LibInt.intR z (ring (2 * m + 1 + 1)).zero) (fun z => by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).mul z z by lib_ring]
    exact sq_delta m hpr z)]
  rw [QuadDiagonal.sI_add, QuadDiagonal.sI_mul, sum_one, show sumK LibInt.intR (fun z => delta LibInt.intR z (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero]
  lib_int

/-- **#{(x, y) : y² = x² + bx + c} = p − 1** when b² − 4c ≠ 0 (a smooth affine conic with two points at infinity). -/
theorem conic_points (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1)) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) c)) ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m)) (L m) = P m + -1 := by
  rw [sumK_ext LibInt.intR _ _ (fun x => QuadDiagonal.sq_count m hpr ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))), QuadDiagonal.sI_add, sum_one, quad_sum m hpr b c hD]

/-- **#{(x, y) : y² = x² + bx + c} = 2p − 1** when b² = 4c (two crossing lines). -/
theorem conic_points0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1)) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) c)) = (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m)) (L m) = P m + P m + -1 := by
  rw [sumK_ext LibInt.intR _ _ (fun x => QuadDiagonal.sq_count m hpr ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))), QuadDiagonal.sI_add, sum_one, quad_sum0 m hpr b c hD]
  lib_int

theorem scale_q (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c x : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c) = (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m a) b) x) ((ring (2 * m + 1 + 1)).mul (iv m a) c))) := by
  have e : (ring (2 * m + 1 + 1)).mul (iv m a) a = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr a ha
  symm
  calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a (iv m a)) ((ring (2 * m + 1 + 1)).mul b x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a (iv m a)) c)) := by lib_ring
    _ = _ := by rw [show (ring (2 * m + 1 + 1)).mul a (iv m a) = (ring (2 * m + 1 + 1)).one by rw [((ring (2 * m + 1 + 1))).mul_comm]; exact e]; lib_ring

theorem disc_scale (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m a) b) ((ring (2 * m + 1 + 1)).mul (iv m a) b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (iv m a) c))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m a)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a c)))) := by
  have e : (ring (2 * m + 1 + 1)).mul (iv m a) a = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr a ha
  symm
  calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m a)) ((ring (2 * m + 1 + 1)).mul b b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (iv m a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a (iv m a)) c)))) := by lib_ring
    _ = _ := by rw [show (ring (2 * m + 1 + 1)).mul a (iv m a) = (ring (2 * m + 1 + 1)).one by rw [((ring (2 * m + 1 + 1))).mul_comm]; exact e]; lib_ring

/-- **Σ_x χ(ax² + bx + c) = −χ(a)** when a ≠ 0 and b² − 4ac ≠ 0. -/
theorem quad_sum_a (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a c))) ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m) = -chi m a := by
  rw [sumK_ext LibInt.intR _ _ (fun x => by rw [scale_q m hpr a b c x ha, chi_mul m hpr]), QuadDiagonal.sI_mul,
    quad_sum m hpr _ _ (by rw [disc_scale m hpr a b c ha]; exact nzm m hpr _ _ (nzm m hpr _ _ (iv_nz m hpr a ha) (iv_nz m hpr a ha)) hD)]
  lib_int

/-- **Σ_x χ(ax² + bx + c) = (p − 1)χ(a)** when a ≠ 0 and b² = 4ac. -/
theorem quad_sum_a0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a c))) = (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m) = (P m + -1) * chi m a := by
  rw [sumK_ext LibInt.intR _ _ (fun x => by rw [scale_q m hpr a b c x ha, chi_mul m hpr]), QuadDiagonal.sI_mul,
    quad_sum0 m hpr _ _ (by rw [disc_scale m hpr a b c ha, hD]; lib_ring)]
  lib_int

/-- **#{(x, y) : y² = ax² + bx + c} = p − χ(a)** when a ≠ 0, b² ≠ 4ac. -/
theorem conic_points_a (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a c))) ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m)) (L m) = P m + -chi m a := by
  rw [sumK_ext LibInt.intR _ _ (fun x => QuadDiagonal.sq_count m hpr ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))), QuadDiagonal.sI_add, sum_one, quad_sum_a m hpr a b c ha hD]

theorem delta_scale (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b z t : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) :
    delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b z) t = delta LibInt.intR z ((ring (2 * m + 1 + 1)).mul (iv m b) t) := by
  have e : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  by_cases h : z = (ring (2 * m + 1 + 1)).mul (iv m b) t
  · rw [delta_one m _ _ h, delta_one m _ _ (by
      rw [h]
      calc (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul (iv m b) t) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m b) b) t := by lib_ring
        _ = t := by rw [e]; lib_ring)]
  · rw [delta_zero m _ _ h, delta_zero m _ _ (fun h' => h (by
      calc z = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m b) b) z := by rw [e]; lib_ring
        _ = (ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).mul b z) := by lib_ring
        _ = _ := by rw [h']))]

/-- **#{(x, y) : ax² + by² = c} = p − χ(−ab)** for a, b, c ≠ 0. -/
theorem binary_form (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) c) (L m)) (L m)
      = P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) := by
  have hib := iv_nz m hpr b hb
  have hpt : ∀ x y, delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) c
      = delta LibInt.intR ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero x) ((ring (2 * m + 1 + 1)).mul (iv m b) c))) := fun x y => by
    rw [← delta_sub, show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).neg c)
        = (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))))))) by
          have e : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
          symm
          calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m b) b) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)))))) := by lib_ring
            _ = _ := by rw [e]; lib_ring]
    by_cases hz : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)))))) = (ring (2 * m + 1 + 1)).zero
    · rw [hz, delta_one m _ _ (by lib_ring), delta_one m _ _ (by
        calc (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))))))) ((ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))))) := by lib_ring
          _ = _ := by rw [hz]; lib_ring)]
    · rw [delta_zero m _ _ (nzm m hpr _ _ hb hz), delta_zero m _ _ (fun e => hz (by rw [e]; lib_ring))]
  rw [sumK_ext LibInt.intR _ _ (fun x => by rw [sumK_ext LibInt.intR _ _ (hpt x), QuadDiagonal.sq_count m hpr])]
  rw [QuadDiagonal.sI_add, sum_one]
  have hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) ((ring (2 * m + 1 + 1)).mul (iv m b) c)))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) ((ring (2 * m + 1 + 1)).mul (iv m b) c))))
        = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m b) (iv m b)) ((ring (2 * m + 1 + 1)).mul a c)) by lib_ring]
    exact nzm m hpr _ _ (nzm m hpr _ _ (QuadDiagonal.two_ne m) (QuadDiagonal.two_ne m)) (nzm m hpr _ _ (nzm m hpr _ _ hib hib) (nzm m hpr _ _ ha hc))
  rw [quad_sum_a m hpr _ _ _ (nzm m hpr _ _ (negnz m _ hib) ha) hD]
  rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) ((ring (2 * m + 1 + 1)).mul (iv m b) (iv m b)) by
    have e : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
    symm
    calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).mul (iv m b) b))) := by lib_ring
      _ = _ := by rw [e]; lib_ring, chi_mul m hpr, chi_mul m hpr, chi_unit m hpr _ hib]
  lib_int

/-- **#{(x, y) : ax² + by² = 0} = p + (p − 1)χ(−ab)** for b ≠ 0. -/
theorem binary_form0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) (ring (2 * m + 1 + 1)).zero) (L m)) (L m)
      = P m + (P m + -1) * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) := by
  have hib := iv_nz m hpr b hb
  have e : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  have hpt : ∀ x y, delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) (ring (2 * m + 1 + 1)).zero
      = delta LibInt.intR ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) ((ring (2 * m + 1 + 1)).mul x x)) := fun x y => by
    have hS : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))
        = (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) ((ring (2 * m + 1 + 1)).mul x x)))) := by
      symm
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m b) b) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y)) := by lib_ring
        _ = _ := by rw [e]; lib_ring
    rw [hS, ← delta_sub m ((ring (2 * m + 1 + 1)).mul y y)]
    by_cases hz : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) ((ring (2 * m + 1 + 1)).mul x x))) = (ring (2 * m + 1 + 1)).zero
    · rw [hz, delta_one m _ _ (by lib_ring), delta_one m _ _ rfl]
    · rw [delta_zero m _ _ (nzm m hpr _ _ hb hz), delta_zero m _ _ hz]
  have hc : chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a) = chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) := by
    rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (iv m b)) a = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) ((ring (2 * m + 1 + 1)).mul (iv m b) (iv m b)) by
      symm
      calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (iv m b) ((ring (2 * m + 1 + 1)).mul (iv m b) b))) := by lib_ring
        _ = _ := by rw [e]; lib_ring, chi_mul m hpr, chi_mul m hpr (iv m b) (iv m b), chi_unit m hpr _ hib]
    lib_int
  rw [sumK_ext LibInt.intR _ (fun x => 1 * 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * 1 + (-chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (fun x => by
    rw [sumK_ext LibInt.intR _ _ (hpt x), QuadDiagonal.sq_count m hpr, chi_mul m hpr, hc, sq_delta m hpr]
    show 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * (1 + -1 * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) = _
    generalize chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) = t; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).zero = d; lib_int)]
  rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.add (LibInt.intR.mul (1 * 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * 1) 1) (LibInt.intR.mul (-chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) (delta LibInt.intR x (ring (2 * m + 1 + 1)).zero))) (fun x => by
    show _ = (1 * 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * 1) * 1 + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero; lib_int),
    sumK_add, ← mul_sumK, ← mul_sumK, sum_one, show sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero]
  show (1 * 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * 1) * P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * 1 = _
  lib_int

/-- **#{(x, y, z) : ax² + by² + cz² = d} = p² + pχ(−abcd)** for a, b, c ≠ 0 (any d). -/
theorem ternary_form (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c d : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun z => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) d) (L m)) (L m)) (L m)
      = P m * P m + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c d))) := by
  have hz : ∀ z, sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) d) (L m)) (L m)
      = (P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z)) d := fun z => by
    have hpt : ∀ x y, delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) d = delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z)))) := fun x y => by
      rw [← delta_sub m _ d, ← delta_sub m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z)))), show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).neg d)
        = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))))) by lib_ring]
    rw [sumK_ext LibInt.intR _ _ (fun x => sumK_ext LibInt.intR _ _ (hpt x) _)]
    by_cases h0 : (ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) = (ring (2 * m + 1 + 1)).zero
    · rw [h0, binary_form0 m hpr a b hb, delta_one m _ _ (by
        calc (ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z) = (ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))))) := by lib_ring
          _ = d := by rw [h0]; lib_ring)]
      lib_int
    · rw [binary_form m hpr a b _ ha hb h0, delta_zero m _ _ (fun e => h0 (by rw [e]; lib_ring))]
      lib_int
  rw [sumK_ext LibInt.intR _ _ hz]
  rw [sumK_ext LibInt.intR _ (fun z => LibInt.intR.add (LibInt.intR.mul (P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) 1) (LibInt.intR.mul (P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z)) d))) (fun z => by
    show _ = (P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) * 1 + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * _; lib_int), sumK_add, ← mul_sumK, ← mul_sumK, sum_one]
  have hcnt : sumK LibInt.intR (fun z => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z)) d) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).mul c d) := by
    rw [sumK_ext LibInt.intR _ _ (fun z => delta_scale m hpr c _ d hc), QuadDiagonal.sq_count m hpr, chi_mul m hpr, chi_iv m hpr c hc, ← chi_mul m hpr]
  rw [hcnt]
  rw [show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c d)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) ((ring (2 * m + 1 + 1)).mul c d) by lib_ring, chi_mul m hpr ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) ((ring (2 * m + 1 + 1)).mul c d)]
  show (P m + -chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b))) * P m + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a b)) * (1 + chi m ((ring (2 * m + 1 + 1)).mul c d)) = _
  lib_int

/-- **#{(x, y, z, w) : ax² + by² + cz² + dw² = e} = p³ − pχ(abcd)** for a, b, c, d, e ≠ 0. -/
theorem quaternary_form (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c d e : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hc : c ≠ (ring (2 * m + 1 + 1)).zero)
    (hd : d ≠ (ring (2 * m + 1 + 1)).zero) (he : e ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun w => sumK LibInt.intR (fun z => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) e) (L m)) (L m)) (L m)) (L m)
      = P m * P m * P m + -(P m * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c d))) := by
  have hw : ∀ w, sumK LibInt.intR (fun z => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) e) (L m)) (L m)) (L m)
      = P m * P m + P m * (chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) * chi m ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))))) := fun w => by
    have hpt : ∀ z x y, delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) e = delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))) := fun z x y => by
      rw [← delta_sub m _ e, ← delta_sub m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))), show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) ((ring (2 * m + 1 + 1)).neg e)
        = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))))) by lib_ring]
    rw [sumK_ext LibInt.intR _ _ (fun z => sumK_ext LibInt.intR _ _ (fun x => sumK_ext LibInt.intR _ _ (hpt z x) _) _), ternary_form m hpr a b c _ ha hb hc,
      show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))) by lib_ring, chi_mul m hpr ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c))]
  rw [sumK_ext LibInt.intR _ (fun w => LibInt.intR.add (LibInt.intR.mul (P m * P m) 1) (LibInt.intR.mul (P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c))) (chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg d) ((ring (2 * m + 1 + 1)).mul w w)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero w) e))))) (fun w => by
      rw [hw w, show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg d) ((ring (2 * m + 1 + 1)).mul w w)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero w) e) = (ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) by lib_ring]
      show _ = P m * P m * 1 + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) * chi m ((ring (2 * m + 1 + 1)).add e ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))); lib_int),
    sumK_add, ← mul_sumK, ← mul_sumK, sum_one,
    quad_sum_a m hpr _ _ _ (negnz m _ hd) (by
      rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg d) e))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul d e) by lib_ring]
      exact nzm m hpr _ _ (nzm m hpr _ _ (QuadDiagonal.two_ne m) (QuadDiagonal.two_ne m)) (nzm m hpr _ _ hd he))]
  rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c d) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) ((ring (2 * m + 1 + 1)).neg d) by lib_ring, chi_mul m hpr ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) ((ring (2 * m + 1 + 1)).neg d)]
  show P m * P m * P m + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) * -chi m ((ring (2 * m + 1 + 1)).neg d) = _
  lib_int

/-- **#{(x, y, z, w) : ax² + by² + cz² + dw² = 0} = p³ + (p² − p)χ(abcd)** for a, b, c, d ≠ 0. -/
theorem quaternary_form0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c d : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hc : c ≠ (ring (2 * m + 1 + 1)).zero)
    (hd : d ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun w => sumK LibInt.intR (fun z => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) (ring (2 * m + 1 + 1)).zero) (L m)) (L m)) (L m)) (L m)
      = P m * P m * P m + (P m * P m + -(P m)) * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c d)) := by
  have hw : ∀ w, sumK LibInt.intR (fun z => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) (ring (2 * m + 1 + 1)).zero) (L m)) (L m)) (L m)
      = P m * P m + P m * (chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))) := fun w => by
    have hpt : ∀ z x y, delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) (ring (2 * m + 1 + 1)).zero = delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) := fun z x y => by
      rw [← delta_sub m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))), show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul z z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)) by lib_ring]
    rw [sumK_ext LibInt.intR _ _ (fun z => sumK_ext LibInt.intR _ _ (fun x => sumK_ext LibInt.intR _ _ (hpt z x) _) _), ternary_form m hpr a b c _ ha hb hc,
      show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))) by lib_ring, chi_mul m hpr ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c))]
  rw [sumK_ext LibInt.intR _ (fun w => LibInt.intR.add (LibInt.intR.mul (P m * P m) 1) (LibInt.intR.mul (P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c))) (chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg d) ((ring (2 * m + 1 + 1)).mul w w)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero w) (ring (2 * m + 1 + 1)).zero))))) (fun w => by
      rw [hw w, show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg d) ((ring (2 * m + 1 + 1)).mul w w)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero w) (ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w)) by lib_ring]
      show _ = P m * P m * 1 + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul w w))); lib_int),
    sumK_add, ← mul_sumK, ← mul_sumK, sum_one, quad_sum_a0 m hpr _ _ _ (negnz m _ hd) (by lib_ring)]
  rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) ((ring (2 * m + 1 + 1)).mul c d) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) ((ring (2 * m + 1 + 1)).neg d) by lib_ring, chi_mul m hpr ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) ((ring (2 * m + 1 + 1)).neg d)]
  show P m * P m * P m + P m * chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a b) c)) * ((P m + -1) * chi m ((ring (2 * m + 1 + 1)).neg d)) = _
  lib_int

end PencilClosed

#print axioms PencilClosed.nzm
#print axioms PencilClosed.negnz
#print axioms PencilClosed.chi_unit
#print axioms PencilClosed.chi_iv
#print axioms PencilClosed.sum_y2c
#print axioms PencilClosed.delta_sub
#print axioms PencilClosed.iv_nz
#print axioms PencilClosed.quad_count
#print axioms PencilClosed.conic_count
#print axioms PencilClosed.diag_count
#print axioms PencilClosed.split
#print axioms PencilClosed.inner_eq
#print axioms PencilClosed.N_closed
#print axioms PencilClosed.pencil_closed
#print axioms PencilClosed.cube_pw
#print axioms PencilClosed.pencil_zero
#print axioms PencilClosed.pencil_zero_all
#print axioms PencilClosed.quad_shift
#print axioms PencilClosed.disc4
#print axioms PencilClosed.quad_sum
#print axioms PencilClosed.quad_sum0
#print axioms PencilClosed.conic_points
#print axioms PencilClosed.conic_points0
#print axioms PencilClosed.scale_q
#print axioms PencilClosed.disc_scale
#print axioms PencilClosed.quad_sum_a
#print axioms PencilClosed.quad_sum_a0
#print axioms PencilClosed.conic_points_a
#print axioms PencilClosed.delta_scale
#print axioms PencilClosed.binary_form
#print axioms PencilClosed.binary_form0
#print axioms PencilClosed.ternary_form
#print axioms PencilClosed.quaternary_form
#print axioms PencilClosed.quaternary_form0
