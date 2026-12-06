/-
  lang/PencilMoment — T43, cycle 296: the second moment of the traces of the pencil b ↦ y² = x³ + ax + b, every odd p.

  p = 2m + 3, W(a, b) = Σ_x χ(x³ + ax + b) (QuadTwist), u(x) = x³ + ax.
    sq_expand       W(a, b)² = Σ_x Σ_y χ((b + u(x))(b + u(y)))
    pencil_moment   Σ_b W(a, b)² = −p² + p · #{(x, y) : u(x) = u(y)}
    inner_a         Σ_a δ(x³ + ax, y³ + ay) = 1 + (p − 1)δ(x, y)
    birch_moment2   Σ_a Σ_b W(a, b)² = p³ − p²                        (Birch's second moment)
    birch_moment3   Σ_a Σ_b W(a, b)³ = 0                              ((a, b) ↦ (t²a, t³b), χ(t) = −1)
    birch_odd       Σ_a Σ_b W(a, b)^(2k+1) = 0 for every k
    sum_a           Σ_a W(a, b) = p χ(b)
    pencil_cov      Σ_b W(a, b) W(a', b) = −p² + p · #{(x, y) : x³ + ax = y³ + a'y}
    sum_a_sq        Σ_b (Σ_a W(a, b))² = p²(p − 1)
  (JacobMoment.inner: Σ_b χ((b + s)(b + t)) = −1 + p δ(s, t).) With sum_b (Σ_b W = 0) this is the variance of a_p over the pencil.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.QuadTwist
import W1.lang.JacobMoment
import W1.lang.JacobiNorm

namespace PencilMoment

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal QuadTwist JacobMoment

variable (m : Nat)

def u (a x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x)

theorem W_eq (a b : Zp (2 * m + 1 + 1)) : W m a b = sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add b (u m a x))) (L m) :=
  sumK_ext LibInt.intR _ _ (fun x => by unfold u; rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b)
    = (ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x)) by lib_ring]) _

theorem sq_expand (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) :
    W m a b * W m a b = sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add b (u m a x)) ((ring (2 * m + 1 + 1)).add b (u m a y)))) (L m)) (L m) := by
  rw [W_eq]
  show LibInt.intR.mul _ _ = _
  rw [sumK_mul]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    rw [mul_sumK]
    exact sumK_ext LibInt.intR _ _ (fun y => (chi_mul m hpr _ _).symm) _) _

theorem sum_lin (c s : Int) (f : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun y => c + s * f y) (L m) = c * P m + s * sumK LibInt.intR f (L m) := by
  rw [sumK_ext LibInt.intR _ (fun y => LibInt.intR.add (LibInt.intR.mul c 1) (LibInt.intR.mul s (f y))) (fun y => by show _ = c * 1 + s * f y; lib_int),
    sumK_add, ← mul_sumK, ← mul_sumK, sum_one]
  rfl

/-- **Second moment over the pencil**: Σ_b W(a, b)² = −p² + p · #{(x, y) : x³ + ax = y³ + ay}. -/
theorem pencil_moment (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun b => W m a b * W m a b) (L m)
      = -(P m * P m) + P m * sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a y)) (L m)) (L m) := by
  rw [sumK_ext LibInt.intR _ _ (sq_expand m hpr a)]
  rw [← sumK_swap LibInt.intR (fun x b => sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add b (u m a x)) ((ring (2 * m + 1 + 1)).add b (u m a y)))) (L m))]
  rw [sumK_ext LibInt.intR _ (fun x => sumK LibInt.intR (fun y => -1 + P m * delta LibInt.intR (u m a x) (u m a y)) (L m)) (fun x => by
    rw [← sumK_swap LibInt.intR (fun y b => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add b (u m a x)) ((ring (2 * m + 1 + 1)).add b (u m a y))))]
    exact sumK_ext LibInt.intR _ _ (fun y => inner m hpr _ _) _)]
  rw [sumK_ext LibInt.intR _ _ (fun x => sum_lin m (-1) (P m) _), sum_lin]
  lib_int

theorem nz2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul x y = (ring (2 * m + 1 + 1)).zero) : x = (ring (2 * m + 1 + 1)).zero ∨ y = (ring (2 * m + 1 + 1)).zero :=
  nozd (2 * m + 1) hpr _ _ h

/-- For x ≠ y, x³ + ax = y³ + ay exactly when a = −(x² + xy + y²). -/
theorem inner_a (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun a => delta LibInt.intR (u m a x) (u m a y)) (L m) = 1 + (P m + -1) * delta LibInt.intR y x := by
  by_cases hxy : y = x
  · rw [hxy, sumK_ext LibInt.intR _ (fun _ => (1 : Int)) (fun a => delta_one m _ _ rfl), sum_one, delta_one m _ _ rfl]; lib_int
  · rw [delta_zero m _ _ hxy]
    have hs : ∀ a, delta LibInt.intR (u m a x) (u m a y) = delta LibInt.intR ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x y) ((ring (2 * m + 1 + 1)).mul y y)))) (ring (2 * m + 1 + 1)).zero := fun a => by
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
    rw [sumK_ext LibInt.intR _ _ hs, sum_delta_shift]; lib_int

/-- **Birch's second moment**: Σ_a Σ_b (Σ_x χ(x³ + ax + b))² = p³ − p², every odd p. -/
theorem birch_moment2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * W m a b) (L m)) (L m) = P m * P m * P m + -(P m * P m) := by
  rw [sumK_ext LibInt.intR _ _ (fun a => pencil_moment m hpr a)]
  rw [show (fun a => -(P m * P m) + P m * sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a y)) (L m)) (L m))
      = (fun a => -(P m * P m) + P m * sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a y)) (L m)) (L m)) from rfl,
    sum_lin]
  rw [sumK_swap LibInt.intR (fun a x => sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a y)) (L m))]
  rw [sumK_ext LibInt.intR _ (fun x => sumK LibInt.intR (fun y => 1 + (P m + -1) * delta LibInt.intR y x) (L m)) (fun x => by
    rw [sumK_swap LibInt.intR (fun a y => delta LibInt.intR (u m a x) (u m a y))]
    exact sumK_ext LibInt.intR _ _ (fun y => inner_a m hpr x y) _)]
  rw [sumK_ext LibInt.intR _ (fun _ => 1 * P m + (P m + -1) * 1) (fun x => by rw [sum_lin, show sumK LibInt.intR (fun y => delta LibInt.intR y x) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR x])]
  rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.mul (1 * P m + (P m + -1) * 1) 1) (fun _ => by show (1 * P m + (P m + -1) * 1 : Int) = (1 * P m + (P m + -1) * 1) * 1; lib_int), ← mul_sumK, sum_one]
  show -(P m * P m) * P m + P m * ((1 * P m + (P m + -1) * 1) * P m) = _
  lib_int

/-- **Birch's third moment vanishes**: Σ_a Σ_b (Σ_x χ(x³ + ax + b))³ = 0 (twist by a non-residue). -/
theorem birch_moment3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * W m a b * W m a b) (L m)) (L m) = 0 := by
  match exists_nonres m hpr with
  | ⟨t, ht0, ht⟩ =>
    have nz : ∀ x y : Zp (2 * m + 1 + 1), x ≠ (ring (2 * m + 1 + 1)).zero → y ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).mul x y ≠ (ring (2 * m + 1 + 1)).zero := fun x y hx hy e => by
      cases nz2 m hpr _ _ e with
      | inl h => exact hx h
      | inr h => exact hy h
    have h2 := nz _ _ ht0 ht0
    have h3 := nz _ _ ht0 h2
    have hneg : sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * W m a b * W m a b) (L m)) (L m)
        = LibInt.intR.mul (-1) (sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * W m a b * W m a b) (L m)) (L m)) := by
      calc _ = sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b) * W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b) * W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b)) (L m)) (L m) := by
            rw [← reindex_mul m hpr ((ring (2 * m + 1 + 1)).mul t t) h2 (fun a => sumK LibInt.intR (fun b => W m a b * W m a b * W m a b) (L m))]
            exact sumK_ext LibInt.intR _ _ (fun a => (reindex_mul m hpr ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) h3
              (fun b => W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) b * W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) b * W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) b)).symm) _
        _ = _ := by
          rw [mul_sumK]
          exact sumK_ext LibInt.intR _ _ (fun a => by
            rw [mul_sumK]
            exact sumK_ext LibInt.intR _ _ (fun b => by
              rw [quad_twist m hpr a b t ht0, ht]
              show (-1 * W m a b) * (-1 * W m a b) * (-1 * W m a b) = -1 * (W m a b * W m a b * W m a b)
              lib_int) _) _
    exact JacobiNorm.int_cancel _ _ 1 (by
      have e : ∀ X : Int, X = LibInt.intR.mul (-1) X → X * Int.ofNat (1 + 1) = 0 * Int.ofNat (1 + 1) := fun X hX => by
        calc X * Int.ofNat (1 + 1) = X + X := by show X * 2 = X + X; lib_int
          _ = X + -1 * X := by
            have : X = -1 * X := hX
            rw [← this]
          _ = 0 * Int.ofNat (1 + 1) := by show X + -1 * X = 0 * 2; lib_int
      exact e _ hneg)

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * ipow x k

/-- **Every odd Birch moment vanishes**: Σ_a Σ_b (Σ_x χ(x³ + ax + b))^(2k+1) = 0. -/
theorem birch_odd (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Nat) :
    sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * ipow (W m a b * W m a b) k) (L m)) (L m) = 0 := by
  match exists_nonres m hpr with
  | ⟨t, ht0, ht⟩ =>
    have nz : ∀ x y : Zp (2 * m + 1 + 1), x ≠ (ring (2 * m + 1 + 1)).zero → y ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).mul x y ≠ (ring (2 * m + 1 + 1)).zero := fun x y hx hy e => by
      cases nz2 m hpr _ _ e with
      | inl h => exact hx h
      | inr h => exact hy h
    have h2 := nz _ _ ht0 ht0
    have h3 := nz _ _ ht0 h2
    have hneg : sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * ipow (W m a b * W m a b) k) (L m)) (L m)
        = LibInt.intR.mul (-1) (sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m a b * ipow (W m a b * W m a b) k) (L m)) (L m)) := by
      calc _ = sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b) * ipow (W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b) * W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b)) k) (L m)) (L m) := by
            rw [← reindex_mul m hpr ((ring (2 * m + 1 + 1)).mul t t) h2 (fun a => sumK LibInt.intR (fun b => W m a b * ipow (W m a b * W m a b) k) (L m))]
            exact sumK_ext LibInt.intR _ _ (fun a => (reindex_mul m hpr ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) h3
              (fun b => W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) b * ipow (W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) b * W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) b) k)).symm) _
        _ = _ := by
          rw [mul_sumK]
          exact sumK_ext LibInt.intR _ _ (fun a => by
            rw [mul_sumK]
            exact sumK_ext LibInt.intR _ _ (fun b => by
              rw [quad_twist m hpr a b t ht0, ht]
              rw [show (-1 * W m a b) * (-1 * W m a b) = W m a b * W m a b by lib_int]
              show -1 * W m a b * ipow (W m a b * W m a b) k = -1 * (W m a b * ipow (W m a b * W m a b) k)
              lib_int) _) _
    exact JacobiNorm.int_cancel _ _ 1 (by
      have e : ∀ X : Int, X = LibInt.intR.mul (-1) X → X * Int.ofNat (1 + 1) = 0 * Int.ofNat (1 + 1) := fun X hX => by
        calc X * Int.ofNat (1 + 1) = X + X := by show X * 2 = X + X; lib_int
          _ = X + -1 * X := by
            have : X = -1 * X := hX
            rw [← this]
          _ = 0 * Int.ofNat (1 + 1) := by show X + -1 * X = 0 * 2; lib_int
      exact e _ hneg)

/-- **Summing over a**: Σ_a Σ_x χ(x³ + ax + b) = p χ(b) (only x = 0 survives). -/
theorem sum_a (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b : Zp (2 * m + 1 + 1)) : sumK LibInt.intR (fun a => W m a b) (L m) = P m * chi m b := by
  unfold W
  rw [sumK_swap LibInt.intR (fun a x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b)))]
  have h : ∀ x, sumK LibInt.intR (fun a => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b))) (L m)
      = LibInt.intR.mul (P m * chi m b) (delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) := fun x => by
    by_cases hx : x = (ring (2 * m + 1 + 1)).zero
    · rw [hx, delta_one m _ _ rfl]
      rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.mul (chi m b) 1) (fun a => by
        rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a (ring (2 * m + 1 + 1)).zero) b) = b by lib_ring]
        show _ = chi m b * 1; lib_int), ← mul_sumK, sum_one]
      show chi m b * P m = P m * chi m b * 1; lib_int
    · rw [delta_zero m _ _ hx]
      rw [sumK_ext LibInt.intR _ (fun a => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) b))) (fun a => by
        rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x a) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) b) by lib_ring]),
        reindex_mul m hpr x hx (fun y => chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) b))),
        shift_sum m (chi m), show sumK LibInt.intR (chi m) (L m) = 0 from chi_sum m hpr]
      show (0 : Int) = P m * chi m b * 0; lib_int
  rw [sumK_ext LibInt.intR _ _ h, ← mul_sumK, show sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero]
  show P m * chi m b * 1 = _; lib_int

theorem cov_expand (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a a' b : Zp (2 * m + 1 + 1)) :
    W m a b * W m a' b = sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add b (u m a x)) ((ring (2 * m + 1 + 1)).add b (u m a' y)))) (L m)) (L m) := by
  rw [W_eq, W_eq]
  show LibInt.intR.mul _ _ = _
  rw [sumK_mul]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    rw [mul_sumK]
    exact sumK_ext LibInt.intR _ _ (fun y => (chi_mul m hpr _ _).symm) _) _

/-- **Covariance over the pencil**: Σ_b W(a, b) W(a', b) = −p² + p · #{(x, y) : x³ + ax = y³ + a'y}. -/
theorem pencil_cov (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a a' : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun b => W m a b * W m a' b) (L m)
      = -(P m * P m) + P m * sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => delta LibInt.intR (u m a x) (u m a' y)) (L m)) (L m) := by
  rw [sumK_ext LibInt.intR _ _ (cov_expand m hpr a a')]
  rw [← sumK_swap LibInt.intR (fun x b => sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add b (u m a x)) ((ring (2 * m + 1 + 1)).add b (u m a' y)))) (L m))]
  rw [sumK_ext LibInt.intR _ (fun x => sumK LibInt.intR (fun y => -1 + P m * delta LibInt.intR (u m a x) (u m a' y)) (L m)) (fun x => by
    rw [← sumK_swap LibInt.intR (fun y b => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add b (u m a x)) ((ring (2 * m + 1 + 1)).add b (u m a' y))))]
    exact sumK_ext LibInt.intR _ _ (fun y => inner m hpr _ _) _)]
  rw [sumK_ext LibInt.intR _ _ (fun x => sum_lin m (-1) (P m) _), sum_lin]
  lib_int

/-- **Σ_b (Σ_a W(a, b))² = p²(p − 1).** -/
theorem sum_a_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun b => sumK LibInt.intR (fun a => W m a b) (L m) * sumK LibInt.intR (fun a => W m a b) (L m)) (L m) = P m * P m * P m + -(P m * P m) := by
  rw [sumK_ext LibInt.intR _ (fun b => -(P m * P m) * delta LibInt.intR b (ring (2 * m + 1 + 1)).zero + P m * P m) (fun b => by
    rw [sum_a m hpr b]
    show P m * chi m b * (P m * chi m b) = _
    rw [show P m * chi m b * (P m * chi m b) = P m * P m * (chi m b * chi m b) by lib_int, ← chi_mul m hpr, sq_delta m hpr]
    show P m * P m * (1 + -1 * delta LibInt.intR b (ring (2 * m + 1 + 1)).zero) = -(P m * P m) * delta LibInt.intR b (ring (2 * m + 1 + 1)).zero + P m * P m
    lib_int)]
  rw [sumK_ext LibInt.intR _ (fun b => LibInt.intR.add (LibInt.intR.mul (-(P m * P m)) (delta LibInt.intR b (ring (2 * m + 1 + 1)).zero)) (LibInt.intR.mul (P m * P m) 1)) (fun b => by
    show _ = -(P m * P m) * delta LibInt.intR b (ring (2 * m + 1 + 1)).zero + P m * P m * 1; lib_int), sumK_add, ← mul_sumK, ← mul_sumK, sum_one,
    show sumK LibInt.intR (fun b => delta LibInt.intR b (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero]
  show -(P m * P m) * 1 + P m * P m * P m = _
  lib_int

end PencilMoment

#print axioms PencilMoment.W_eq
#print axioms PencilMoment.sq_expand
#print axioms PencilMoment.sum_lin
#print axioms PencilMoment.pencil_moment
#print axioms PencilMoment.nz2
#print axioms PencilMoment.inner_a
#print axioms PencilMoment.birch_moment2
#print axioms PencilMoment.birch_moment3
#print axioms PencilMoment.birch_odd
#print axioms PencilMoment.sum_a
#print axioms PencilMoment.cov_expand
#print axioms PencilMoment.pencil_cov
#print axioms PencilMoment.sum_a_sq
