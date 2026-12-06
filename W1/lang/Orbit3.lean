/-
  lang/Orbit3 — T43, cycle 355: counting orbits of an order-3 map by sums, and the law for −3 by counting.

    min3            for pairwise distinct a, b, c ∈ ℕ exactly one is the smallest
    orbit3          τ³ = id, H∘τ = H, H vanishes on fixed points ⟹ Σ_x H(x) = 3·Σ_x H(x)[x is the least of its orbit]
    mobius_count    τ(x) = 1/(1 − x) on 𝔽_p ∖ {0, 1}: p − 2 − #{x² − x + 1 = 0} ≡ 0 (mod 3), i.e. 3 | p − 3 − χ(−3)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.LegendreFour

namespace Orbit3

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal QuadTwist JacobMoment PencilMoment PencilClosed LegendreMoment LegendreFour
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

/-- [a is the least of a, b, c] -/
def least (a b c : Nat) : Int := if a < b then (if a < c then 1 else 0) else 0

theorem min3 (a b c : Nat) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : least a b c + least b c a + least c a b = 1 := by
  unfold least
  cases Nat.lt_or_ge a b with
  | inl h1 =>
    cases Nat.lt_or_ge b c with
    | inl h2 =>
      rw [ite_pos' _ _ h1, ite_pos' _ _ (Nat.lt_trans h1 h2), ite_pos' _ _ h2, ite_neg' _ _ (fun h => Nat.lt_asymm h h1),
        ite_neg' _ _ (fun h => Nat.lt_asymm h (Nat.lt_trans h1 h2))]; rfl
    | inr h2 =>
      have h2' : c < b := Nat.lt_of_le_of_ne h2 (fun e => hbc e.symm)
      cases Nat.lt_or_ge a c with
      | inl h3 =>
        rw [ite_pos' _ _ h1, ite_pos' _ _ h3, ite_neg' _ _ (fun h => Nat.lt_asymm h h2'), ite_neg' _ _ (fun h => Nat.lt_asymm h h3)]; rfl
      | inr h3 =>
        have h3' : c < a := Nat.lt_of_le_of_ne h3 hca
        rw [ite_pos' _ _ h1, ite_neg' _ _ (fun h => Nat.lt_asymm h h3'), ite_neg' _ _ (fun h => Nat.lt_asymm h h2'), ite_pos' _ _ h3', ite_pos' _ _ h2']; rfl
  | inr h1 =>
    have h1' : b < a := Nat.lt_of_le_of_ne h1 (fun e => hab e.symm)
    cases Nat.lt_or_ge b c with
    | inl h2 =>
      rw [ite_neg' _ _ (fun h => Nat.lt_asymm h h1'), ite_pos' _ _ h2, ite_pos' _ _ h1', ite_neg' _ _ (fun h => Nat.lt_asymm h h2)]
      by_cases hc : c < a
      · rw [ite_pos' _ _ hc]; rfl
      · rw [ite_neg' _ _ hc]; rfl
    | inr h2 =>
      have h2' : c < b := Nat.lt_of_le_of_ne h2 (fun e => hbc e.symm)
      rw [ite_neg' _ _ (fun h => Nat.lt_asymm h h1'), ite_neg' _ _ (fun h => Nat.lt_asymm h h2'), ite_pos' _ _ (Nat.lt_trans h2' h1'), ite_pos' _ _ h2']; rfl

def Lst (sg : Zp (2 * m + 1 + 1) → Zp (2 * m + 1 + 1)) (x : Zp (2 * m + 1 + 1)) : Int := least x.val (sg x).val (sg (sg x)).val

/-- **Orbits of an order-3 map**: Σ_x H(x) = 3·Σ_x H(x)·[x least in its orbit], when τ³ = id, H∘τ = H and H = 0 at fixed points. -/
theorem orbit3 (sg : Zp (2 * m + 1 + 1) → Zp (2 * m + 1 + 1)) (h3 : ∀ x, sg (sg (sg x)) = x) (H : Zp (2 * m + 1 + 1) → Int)
    (hH : ∀ x, H (sg x) = H x) (hfix : ∀ x, sg x = x → H x = 0) :
    sumK LibInt.intR H (L m) = 3 * sumK LibInt.intR (fun x => H x * Lst m sg x) (L m) := by
  have hpt : ∀ x, H x = H x * Lst m sg x + H x * Lst m sg (sg x) + H x * Lst m sg (sg (sg x)) := fun x => by
    by_cases hx : sg x = x
    · rw [hfix x hx]; generalize Lst m sg x = u; generalize Lst m sg (sg x) = v; generalize Lst m sg (sg (sg x)) = w; lib_int
    · have h2 : sg (sg x) ≠ x := fun e => hx (by
        calc sg x = sg (sg (sg x)) := by rw [e]
          _ = x := h3 x)
      have h12 : sg (sg x) ≠ sg x := fun e => h2 (by
        have : x = sg (sg x) := by
          calc x = sg (sg (sg x)) := (h3 x).symm
            _ = sg (sg x) := by rw [e]; exact e
        exact this.symm)
      have val_ne : ∀ a b : Zp (2 * m + 1 + 1), a ≠ b → a.val ≠ b.val := fun a b h e => h (Subtype.ext e)
      have hm := min3 x.val (sg x).val (sg (sg x)).val (val_ne _ _ (fun e => hx e.symm)) (val_ne _ _ (fun e => h12 e.symm)) (val_ne _ _ h2)
      have e1 : Lst m sg (sg x) = least (sg x).val (sg (sg x)).val x.val := by unfold Lst; rw [h3]
      have e2 : Lst m sg (sg (sg x)) = least (sg (sg x)).val x.val (sg x).val := by unfold Lst; rw [h3]
      rw [e1, e2]
      unfold Lst
      calc H x = H x * (least x.val (sg x).val (sg (sg x)).val + least (sg x).val (sg (sg x)).val x.val + least (sg (sg x)).val x.val (sg x).val) := by
            rw [hm]; generalize H x = h; lib_int
        _ = _ := by
            generalize H x = h; generalize least x.val (sg x).val (sg (sg x)).val = u
            generalize least (sg x).val (sg (sg x)).val x.val = v; generalize least (sg (sg x)).val x.val (sg x).val = w; lib_int
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, QuadDiagonal.sI_add]
  have r1 : sumK LibInt.intR (fun x => H x * Lst m sg (sg x)) (L m) = sumK LibInt.intR (fun x => H x * Lst m sg x) (L m) := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR (L m) (QuadDiagonal.hcomp m) sg (fun y => sg (sg y)) h3 (fun y => h3 y) (fun y => H y * Lst m sg y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lst m sg (sg x) = H (sg x) * Lst m sg (sg x); rw [hH]) _
  have r2 : sumK LibInt.intR (fun x => H x * Lst m sg (sg (sg x))) (L m) = sumK LibInt.intR (fun x => H x * Lst m sg x) (L m) := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR (L m) (QuadDiagonal.hcomp m) (fun y => sg (sg y)) sg (fun y => h3 y) h3 (fun y => H y * Lst m sg y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lst m sg (sg (sg x)) = H (sg (sg x)) * Lst m sg (sg (sg x)); rw [hH, hH]) _
  rw [r1, r2]
  generalize sumK LibInt.intR (fun x => H x * Lst m sg x) (L m) = S
  lib_int

/-- τ(x) = 1/(1 − x) on 𝔽_p ∖ {0, 1}, identity on {0, 1}. -/
def tau (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) :=
  if x = (ring (2 * m + 1 + 1)).zero then x else if x = (ring (2 * m + 1 + 1)).one then x else iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))

theorem one_ne : ((ring (2 * m + 1 + 1)).one : Zp (2 * m + 1 + 1)) ≠ (ring (2 * m + 1 + 1)).zero := PowerSum.one_ne_zero' (2 * m + 1)

theorem sub_ne (x : Zp (2 * m + 1 + 1)) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x) ≠ (ring (2 * m + 1 + 1)).zero := fun e => h1 (by
  calc x = (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) := by rw [e]; lib_ring
    _ = (ring (2 * m + 1 + 1)).one := by lib_ring)

theorem tau_gen (x : Zp (2 * m + 1 + 1)) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : tau m x = iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) := by
  unfold tau; rw [ite_neg' _ _ h0, ite_neg' _ _ h1]

theorem tau_ne0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : tau m x ≠ (ring (2 * m + 1 + 1)).zero := by
  rw [tau_gen m x h0 h1]; exact iv_nz m hpr _ (sub_ne m x h1)

theorem tau_ne1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) (h0 : x ≠ (ring (2 * m + 1 + 1)).zero) (h1 : x ≠ (ring (2 * m + 1 + 1)).one) : tau m x ≠ (ring (2 * m + 1 + 1)).one := by
  rw [tau_gen m x h0 h1]; intro e
  have := iv_mul_self m hpr _ (sub_ne m x h1)
  rw [e] at this
  exact h0 (by calc x = (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).zero := by rw [this]; lib_ring)

theorem tau3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) : tau m (tau m (tau m x)) = x := by
  by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
  · have : tau m x = x := by unfold tau; rw [ite_pos' _ _ h0]
    rw [this, this, this]
  by_cases h1 : x = (ring (2 * m + 1 + 1)).one
  · have : tau m x = x := by unfold tau; rw [ite_neg' _ _ h0, ite_pos' _ _ h1]
    rw [this, this, this]
  have y0 := tau_ne0 m hpr x h0 h1
  have y1 := tau_ne1 m hpr x h0 h1
  have z0 := tau_ne0 m hpr _ y0 y1
  have z1 := tau_ne1 m hpr _ y0 y1
  rw [tau_gen m _ z0 z1, tau_gen m _ y0 y1, tau_gen m x h0 h1]
  have ex : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x h0
  have eu : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ (sub_ne m x h1)
  -- 1 − 1/(1 − x) = −x/(1 − x)
  have s1 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).neg (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)))) := by rw [eu]
      _ = _ := by lib_ring
  rw [s1, inv_mul, inv_inv m hpr]
  -- 1 − (1/(−x))(1 − x) = 1/x
  have s2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).neg x)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)))) = iv m x := by
    rw [show (ring (2 * m + 1 + 1)).neg x = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x by lib_ring, inv_mul,
      show iv m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one by
        have e1 := iv_mul_self m hpr _ (negnz m _ (one_ne m))
        calc iv m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by lib_ring
          _ = _ := by rw [e1]]
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (iv m x) x) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) := by
          rw [ex]; lib_ring
      _ = iv m x := by lib_ring
  rw [s2, inv_inv m hpr]

theorem fix_iff (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) : tau m (tau m x) = tau m x → tau m x = x := fun e => by
  calc tau m x = tau m (tau m (tau m x)) := by rw [e, e]
    _ = x := tau3 m hpr x

theorem tau_fixed (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * delta LibInt.intR (tau m x) x = delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero := by
  by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
  · rw [h0, delta_one m _ _ rfl, delta_zero m _ _ (one_ne m).symm, delta_zero m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero (fun e => one_ne m (by
        calc (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := e))]
    generalize delta LibInt.intR (tau m (ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).zero = d; lib_int
  by_cases h1 : x = (ring (2 * m + 1 + 1)).one
  · rw [h1, delta_zero m _ _ (one_ne m), delta_one m _ _ rfl, delta_zero m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero (fun e => one_ne m (by
        calc (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).zero := e))]
    generalize delta LibInt.intR (tau m (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one = d; lib_int
  rw [delta_zero m _ _ h0, delta_zero m _ _ h1, tau_gen m x h0 h1]
  have eu : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ (sub_ne m x h1)
  by_cases h : iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) = x
  · rw [delta_one m _ _ h, delta_one m _ _ (by
      calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)))) := by rw [h]
        _ = (ring (2 * m + 1 + 1)).zero := by rw [eu]; lib_ring)]; rfl
  · rw [delta_zero m _ _ h, delta_zero m _ _ (fun e => h (by
      have e2 : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) = (ring (2 * m + 1 + 1)).one := by
        calc _ = (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x) (ring (2 * m + 1 + 1)).one))) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
      calc iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x)) = (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) := by rw [e2]; lib_ring
        _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg x))) := by lib_ring
        _ = x := by rw [eu]; lib_ring))]; rfl

/-- **The law for −3 by counting orbits**: p − 3 − χ(−3) ≡ 0 (mod 3) (τ(x) = 1/(1 − x) has order 3 on 𝔽_p ∖ {0, 1}). -/
theorem mobius_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∃ k : Int, P m + -3 + -(chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) = 3 * k := by
  let H : Zp (2 * m + 1 + 1) → Int := fun x => (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR (tau m x) x))
  have hH : ∀ x, H (tau m x) = H x := fun x => by
    show (1 + -(delta LibInt.intR (tau m x) (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR (tau m x) (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR (tau m (tau m x)) (tau m x)))
      = (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR (tau m x) x))
    by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
    · have : tau m x = x := by unfold tau; rw [ite_pos' _ _ h0]
      rw [this, this]
    by_cases h1 : x = (ring (2 * m + 1 + 1)).one
    · have : tau m x = x := by unfold tau; rw [ite_neg' _ _ h0, ite_pos' _ _ h1]
      rw [this, this]
    rw [delta_zero m _ _ h0, delta_zero m _ _ h1, delta_zero m _ _ (tau_ne0 m hpr x h0 h1), delta_zero m _ _ (tau_ne1 m hpr x h0 h1)]
    by_cases hf : tau m x = x
    · rw [hf, hf]
    · rw [delta_zero m _ _ hf, delta_zero m _ _ (fun e => hf (fix_iff m hpr x e))]
  have hfix : ∀ x, tau m x = x → H x = 0 := fun x e => by
    show (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR (tau m x) x)) = 0
    rw [delta_one m _ _ e]; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).zero = u; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).one = v; lib_int
  have ho := orbit3 m (tau m) (tau3 m hpr) H hH hfix
  have hval : sumK LibInt.intR H (L m) = P m + -3 + -(chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) := by
    rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.add (LibInt.intR.mul 1 1) (LibInt.intR.add (LibInt.intR.mul (-1) (delta LibInt.intR x (ring (2 * m + 1 + 1)).zero)) (LibInt.intR.add (LibInt.intR.mul (-1) (delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) (LibInt.intR.mul (-1) (delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero))))) (fun x => by
      show (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR (tau m x) x)) = _
      rw [show (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR (tau m x) x))
          = (1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) + -((1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) * delta LibInt.intR (tau m x) x) by
            generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).zero = u; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).one = v; generalize delta LibInt.intR (tau m x) x = w; lib_int,
        tau_fixed m hpr x]
      show _ = 1 * 1 + (-1 * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero + (-1 * delta LibInt.intR x (ring (2 * m + 1 + 1)).one + -1 * delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero))
      generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).zero = u; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).one = v; generalize delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).zero = w; lib_int)]
    rw [sumK_add, sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, ← mul_sumK, ← mul_sumK, sum_one,
      show sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero,
      show sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).one,
      root_count m hpr (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one (one_ne m)]
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) by lib_ring]
    show 1 * P m + (-1 * 1 + (-1 * 1 + -1 * (1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))))) = _
    generalize chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = e; lib_int
  exact ⟨sumK LibInt.intR (fun x => H x * Lst m (tau m) x) (L m), by rw [← hval, ho]⟩

end Orbit3

#print axioms Orbit3.min3
#print axioms Orbit3.orbit3
#print axioms Orbit3.tau3
#print axioms Orbit3.fix_iff
#print axioms Orbit3.tau_fixed
#print axioms Orbit3.mobius_count
