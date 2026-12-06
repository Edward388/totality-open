/-
  lang/SignCM2 — T43, cycle 57: y² = x³ − x, second pairing: Σ_x χ(x³ − x) ≡ 3 − p + 4 I(i) (mod 8).

  p = 2m + 3, i² = −1 (so χ(−1) = 1), ι(x) = x^(p−2), half(x) ⇔ x < −x (by value).
  On the half, r(x) = whichever of ±ι(x) lies in the half; ρ(x) = r(x) on the half (x ≠ 0), x elsewhere.
    iv_neg, I_inv          ι(−x) = −ι(x);  I(ι x) = I(x)        (χ(f(1/x)) = χ(f(x)) since f(1/x) = −x⁻⁴ f(x))
    rho_invol, J_rho       ρ is an involution and J = [half]·I is ρ-invariant
    fixed_J                [ρx = x] J(x) = [half x]·[x² = −1]·I(x)
    H_mod                  H = I(i) + 2 H'
    sign_mod8              Σ_x χ(x³ − x) = 3 − p + 4 I(i) + 8 H'
  With CMModular (Σ = ±2u, p = u² + v²) this fixes Σ mod 8, hence the sign of a_p in terms of p mod 8 and χ(2i).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.SignCM

namespace SignCM2

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum JacobMoment SignCM
open Pairing (ltI eqI lt_split pairing)

variable (m : Nat)

abbrev half (x : Zp (2 * m + 1 + 1)) : Prop := x.val < ((ring (2 * m + 1 + 1)).neg x).val

theorem iv_neg (x : Zp (2 * m + 1 + 1)) : iv m ((ring (2 * m + 1 + 1)).neg x) = (ring (2 * m + 1 + 1)).neg (iv m x) := by
  show Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg x) (2 * m + 1) = (ring (2 * m + 1 + 1)).neg (Frobenius.pw (ring (2 * m + 1 + 1)) x (2 * m + 1))
  rw [show (ring (2 * m + 1 + 1)).neg x = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x by lib_ring, Frobenius.pw_mul, TwoPower.negone_odd' (2 * m + 1) m]
  lib_ring

theorem I_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1) (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : I m (iv m x) = I m x := by
  unfold I
  have hxy : (ring (2 * m + 1 + 1)).mul x (iv m x) = (ring (2 * m + 1 + 1)).one := by rw [(ring (2 * m + 1 + 1)).mul_comm]; exact iv_mul_self m hpr x hx
  have hy0 : iv m x ≠ (ring (2 * m + 1 + 1)).zero := fun e => by rw [e, DetChain.mul_zero] at hxy; exact PowerSum.one_ne_zero' _ hxy.symm
  have e : f m (iv m x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (f m x)) := by
    have id : f m (iv m x) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (f m x)))
        ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)) (iv m x)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x (iv m x)))))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x (iv m x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x (iv m x)) ((ring (2 * m + 1 + 1)).mul x (iv m x))))))))) := by
      unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)) (iv m x)) ((ring (2 * m + 1 + 1)).neg (iv m x)) = _
      show _ = (ring (2 * m + 1 + 1)).add _ ((ring (2 * m + 1 + 1)).add _ ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x (iv m x))
        ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x (iv m x)) ((ring (2 * m + 1 + 1)).mul x (iv m x))))))))) 
      unfold CMInert.cub
      lib_ring
    rw [id, hxy, (ring (2 * m + 1 + 1)).add_neg, (ring (2 * m + 1 + 1)).one_mul, (ring (2 * m + 1 + 1)).one_mul, (ring (2 * m + 1 + 1)).add_neg, DetChain.mul_zero, DetChain.mul_zero]
    have : (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero := (DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ ((ring (2 * m + 1 + 1)).zero_add (ring (2 * m + 1 + 1)).zero)).symm
    rw [this, DetChain.add_zero', DetChain.add_zero']
  have hc : chi m (f m (iv m x)) = chi m (f m x) := by
    rw [e, chi_mul m hpr, chi_mul m hpr, chi_sq m hpr _ hy0, chi_mul m hpr, hm1]
    lib_int
  rw [hc]

theorem neg_neg (x : Zp (2 * m + 1 + 1)) : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg x) = x := DetChain.neg_neg' (ring (2 * m + 1 + 1)) x

theorem half_or (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : half m x ∨ half m ((ring (2 * m + 1 + 1)).neg x) := by
  unfold half
  rw [neg_neg]
  cases Nat.lt_or_ge x.val ((ring (2 * m + 1 + 1)).neg x).val with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (Nat.lt_of_le_of_ne h (fun e => two_ne m hpr x hx (Subtype.ext e.symm)))

theorem half_not_both (x : Zp (2 * m + 1 + 1)) (h1 : half m x) (h2 : half m ((ring (2 * m + 1 + 1)).neg x)) : False := by
  unfold half at h1 h2
  rw [neg_neg] at h2
  exact Nat.lt_irrefl _ (Nat.lt_trans h1 h2)

def r (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := if half m (iv m x) then iv m x else (ring (2 * m + 1 + 1)).neg (iv m x)

theorem iv_ne_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : iv m x ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  have := iv_mul_self m hpr x hx
  rw [e, DetChain.zero_mul'] at this
  exact PowerSum.one_ne_zero' _ this.symm

theorem r_half (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : half m (r m x) := by
  unfold r
  by_cases h : half m (iv m x)
  · rw [ite_pos' _ _ h]; exact h
  · rw [ite_neg' _ _ h]
    cases half_or m hpr (iv m x) (iv_ne_zero m hpr x hx) with
    | inl h' => exact absurd h' h
    | inr h' => exact h'

theorem r_ne_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : r m x ≠ (ring (2 * m + 1 + 1)).zero := by
  unfold r
  by_cases h : half m (iv m x)
  · rw [ite_pos' _ _ h]; exact iv_ne_zero m hpr x hx
  · rw [ite_neg' _ _ h]
    intro e
    apply iv_ne_zero m hpr x hx
    rw [← neg_neg m (iv m x), e]
    exact (DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ ((ring (2 * m + 1 + 1)).zero_add (ring (2 * m + 1 + 1)).zero)).symm

theorem iv_r (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    iv m (r m x) = x ∨ iv m (r m x) = (ring (2 * m + 1 + 1)).neg x := by
  unfold r
  by_cases h : half m (iv m x)
  · rw [ite_pos' _ _ h, inv_inv m hpr]; exact Or.inl rfl
  · rw [ite_neg' _ _ h, iv_neg, inv_inv m hpr]; exact Or.inr rfl

theorem r_r (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hhx : half m x) : r m (r m x) = x := by
  show (if half m (iv m (r m x)) then iv m (r m x) else (ring (2 * m + 1 + 1)).neg (iv m (r m x))) = x
  cases iv_r m hpr x with
  | inl e => rw [e, ite_pos' _ _ hhx]
  | inr e =>
    rw [e, ite_neg' _ _ (fun h => half_not_both m x hhx h), neg_neg]

def rho (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := if (x ≠ (ring (2 * m + 1 + 1)).zero ∧ half m x) then r m x else x

theorem rho_invol (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    rho m (rho m x) = x := by
  by_cases h : x ≠ (ring (2 * m + 1 + 1)).zero ∧ half m x
  · have e1 : rho m x = r m x := ite_pos' _ _ h
    have h' : r m x ≠ (ring (2 * m + 1 + 1)).zero ∧ half m (r m x) := ⟨r_ne_zero m hpr x h.1, r_half m hpr x h.1⟩
    rw [e1]
    show (if (r m x ≠ (ring (2 * m + 1 + 1)).zero ∧ half m (r m x)) then r m (r m x) else r m x) = x
    rw [ite_pos' _ _ h', r_r m hpr x h.2]
  · have e1 : rho m x = x := ite_neg' _ _ h
    rw [e1, e1]

def J (x : Zp (2 * m + 1 + 1)) : Int := ltI (2 * m + 1) x ((ring (2 * m + 1 + 1)).neg x) * I m x

theorem ltI_half (x : Zp (2 * m + 1 + 1)) (h : half m x) : ltI (2 * m + 1) x ((ring (2 * m + 1 + 1)).neg x) = 1 := ite_pos' _ _ h
theorem ltI_nhalf (x : Zp (2 * m + 1 + 1)) (h : ¬ half m x) : ltI (2 * m + 1) x ((ring (2 * m + 1 + 1)).neg x) = 0 := ite_neg' _ _ h

theorem I_r (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1)
    (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : I m (r m x) = I m x := by
  unfold r
  by_cases h : half m (iv m x)
  · rw [ite_pos' _ _ h]; exact I_inv m hpr hm1 x hx
  · rw [ite_neg' _ _ h, I_neg m hpr hm1]; exact I_inv m hpr hm1 x hx

theorem J_rho (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1)
    (x : Zp (2 * m + 1 + 1)) : J m (rho m x) = J m x := by
  by_cases h : x ≠ (ring (2 * m + 1 + 1)).zero ∧ half m x
  · have e1 : rho m x = r m x := ite_pos' _ _ h
    rw [e1]
    unfold J
    rw [ltI_half m _ (r_half m hpr x h.1), ltI_half m _ h.2, I_r m hpr hm1 x h.1]
  · have e1 : rho m x = x := ite_neg' _ _ h
    rw [e1]

theorem iv_unique (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (y z : Zp (2 * m + 1 + 1))
    (hy : y ≠ (ring (2 * m + 1 + 1)).zero) (h : (ring (2 * m + 1 + 1)).mul y z = (ring (2 * m + 1 + 1)).one) : iv m y = z := by
  have := iv_mul_self m hpr y hy
  calc iv m y = (ring (2 * m + 1 + 1)).mul (iv m y) ((ring (2 * m + 1 + 1)).mul y z) := by rw [h, (ring (2 * m + 1 + 1)).mul_comm, (ring (2 * m + 1 + 1)).one_mul]
    _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m y) y) z := by lib_ring
    _ = z := by rw [this, (ring (2 * m + 1 + 1)).one_mul]

theorem sq_roots (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i x : Zp (2 * m + 1 + 1))
    (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (hx : (ring (2 * m + 1 + 1)).mul x x = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) : x = i ∨ x = (ring (2 * m + 1 + 1)).neg i := by
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).add x i) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul i i)) := by lib_ring
  rw [hx, hi, (ring (2 * m + 1 + 1)).add_neg] at e
  cases nozd (2 * m + 1) hpr _ _ e with
  | inl h => exact Or.inl (Eisen.eq_of_sub_zero (2 * m + 1) _ _ h)
  | inr h => exact Or.inr (DetChain.neg_unique (ring (2 * m + 1 + 1)) _ _ h)

theorem I_pm_one (x : Zp (2 * m + 1 + 1))
    (hx : (ring (2 * m + 1 + 1)).mul x x = (ring (2 * m + 1 + 1)).one) : I m x = 0 := by
  have hf : f m x = (ring (2 * m + 1 + 1)).zero := by
    have : f m x = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by
      unfold f; show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) ((ring (2 * m + 1 + 1)).neg x) = _; lib_ring
    rw [this, hx, (ring (2 * m + 1 + 1)).add_neg, DetChain.mul_zero]
  unfold I
  rw [hf, chi_zero, ite_neg' _ _ (fun e => JacobClass.z01 e)]

theorem i_ne_zero (i : Zp (2 * m + 1 + 1)) (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) : i ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  rw [e, DetChain.zero_mul'] at hi
  apply PowerSum.one_ne_zero' (2 * m + 1)
  have := congrArg (fun z => (ring (2 * m + 1 + 1)).add z (ring (2 * m + 1 + 1)).one) hi
  exact ((ring (2 * m + 1 + 1)).zero_add (ring (2 * m + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one))

theorem fixed_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i : Zp (2 * m + 1 + 1))
    (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (x : Zp (2 * m + 1 + 1)) :
    eqI (2 * m + 1) (rho m x) x * J m x = delta Z x i * J m x + delta Z x ((ring (2 * m + 1 + 1)).neg i) * J m x := by
  have hi0 := i_ne_zero m i hi
  by_cases h : x ≠ (ring (2 * m + 1 + 1)).zero ∧ half m x
  · have e1 : rho m x = r m x := ite_pos' _ _ h
    have hJ : J m x = I m x := by unfold J; rw [ltI_half m x h.2]; lib_int
    rw [e1, hJ]
    by_cases hx2 : (ring (2 * m + 1 + 1)).mul x x = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one
    · have hivx : iv m x = (ring (2 * m + 1 + 1)).neg x := iv_unique m hpr x _ h.1 (by
        have : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).neg x) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x) := by lib_ring
        rw [this, hx2, neg_neg])
      have hrx : r m x = x := by
        unfold r
        rw [hivx, ite_neg' _ _ (fun hh => half_not_both m x h.2 hh), neg_neg]
      have hq : eqI (2 * m + 1) (r m x) x = 1 := by unfold eqI; rw [ite_pos' _ _ hrx]
      rw [hq]
      have hin : i ≠ (ring (2 * m + 1 + 1)).neg i := two_ne m hpr i hi0
      cases sq_roots m hpr i x hi hx2 with
      | inl e => rw [e, delta_one m _ _ rfl, delta_zero m _ _ hin]; lib_int
      | inr e => rw [e, delta_zero m _ _ (fun e' => hin e'.symm), delta_one m _ _ rfl]; lib_int
    · have hxi : x ≠ i := fun e => hx2 (by rw [e]; exact hi)
      have hxi' : x ≠ (ring (2 * m + 1 + 1)).neg i := fun e => hx2 (by rw [e, Thue.negsq (ring (2 * m + 1 + 1))]; exact hi)
      rw [delta_zero m _ _ hxi, delta_zero m _ _ hxi']
      by_cases hr : r m x = x
      · have hI : I m x = 0 := by
          unfold r at hr
          by_cases hh : half m (iv m x)
          · rw [ite_pos' _ _ hh] at hr
            apply I_pm_one m x
            have := iv_mul_self m hpr x h.1
            rw [hr] at this; exact this
          · rw [ite_neg' _ _ hh] at hr
            exfalso; apply hx2
            have h1 := iv_mul_self m hpr x h.1
            have h2 : iv m x = (ring (2 * m + 1 + 1)).neg x := by
              have := congrArg (ring (2 * m + 1 + 1)).neg hr; rw [neg_neg] at this; exact this
            rw [h2] at h1
            have : (ring (2 * m + 1 + 1)).mul x x = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) x) := by lib_ring
            rw [this, h1]
        rw [hI]; lib_int
      · have hq : eqI (2 * m + 1) (r m x) x = 0 := by unfold eqI; rw [ite_neg' _ _ hr]
        rw [hq]; lib_int
  · have hJ : J m x = 0 := by
      unfold J
      by_cases hx0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [hx0, I_zero]; lib_int
      · have hnh : ¬ half m x := fun hh => h ⟨hx0, hh⟩
        rw [ltI_nhalf m x hnh]; lib_int
    rw [hJ]; lib_int

/-- **H ≡ I(i) (mod 2)**: H = I(i) + 2 H₂. -/
theorem H_mod (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i : Zp (2 * m + 1 + 1))
    (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) :
    H m = I m i + 2 * sumK Z (fun x => ltI (2 * m + 1) x (rho m x) * J m x) (L m) := by
  have hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1 := by
    have hi0 := i_ne_zero m i hi
    rw [← hi]; exact chi_sq m hpr i hi0
  have hp := pairing (2 * m + 1) (rho m) (rho_invol m hpr) (J m) (J_rho m hpr hm1) (L m) (compL m)
  show sumK Z (J m) (L m) = _
  rw [hp, sumK_ext Z _ (fun x => Z.add (Z.mul (delta Z x i) (J m x)) (Z.mul (delta Z x ((ring (2 * m + 1 + 1)).neg i)) (J m x))) (fixed_pt m hpr i hi), sumK_add, pick Z (L m) (compL m) (J m) i,
    pick Z (L m) (compL m) (J m) ((ring (2 * m + 1 + 1)).neg i)]
  have hJm : J m ((ring (2 * m + 1 + 1)).neg i) = ltI (2 * m + 1) ((ring (2 * m + 1 + 1)).neg i) i * I m i := by
    unfold J; rw [neg_neg, I_neg m hpr hm1]
  have hi0 := i_ne_zero m i hi
  have hs := lt_split (2 * m + 1) i ((ring (2 * m + 1 + 1)).neg i)
  have he : eqI (2 * m + 1) ((ring (2 * m + 1 + 1)).neg i) i = 0 := ite_neg' _ _ (fun e => two_ne m hpr i hi0 e.symm)
  rw [he] at hs
  rw [hJm]
  show ltI (2 * m + 1) i ((ring (2 * m + 1 + 1)).neg i) * I m i + ltI (2 * m + 1) ((ring (2 * m + 1 + 1)).neg i) i * I m i + 2 * _ = _
  calc ltI (2 * m + 1) i ((ring (2 * m + 1 + 1)).neg i) * I m i + ltI (2 * m + 1) ((ring (2 * m + 1 + 1)).neg i) i * I m i + 2 * sumK Z (fun x => ltI (2 * m + 1) x (rho m x) * J m x) (L m)
      = (0 + ltI (2 * m + 1) i ((ring (2 * m + 1 + 1)).neg i) + ltI (2 * m + 1) ((ring (2 * m + 1 + 1)).neg i) i) * I m i + 2 * sumK Z (fun x => ltI (2 * m + 1) x (rho m x) * J m x) (L m) := by lib_int
    _ = _ := by rw [hs]; lib_int

/-- **The mod-8 congruence**: Σ_x χ(x³ − x) = 3 − p + 4 I(i) + 8 H₂. -/
theorem sign_mod8 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i : Zp (2 * m + 1 + 1))
    (hi : (ring (2 * m + 1 + 1)).mul i i = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) :
    sumK Z (fun x => chi m (f m x)) (L m)
      = 3 + -1 * P m + 4 * I m i + 8 * sumK Z (fun x => ltI (2 * m + 1) x (rho m x) * J m x) (L m) := by
  have hi0 := i_ne_zero m i hi
  have hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1 := by rw [← hi]; exact chi_sq m hpr i hi0
  rw [S_eq m hpr hm1, H_mod m hpr i hi]
  lib_int

end SignCM2

#print axioms SignCM2.iv_neg
#print axioms SignCM2.I_inv
#print axioms SignCM2.neg_neg
#print axioms SignCM2.half_or
#print axioms SignCM2.half_not_both
#print axioms SignCM2.iv_ne_zero
#print axioms SignCM2.r_half
#print axioms SignCM2.r_ne_zero
#print axioms SignCM2.iv_r
#print axioms SignCM2.r_r
#print axioms SignCM2.rho_invol
#print axioms SignCM2.ltI_half
#print axioms SignCM2.ltI_nhalf
#print axioms SignCM2.I_r
#print axioms SignCM2.J_rho
#print axioms SignCM2.iv_unique
#print axioms SignCM2.sq_roots
#print axioms SignCM2.I_pm_one
#print axioms SignCM2.i_ne_zero
#print axioms SignCM2.fixed_pt
#print axioms SignCM2.H_mod
#print axioms SignCM2.sign_mod8
