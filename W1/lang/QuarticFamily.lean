/-
  lang/QuarticFamily — T43, cycle 60: the CM family y² = x³ + D x (all quartic twists of y² = x³ − x).

  a_p(y² = x³ + Dx) = −φ(D), φ(D) = Σ_x χ(x(x² + D)) (Jacobsthal).
    phi_inert       p ≡ 3 (mod 4) (χ(−1) = −1): φ(D) = 0 for every D        (x ↦ −x)
    phi_values      p ≡ 1 (mod 4), D ≠ 0: φ(D)² = φ(1)² or φ(D)² = φ(n)²    (JacobClass.phi_class)
    family_trace    p = 4k + 5, D ≠ 0: ∃ u v, u² + v² = p ∧ φ(D) ∈ {±2u, ±2v}
  So every curve y² = x³ + Dx has a_p = 0 at the inert primes of ℤ[i] and a_p = ±2u or ±2v at the split primes, p = u² + v²
  — the Hecke characters ψ·χ_D (quartic twists) of ℚ(i) — uniformly in D.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.CMModular
import W1.lang.CubicTrace

namespace QuarticFamily

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal JacobMoment JacobClass

variable (m : Nat)

/-- **a_p = 0 at inert primes, for every D.** -/
theorem phi_inert (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hm1 : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = -1) (D : Zp (2 * m + 1 + 1)) : phi m D = 0 := by
  have hr := reindex Z (L m) (compL m) (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).neg (fun x => DetChain.neg_neg' (ring (2 * m + 1 + 1)) x) (fun x => DetChain.neg_neg' (ring (2 * m + 1 + 1)) x)
    (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D)))
  have pt : ∀ x, chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) ((ring (2 * m + 1 + 1)).neg x)) D))
      = Z.mul (-1) (chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D))) := fun x => by
    rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg x) ((ring (2 * m + 1 + 1)).neg x)) D)
        = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D)) by lib_ring, chi_mul m hpr, hm1]
    rfl
  rw [sumK_ext Z _ _ pt, ← mul_sumK] at hr
  have h2 : phi m D + phi m D = 0 := by
    show sumK Z _ (L m) + sumK Z _ (L m) = 0
    calc sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D))) (L m) + sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D))) (L m)
        = Z.mul (-1) (sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D))) (L m)) + sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) D))) (L m) := by rw [hr]
      _ = 0 := by show -1 * _ + _ = (0 : Int); lib_int
  exact int_two_zero _ h2

/-- **φ(D)² ∈ {φ(1)², φ(n)²}** for D ≠ 0. -/
theorem phi_values (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (n : Zp (2 * m + 1 + 1))
    (hn0 : n ≠ (ring (2 * m + 1 + 1)).zero) (hn : chi m n = -1) (D : Zp (2 * m + 1 + 1)) (hD : D ≠ (ring (2 * m + 1 + 1)).zero) :
    phi m D * phi m D = phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one ∨ phi m D * phi m D = phi m n * phi m n := by
  have hc := phi_class m hpr n hn0 hn D
  cases chi_cases m D with
  | inl h0 => exact absurd h0 (chi_ne_zero m D hD)
  | inr h =>
    cases h with
    | inl h1 =>
      left
      rw [h1] at hc
      apply CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e)
      show (2 : Int) * (phi m D * phi m D) = 2 * (phi m (ring (2 * m + 1 + 1)).one * phi m (ring (2 * m + 1 + 1)).one)
      rw [hc]; lib_int
    | inr h1 =>
      right
      rw [h1] at hc
      apply CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e)
      show (2 : Int) * (phi m D * phi m D) = 2 * (phi m n * phi m n)
      rw [hc]; lib_int

theorem sq_eq (X Y : Int) (h : X * X = Y * Y) : X = Y ∨ X = -Y := by
  have h0 : (X + -1 * Y) * (X + Y) = 0 := by
    rw [show (X + -1 * Y) * (X + Y) = X * X + -1 * (Y * Y) by lib_int, h]; lib_int
  cases LibInt.int_noZD _ _ h0 with
  | inl h1 =>
    left
    have h1' : X + -1 * Y = 0 := h1
    have : X = (X + -1 * Y) + Y := by lib_int
    rw [this, h1']; lib_int
  | inr h1 =>
    right
    have h1' : X + Y = 0 := h1
    have : X = (X + Y) + -1 * Y := by lib_int
    rw [this, h1']; lib_int

/-- **The family y² = x³ + Dx at split primes**: φ(D) ∈ {±2u, ±2v}, p = u² + v². -/
theorem family_trace (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1)
    (D : Zp (2 * (2 * k + 1) + 1 + 1)) (hD : D ≠ (ring (2 * (2 * k + 1) + 1 + 1)).zero) :
    ∃ u v : Nat, u * u + v * v = 2 * (2 * k + 1) + 1 + 1 + 1 ∧
      (phi (2 * k + 1) D = Int.ofNat (2 * u) ∨ phi (2 * k + 1) D = -Int.ofNat (2 * u) ∨
       phi (2 * k + 1) D = Int.ofNat (2 * v) ∨ phi (2 * k + 1) D = -Int.ofNat (2 * v)) := by
  match GaussSplit.split_one_mod_four k hpr, exists_nonres (2 * k + 1) hpr with
  | ⟨i, hi⟩, ⟨n, hn0, hn⟩ =>
    have hi0 : i ≠ (ring (2 * (2 * k + 1) + 1 + 1)).zero := fun e => by
      rw [e, DetChain.zero_mul'] at hi
      apply PowerSum.one_ne_zero' (2 * (2 * k + 1) + 1)
      have := congrArg (fun z => (ring (2 * (2 * k + 1) + 1 + 1)).add z (ring (2 * (2 * k + 1) + 1 + 1)).one) hi
      exact (((ring (2 * (2 * k + 1) + 1 + 1)).zero_add (ring (2 * (2 * k + 1) + 1 + 1)).one).symm.trans (this.trans (DetChain.add_neg' (ring (2 * (2 * k + 1) + 1 + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one)))
    have hchi : chi (2 * k + 1) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = 1 := by rw [← hi]; exact chi_sq (2 * k + 1) hpr i hi0
    have hM := moment (2 * k + 1) hpr
    have hG := grouped (2 * k + 1) hpr n hn0 hn
    rw [hchi] at hM
    rw [hM] at hG
    -- (P − 1)(A + B − 4P) = 0
    have hz : (P (2 * k + 1) + -1) * (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1))) = 0 := by
      have : (P (2 * k + 1) + -1) * (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1)))
          = (P (2 * k + 1) + -1) * (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n) + -1 * (2 * (P (2 * k + 1) * ((1 + 1) * (P (2 * k + 1) + -1)))) := by
        lib_int
      rw [this, ← hG]; lib_int
    have hP1 : P (2 * k + 1) + -1 ≠ 0 := fun e => by
      have e1 : P (2 * k + 1) = 1 := by
        have : P (2 * k + 1) = (P (2 * k + 1) + -1) + 1 := by lib_int
        rw [this, e]; rfl
      have e2 : Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) = Int.ofNat 1 := e1
      have e3 := Int.ofNat.inj e2
      exact Nat.noConfusion (Nat.succ.inj e3)
    have hAB : phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n = 4 * P (2 * k + 1) := by
      cases LibInt.int_noZD _ _ hz with
      | inl h => exact absurd h hP1
      | inr h =>
        have : phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n
            = (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1))) + 4 * P (2 * k + 1) := by lib_int
        rw [this, show (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one * phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one + phi (2 * k + 1) n * phi (2 * k + 1) n + -1 * (4 * P (2 * k + 1))) = 0 from h]
        lib_int
    match CMModular.nat_sq (phi (2 * k + 1) (ring (2 * (2 * k + 1) + 1 + 1)).one), CMModular.nat_sq (phi (2 * k + 1) n) with
    | ⟨a, ha, _⟩, ⟨b, hb, _⟩ =>
      rw [ha, hb] at hAB
      have hnat : a * a + b * b = 4 * (2 * (2 * k + 1) + 1 + 1 + 1) := Int.ofNat.inj hAB
      match CMModular.halves a b _ hnat with
      | ⟨u, v, hau, hbv, huv⟩ =>
        refine ⟨u, v, huv, ?_⟩
        cases phi_values (2 * k + 1) hpr n hn0 hn D hD with
        | inl h =>
          rw [ha, hau] at h
          cases sq_eq _ (Int.ofNat (2 * u)) h with
          | inl e => exact Or.inl e
          | inr e => exact Or.inr (Or.inl e)
        | inr h =>
          rw [hb, hbv] at h
          cases sq_eq _ (Int.ofNat (2 * v)) h with
          | inl e => exact Or.inr (Or.inr (Or.inl e))
          | inr e => exact Or.inr (Or.inr (Or.inr e))

end QuarticFamily

#print axioms QuarticFamily.phi_inert
#print axioms QuarticFamily.phi_values
#print axioms QuarticFamily.sq_eq
#print axioms QuarticFamily.family_trace
