/-
  lang/FinPow3 — T43, cycle 176: a(𝔽_q) = 2 Re π^N = α^N + β^N for y² = x³ + 1 over every finite field of order q = p^N,
  p = 6t + 7.

  Hypotheses on F: characteristic p, ker(ℤ → F) = pℤ, 2h + 1 = p^(N+1).
    rep_mul, rep_pow_gen     rep (c·a) = c·rep a;  2a + 1 = P ⇒ 2 rep a n + 1 = P^n
    fin_pow3                 ψ_F(1) = −2 Re π^(N+1), π = x + y√−3, x ≡ 1 (3), ψ_p(1) = −2x
  Proof: FinHasse3 + LucasIter: ψ_F ≡ −C(3t+3, 2t+2)^(N+1) ≢ 0 (mod p); FinCubicExact + mod 3: ψ_F = −2Z, Z ≡ 1 (3),
  Z² + 3W² = p^(N+1); EisenPow: Z = Re π^(N+1).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.FinPow2
import W1.lang.EisenPow
import W1.lang.CubeAp3

namespace FinPow3

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor EisenFactor LucasIter
open LibRing (castZ castN)

theorem rep_mul (P c a : Nat) : ∀ n, c * rep P a n = rep P (c * a) n
  | 0 => rfl
  | n + 1 => by
    show c * (a + rep P a n * P) = c * a + rep P (c * a) n * P
    rw [← rep_mul P c a n]; lib_nat

theorem rep_pow_gen (P a : Nat) (h : 2 * a + 1 = P) : ∀ n, Int.ofNat (2 * rep P a n + 1) = ipow (Int.ofNat P) n
  | 0 => rfl
  | n + 1 => by
    show Int.ofNat (2 * (a + rep P a n * P) + 1) = ipow (Int.ofNat P) n * Int.ofNat P
    rw [← rep_pow_gen P a h n]
    show _ = Int.ofNat ((2 * rep P a n + 1) * P)
    exact congrArg Int.ofNat (by rw [show 2 * (a + rep P a n * P) + 1 = (2 * a + 1) + 2 * rep P a n * P by lib_nat, h]; lib_nat)

theorem rep3 (P t : Nat) (n : Nat) : rep P (3 * t + 3) n = 3 * rep P (t + 1) n := by
  rw [rep_mul, show 3 * (t + 1) = 3 * t + 3 by lib_nat]

theorem rep2 (P t : Nat) (n : Nat) : rep P (2 * t + 2) n = 2 * rep P (t + 1) n := by
  rw [rep_mul, show 2 * (t + 1) = 2 * t + 2 by lib_nat]

variable {R : Type} [DecidableEq R]

theorem fin_pow3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (F : FinField.FF R)
    (hchar : nsm F.K (2 * (3 * t + 2) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (N + 1)) :
    ∃ x y : Int, x * x + 3 * (y * y) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) ∧ (∃ s, x = 3 * s + 1) ∧ (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one) = -2 * x ∧
      (FinCubic.psi F F.K.one) = -2 * (epow ⟨x, y⟩ (N + 1)).re := by
  have hN1 : 2 * ((3 * t + 2) + 1) = 3 * (2 * t + 2) := by lib_nat
  have h3 := EisenAp.p_ne_three (3 * t + 2) (2 * t + 2) hN1
  have hh : F.h = rep (2 * (3 * t + 2) + 1 + 1 + 1) (3 * t + 3) (N + 1) := by
    apply CubeHasse3.two_cancel
    apply Int.ofNat.inj
    rw [hq, ← rep_pow_gen (2 * (3 * t + 2) + 1 + 1 + 1) (3 * t + 3) (by lib_nat) (N + 1)]
  have hN3 : 2 * F.h = 3 * (2 * rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) (N + 1)) := by rw [hh, rep3]; lib_nat
  match EisenAp.eisen_exists (3 * t + 2) hpr (2 * t + 2) hN1,
    FinCubicExact.fin_cubic_trace F _ hN3, FinCubicTrace.psi_one_mod3_ff F _ hN3 with
  | ⟨x, y, hxy, hx, hS1⟩, ⟨U, W, hUW, hpsi⟩, ⟨T, hT⟩ =>
    refine ⟨x, y, hxy, hx, hS1, ?_⟩
    -- Hasse over F
    have hk : F.h = 3 * (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3 := by
      rw [hh]; show (3 * t + 3) + rep (2 * (3 * t + 2) + 1 + 1 + 1) (3 * t + 3) N * (2 * (3 * t + 2) + 1 + 1 + 1) = _; rw [rep3]; lib_nat
    have e1 : castZ F.K (FinCubic.psi F F.K.one) = F.K.neg (nsm F.K (Frobenius.C (3 * (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3) (2 * (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2)) F.K.one) := by
      show castZ F.K (sumK LibInt.intR (fun x => FinField.chi F (F.K.add (FinCubic.cube F x) F.K.one)) F.els) = _
      rw [FinCast.cast_sum_ff, hk]
      rw [sumK_ext F.K _ (fun x => Frobenius.pw F.K (F.K.add (Frobenius.pw F.K x 3) F.K.one) (3 * (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3)) (fun x => by
        rw [show FinCubic.cube F x = Frobenius.pw F.K x 3 by
          show F.K.mul x (F.K.mul x x) = F.K.mul (F.K.mul (F.K.mul F.K.one x) x) x; lib_ring])]
      exact FinHasse3.fin_hasse3 F (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) hk
    rw [show 3 * (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3 = rep (2 * (3 * t + 2) + 1 + 1 + 1) (3 * t + 3) (N + 1) by
        show _ = (3 * t + 3) + rep (2 * (3 * t + 2) + 1 + 1 + 1) (3 * t + 3) N * (2 * (3 * t + 2) + 1 + 1 + 1); rw [rep3]; lib_nat,
      show 2 * (t + rep (2 * (3 * t + 2) + 1 + 1 + 1) (t + 1) N * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2 = rep (2 * (3 * t + 2) + 1 + 1 + 1) (2 * t + 2) (N + 1) by
        show _ = (2 * t + 2) + rep (2 * (3 * t + 2) + 1 + 1 + 1) (2 * t + 2) N * (2 * (3 * t + 2) + 1 + 1 + 1); rw [rep2]; lib_nat,
      lucas_rep F.K (2 * (3 * t + 2) + 1) hpr hchar (3 * t + 3) (2 * t + 2) (SplitHasse3.lt3 t) (SplitHasse3.lt3' t) (N + 1)] at e1
    have hcP : castZ F.K (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) = F.K.zero := by
      show castN F.K _ = _; rw [FinPow.castN_nsm]; exact hchar
    have hX : nsm F.K (Frobenius.C (3 * t + 3) (2 * t + 2)) F.K.one ≠ F.K.zero := fun e => by
      have e1' : castZ F.K (Int.ofNat (Frobenius.C (3 * t + 3) (2 * t + 2))) = F.K.zero := by
        show castN F.K _ = _; rw [FinPow.castN_nsm]; exact e
      match hcast _ e1' with
      | ⟨w, hw⟩ =>
        have e2 : nsm (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
          rw [← FinPow.castN_nsm]; show castZ (ring (2 * (3 * t + 2) + 1 + 1)) (Int.ofNat (Frobenius.C (3 * t + 3) (2 * t + 2))) = _
          rw [hw, HasseDavenport.castZ_mul, CubeAp.castP, DetChain.zero_mul']
        have e3 := SplitHasse3.cast_S1_3 t hpr
        rw [e2, ← CubeAp3.psi_same (3 * t + 2) hpr, hS1] at e3
        have e4 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) (-2 * x) = (ring (2 * (3 * t + 2) + 1 + 1)).zero := e3.trans (DetChain.neg_unique (ring (2 * (3 * t + 2) + 1 + 1)) _ _ ((ring (2 * (3 * t + 2) + 1 + 1)).zero_add _)).symm
        have hx0 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) x = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
          rw [show -2 * x = 2 * -x by lib_int, HasseDavenport.castZ_mul, CubeAp.castTwo, HasseDavenport.castZ_neg] at e4
          cases ZMod.nozd (2 * (3 * t + 2) + 1) hpr _ _ e4 with
          | inl h => exact absurd h (Eisen.two_ne_zero' (2 * (3 * t + 2) + 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
          | inr h =>
            rw [← DetChain.neg_neg' (ring (2 * (3 * t + 2) + 1 + 1)) (castZ (ring (2 * (3 * t + 2) + 1 + 1)) x), h]
            exact (DetChain.neg_unique (ring (2 * (3 * t + 2) + 1 + 1)) _ _ ((ring (2 * (3 * t + 2) + 1 + 1)).zero_add _)).symm
        match HasseDavenport.castZ_zero_dvd _ x hx0, hx with
        | ⟨q, hq⟩, ⟨s, hs⟩ =>
          have q0 : q = 0 := HasseDavenport.sq_zero q (CubeAp3.small3 (2 * (3 * t + 2) + 1) x y q hxy hq)
          rw [q0] at hq
          exact EisenAp.three_ne_r (-s) 1 (fun e => Nat.noConfusion e) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
            (by show _ = 1; rw [show 3 * -s = -(3 * s + 1) + 1 by lib_int, ← hs, hq]; lib_int)
    generalize (FinCubic.psi F F.K.one) = sF at e1 hpsi hT ⊢
    have hZ : ∃ Z : Int, sF = -2 * Z ∧ Z * Z = Int.ofNat U * Int.ofNat U := by
      cases hpsi with
      | inl h => exact ⟨-Int.ofNat U, by rw [h]; show 2 * Int.ofNat U = _; lib_int, by lib_int⟩
      | inr h => exact ⟨Int.ofNat U, by rw [h]; show -(2 * Int.ofNat U) = _; lib_int, rfl⟩
    match hZ with
    | ⟨Z, hZs, hZZ⟩ =>
    have hZ1 : ∃ s, Z = 3 * s + 1 := ⟨Z + T, by
      have : -2 * Z = 1 + 3 * T := hZs.symm.trans hT
      rw [show 3 * (Z + T) + 1 = 3 * Z + (1 + 3 * T) by lib_int, ← this]; lib_int⟩
    have hNorm : enorm ⟨Z, Int.ofNat W⟩ = ipow (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (N + 1) := by
      show Z * Z + 3 * (Int.ofNat W * Int.ofNat W) = _
      rw [hZZ, ← hq]
      exact congrArg Int.ofNat hUW
    have hU : ¬ ∃ w, Z = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * w := fun hex => match hex with
      | ⟨w, hw⟩ => by
        have h0 : castZ F.K sF = F.K.zero := by
          rw [hZs, hw, show -2 * (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * w) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * (-2 * w) by lib_int,
            HasseDavenport.castZ_mul, hcP, DetChain.zero_mul']
        rw [h0] at e1
        have hY : Frobenius.pw F.K (nsm F.K (Frobenius.C (3 * t + 3) (2 * t + 2)) F.K.one) (N + 1) = F.K.zero := by
          rw [← DetChain.neg_neg' F.K (Frobenius.pw F.K _ _), ← e1]
          exact (DetChain.neg_unique F.K _ _ (F.K.zero_add _)).symm
        exact FinPow.pw_ne_zero F.K F.nozd _ hX (N + 1) hY
    have hre := EisenPow.epow_primary (2 * (3 * t + 2) + 1) hpr h3 x y hxy hx (N + 1) ⟨Z, Int.ofNat W⟩ hNorm hU hZ1
    have hre' : Z = (epow ⟨x, y⟩ (N + 1)).re := hre
    rw [hZs, hre']

end FinPow3

#print axioms FinPow3.rep_mul
#print axioms FinPow3.rep_pow_gen
#print axioms FinPow3.rep3
#print axioms FinPow3.rep2
#print axioms FinPow3.fin_pow3
