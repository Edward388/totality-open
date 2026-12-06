/-
  lang/FinPow — T43, cycle 172: a(𝔽_q) = 2 Re π^N = α^N + β^N for y² = x³ − x over every finite field of order q = p^N
  containing i, at every split prime p = 4k + 5.

  Hypotheses on the field F (any FF): characteristic p (p·1 = 0), ℤ → F has kernel pℤ, h = (q − 1)/2 = rep (2k + 2) N, an
  injective key and i² = −1. Then
    rep_two, rep_pow       2·rep(k+1) = rep(2k+2);  2 rep(2k+2) N + 1 = p^N
    castN_nsm, pw_ne_zero   ℤ → F on naturals; x ≠ 0 ⇒ x^n ≠ 0
    fin_pow                −Σ_F χ(z³ − z) = 2 Re π^N, π = a + bi primary of norm p, a_p = 2a
  Proof: FinHasse + LucasIter give S_F ≡ ±C(2k+2, k+1)^N (mod p), nonzero since p ∤ a_p; FinPrimary gives S_F = −2A with
  A + Bi primary of norm q; GaussPow gives A = Re π^N.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.GaussPow
import W1.lang.LucasIter
import W1.lang.CubeAp

namespace FinPow

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor LucasIter
open LibRing (castZ castN)

theorem rep_two (P c : Nat) : ∀ N, 2 * rep P c N = rep P (2 * c) N
  | 0 => rfl
  | N + 1 => by
    show 2 * (c + rep P c N * P) = 2 * c + rep P (2 * c) N * P
    rw [← rep_two P c N]; lib_nat

theorem rep_pow (k : Nat) : ∀ N, Int.ofNat (2 * rep (4 * k + 5) (2 * k + 2) N + 1) = ipow (Int.ofNat (4 * k + 5)) N
  | 0 => rfl
  | N + 1 => by
    show Int.ofNat (2 * ((2 * k + 2) + rep (4 * k + 5) (2 * k + 2) N * (4 * k + 5)) + 1) = ipow (Int.ofNat (4 * k + 5)) N * Int.ofNat (4 * k + 5)
    rw [← rep_pow k N]
    show Int.ofNat (2 * ((2 * k + 2) + rep (4 * k + 5) (2 * k + 2) N * (4 * k + 5)) + 1)
      = Int.ofNat ((2 * rep (4 * k + 5) (2 * k + 2) N + 1) * (4 * k + 5))
    exact congrArg Int.ofNat (by lib_nat)

theorem castN_nsm {R : Type} (K : DetChain.CRing R) : ∀ n, castN K n = nsm K n K.one
  | 0 => rfl
  | n + 1 => by
    show K.add K.one (castN K n) = K.add (nsm K n K.one) K.one
    rw [castN_nsm K n, K.add_comm]

theorem pw_ne_zero {R : Type} (K : DetChain.CRing R) (hK : DetChain.NoZD K) (x : R) (hx : x ≠ K.zero) : ∀ n, pw K x n ≠ K.zero
  | 0 => fun e => by
    have h1 : K.one = K.zero := e
    exact hx (by rw [← K.one_mul x, h1, DetChain.zero_mul'])
  | n + 1 => fun e => by
    cases hK _ _ e with
    | inl h => exact pw_ne_zero K hK x hx n h
    | inr h => exact hx h

theorem hr (k N : Nat) : rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) N = 2 * rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N := by
  rw [rep_two, show 2 * (k + 1) = 2 * k + 2 by lib_nat]

theorem P_eq (k : Nat) : (2 * (2 * k + 1) + 1 + 1 + 1) = 4 * k + 5 := by lib_nat

variable {R : Type} [DecidableEq R]

/-- **a(F) = 2 Re π^(N+1)** for y² = x³ − x over every F of order p^(N+1) ∋ i (p = 4k + 5 split). -/
theorem fin_pow (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (F : FinField.FF R)
    (hchar : nsm F.K (2 * (2 * k + 1) + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * w)
    (N : Nat) (hh : F.h = rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) (N + 1))
    (key : R → Nat) (hkey : ∀ x y, key x = key y → x = y) (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) :
    ∃ a b : Int, a * a + b * b = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) ∧ Primary ⟨a, b⟩ ∧ -(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = 2 * a ∧
      -(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = 2 * (gpow ⟨a, b⟩ (N + 1)).re := by
  match SignCM3.ap_primary k hpr, FinPrimary.fin_ap_primary F key hkey i hi with
  | ⟨a, b, hab, hPa, hS1⟩, ⟨A, B, hAB, hPA, hSF⟩ =>
    refine ⟨a, b, hab, hPa, hS1, ?_⟩
    -- the Hasse congruence over F
    have hK : F.h = 2 * (k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1)) + 2 := by
      rw [hh]; show (2 * k + 2) + rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) N * (2 * (2 * k + 1) + 1 + 1 + 1) = _; rw [hr]; lib_nat
    have hc1 : castZ F.K (sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = F.K.neg (nsm F.K (C (rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) (N + 1)) (rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) (N + 1)))
        (pw F.K (F.K.neg F.K.one) (k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1) + 1))) := by
      rw [FinCast.cast_sum_ff, hK]
      refine (FinHasse.fin_hasse F _ hK).trans ?_
      rw [show 2 * (k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1)) + 2 = rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) (N + 1) by
        show _ = (2 * k + 2) + rep (2 * (2 * k + 1) + 1 + 1 + 1) (2 * k + 2) N * (2 * (2 * k + 1) + 1 + 1 + 1); rw [hr]; lib_nat]
      rw [show k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1) + 1 = rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) (N + 1) by
        show _ = (k + 1) + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1); lib_nat]
    rw [Frobenius.nsm_eq_mul, LucasIter.lucas_rep F.K (2 * (2 * k + 1) + 1) hpr hchar (2 * k + 2) (k + 1)
      (SplitHasse.lt_p k) (SplitHasse.lt_p' k) (N + 1)] at hc1
    -- the base congruence: C(2k+2, k+1) ≢ 0 mod p
    have hX : nsm F.K (Frobenius.C (2 * k + 2) (k + 1)) F.K.one ≠ F.K.zero := fun e => by
      have e1 : castZ F.K (Int.ofNat (Frobenius.C (2 * k + 2) (k + 1))) = F.K.zero := by
        show castN F.K _ = _; rw [castN_nsm]; exact e
      match hcast _ e1 with
      | ⟨w, hw⟩ =>
        have e2 : nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one = (ring (2 * (2 * k + 1) + 1 + 1)).zero := by
          rw [← castN_nsm]; show castZ (ring (2 * (2 * k + 1) + 1 + 1)) (Int.ofNat (Frobenius.C (2 * k + 2) (k + 1))) = _
          rw [hw, HasseDavenport.castZ_mul, CubeAp.castP, DetChain.zero_mul']
        have e3 := SplitHasse.cast_S1 k hpr
        rw [Frobenius.nsm_eq_mul, e2, DetChain.zero_mul'] at e3
        have e4 : castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = (ring (2 * (2 * k + 1) + 1 + 1)).zero := e3.trans (DetChain.neg_unique (ring (2 * (2 * k + 1) + 1 + 1)) _ _ ((ring (2 * (2 * k + 1) + 1 + 1)).zero_add _)).symm
        generalize (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = s1 at e4 hS1
        have ha : castZ (ring (2 * (2 * k + 1) + 1 + 1)) a = (ring (2 * (2 * k + 1) + 1 + 1)).zero := by
          rw [show s1 = 2 * -a by rw [show s1 = -(-s1) by lib_int, hS1]; lib_int, HasseDavenport.castZ_mul, CubeAp.castTwo,
            HasseDavenport.castZ_neg] at e4
          cases ZMod.nozd (2 * (2 * k + 1) + 1) hpr _ _ e4 with
          | inl h => exact absurd h (Eisen.two_ne_zero' (2 * (2 * k + 1) + 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
          | inr h =>
            rw [← DetChain.neg_neg' (ring (2 * (2 * k + 1) + 1 + 1)) (castZ (ring (2 * (2 * k + 1) + 1 + 1)) a), h]
            exact (DetChain.neg_unique (ring (2 * (2 * k + 1) + 1 + 1)) _ _ ((ring (2 * (2 * k + 1) + 1 + 1)).zero_add _)).symm
        match HasseDavenport.castZ_zero_dvd _ a ha, hPa with
        | ⟨q, hq⟩, ⟨⟨e, he⟩, ⟨t, ht⟩⟩ =>
          have q0 : q = 0 := HasseDavenport.sq_zero q (CubeAp.small (2 * (2 * k + 1) + 1) a b q hab hq)
          rw [q0] at hq
          have he' : b = 2 * e := he
          have ht' : a + b - 1 = 4 * t := ht
          exact GaussInt.two_ne_one (e - 2 * t) (by rw [show 2 * (e - 2 * t) = 2 * e - 4 * t by lib_int, ← he', ← ht', hq]; lib_int)
    -- p ∤ A
    have hA : ¬ ∃ w, A = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * w := fun hex => match hex with
      | ⟨w, hw⟩ => by
        have z0 : castZ F.K (sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = F.K.zero := by
          rw [show (sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * (-2 * w) by rw [show (sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els) = -(-(sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els)) by lib_int, hSF, hw]; lib_int,
            HasseDavenport.castZ_mul, show castZ F.K (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) = F.K.zero by
              show castN F.K _ = _; rw [castN_nsm]; exact hchar, DetChain.zero_mul']
        rw [z0] at hc1
        have hs : F.K.mul (pw F.K (F.K.neg F.K.one) (k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1) + 1)) (pw F.K (F.K.neg F.K.one) (k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1) + 1)) = F.K.one := by
          rw [← Frobenius.pw_mul, show F.K.mul (F.K.neg F.K.one) (F.K.neg F.K.one) = F.K.one by lib_ring, TwoPower.pwone]
        generalize pw F.K (F.K.neg F.K.one) (k + rep (2 * (2 * k + 1) + 1 + 1 + 1) (k + 1) N * (2 * (2 * k + 1) + 1 + 1 + 1) + 1) = s at hc1 hs
        have hY : pw F.K (nsm F.K (Frobenius.C (2 * k + 2) (k + 1)) F.K.one) (N + 1) = F.K.zero := by
          have h0 : F.K.mul (pw F.K (nsm F.K (Frobenius.C (2 * k + 2) (k + 1)) F.K.one) (N + 1)) s = F.K.zero := by
            rw [← DetChain.neg_neg' F.K (F.K.mul _ s), ← hc1]; exact (DetChain.neg_unique F.K _ _ (F.K.zero_add _)).symm
          generalize Frobenius.pw F.K (nsm F.K (C (2 * k + 2) (k + 1)) F.K.one) (N + 1) = Y at h0 ⊢
          calc Y = F.K.mul (F.K.mul Y s) s := by rw [F.K.mul_assoc, hs, F.K.mul_comm, F.K.one_mul]
            _ = F.K.zero := by rw [h0, DetChain.zero_mul']
        exact pw_ne_zero F.K F.nozd _ hX (N + 1) hY
    have hN : gnorm ⟨A, B⟩ = ipow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) (N + 1) := by
      show A * A + B * B = _
      rw [hAB, hh, P_eq k]; exact rep_pow k (N + 1)
    have hre : A = (gpow ⟨a, b⟩ (N + 1)).re := GaussPow.pow_primary (2 * (2 * k + 1) + 1) hpr a b hab hPa (N + 1) ⟨A, B⟩ hPA hN hA
    rw [hSF, hre]

end FinPow

#print axioms FinPow.rep_two
#print axioms FinPow.rep_pow
#print axioms FinPow.castN_nsm
#print axioms FinPow.pw_ne_zero
#print axioms FinPow.hr
#print axioms FinPow.P_eq
#print axioms FinPow.fin_pow
