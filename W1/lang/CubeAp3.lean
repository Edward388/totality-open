/-
  lang/CubeAp3 — T43, cycle 169: a(𝔽_{p³}) = a_p³ − 3p a_p for y² = x³ + 1 at every p ≡ 1 (mod 6).

  𝔽_{p³} = 𝔽_p[∛c], p = 6t + 7. FinCubicExact over 𝔽_{p³}: ψ₃(1) = −2Z, Z² + 3W² = p³, Z ≡ 1 (mod 3); EisenAp over 𝔽_p:
  ψ₁(1) = −2x, x² + 3y² = p, x ≡ 1 (mod 3). CubeHasse3: ψ₃ ≡ ψ₁³ (mod p), so p | Z would give p | x, impossible. EisenCube:
  Z = x³ − 9xy², i.e.
    cube_ap3     a(𝔽_{p³}) = a_p³ − 3p a_p

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.CubeHasse3
import W1.lang.EisenCube
import W1.lang.CubeAp

namespace CubeAp3

open FTAChain ZMod YMChain FiniteRecChain LibRing GaussInt GaussFactor EisenFactor

theorem small3 (p : Nat) (a b q : Int) (hab : a * a + 3 * (b * b) = Int.ofNat (p + 1 + 1)) (hq : a = Int.ofNat (p + 1 + 1) * q) :
    q * q = 0 := by
  match StrictHasse.sq_nat q, StrictHasse.sq_nat b with
  | ⟨nq, hnq⟩, ⟨nb, hnb⟩ =>
    have e : (p + 1 + 1) * (p + 1 + 1) * (nq * nq) + 3 * (nb * nb) = p + 1 + 1 := Int.ofNat.inj (by
      show Int.ofNat (p + 1 + 1) * Int.ofNat (p + 1 + 1) * Int.ofNat (nq * nq) + 3 * Int.ofNat (nb * nb) = Int.ofNat (p + 1 + 1)
      have hab' := hab
      rw [hq] at hab'
      rw [← hnq, ← hnb]
      exact (show Int.ofNat (p + 1 + 1) * Int.ofNat (p + 1 + 1) * (q * q) + 3 * (b * b) = Int.ofNat (p + 1 + 1) * q * (Int.ofNat (p + 1 + 1) * q) + 3 * (b * b) by lib_int).trans hab')
    cases hn : nq * nq with
    | zero => rw [hnq, hn]; rfl
    | succ n =>
      rw [hn] at e
      exfalso
      have e2 := FermatUnique.add_cancel (p + 1 + 1) _ 0 ((show (p + 1 + 1) + ((p * p + 3 * p + 1) + 1 + (p + 1 + 1) * (p + 1 + 1) * n + 3 * (nb * nb))
        = (p + 1 + 1) * (p + 1 + 1) * (n + 1) + 3 * (nb * nb) by lib_nat).trans e)
      exact Nat.noConfusion ((show (p * p + 3 * p + 1) + 1 + (p + 1 + 1) * (p + 1 + 1) * n + 3 * (nb * nb)
        = (p * p + 3 * p + 1 + (p + 1 + 1) * (p + 1 + 1) * n + 3 * (nb * nb)) + 1 by lib_nat).symm.trans e2)

theorem psi_same (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one = CubicJacob.psi m (ring (2 * m + 1 + 1)).one := rfl

theorem h_gen (K : Nat) : 2 * (3 * K + 3) = 3 * (2 * K + 2) := by lib_nat

/-- **a(𝔽_{p³}) = a_p³ − 3p a_p for y² = x³ + 1** (p = 6t + 7, 𝔽_{p³} = 𝔽_p[∛c]). -/
theorem cube_ap3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (c : Zp (2 * (3 * t + 2) + 1 + 1)) (m : Nat)
    (hJ : 2 * (3 * t + 2) + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero) (hω : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c m ≠ (ring (2 * (3 * t + 2) + 1 + 1)).one) :
    -(FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = (-(FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one)) * (-(FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one)) * (-(FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one)) - 3 * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * (-(FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one)) := by
  have hN1 : 2 * ((3 * t + 2) + 1) = 3 * (2 * t + 2) := by lib_nat
  have hk : (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).h = 3 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3 := CubeHasse3.hF3' t
  have hN3 : 2 * (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).h = 3 * (2 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2) := by rw [hk]; exact h_gen _
  have h3 := EisenAp.p_ne_three (3 * t + 2) (2 * t + 2) hN1
  have hc := CubeHasse3.cube_hasse3 t hpr c m hJ hc0 hω
  rw [← psi_same (3 * t + 2) hpr] at hc
  match EisenAp.eisen_exists (3 * t + 2) hpr (2 * t + 2) hN1,
    FinCubicExact.fin_cubic_trace (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (2 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2) hN3, FinCubicTrace.psi_one_mod3_ff (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (2 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2) hN3 with
  | ⟨x, y, hxy, hx, hS1⟩, ⟨U, W, hUW, hpsi⟩, ⟨T, hT⟩ =>
    generalize (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = s3 at hc hpsi hT ⊢
    generalize (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one) = s1 at hc hS1 ⊢
    -- choose Z with s3 = −2Z
    have hZ : ∃ Z : Int, s3 = -2 * Z ∧ Z * Z = Int.ofNat U * Int.ofNat U := by
      cases hpsi with
      | inl h => exact ⟨-Int.ofNat U, by rw [h]; show 2 * Int.ofNat U = _; lib_int, by lib_int⟩
      | inr h => exact ⟨Int.ofNat U, by rw [h]; show -(2 * Int.ofNat U) = _; lib_int, rfl⟩
    match hZ with
    | ⟨Z, hZs, hZZ⟩ =>
    have hZ1 : ∃ s, Z = 3 * s + 1 := ⟨Z + T, by
      have : -2 * Z = 1 + 3 * T := hZs.symm.trans hT
      rw [show 3 * (Z + T) + 1 = 3 * Z + (1 + 3 * T) by lib_int, ← this]; lib_int⟩
    have hNorm : enorm ⟨Z, Int.ofNat W⟩ = ipow (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) 3 := by
      show Z * Z + 3 * (Int.ofNat W * Int.ofNat W) = 1 * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)
      rw [hZZ]
      have hq : Int.ofNat U * Int.ofNat U + 3 * (Int.ofNat W * Int.ofNat W) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) :=
        congrArg Int.ofNat (hUW.trans ((congrArg (fun z => 2 * z + 1) hk).trans (CubeHasse3.cube_gen t (2 * (3 * t + 2) + 1 + 1 + 1) (by lib_nat))))
      rw [hq]; lib_int
    have hU : ¬ ∃ w, Z = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * w := fun hex => match hex with
      | ⟨w, hw⟩ => by
        have h0 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) s3 = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
          rw [hZs, hw, show -2 * (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * w) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) * (-2 * w) by lib_int,
            HasseDavenport.castZ_mul, CubeAp.castP, DetChain.zero_mul']
        rw [h0] at hc
        have h1 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) s1 = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
          cases ZMod.nozd (2 * (3 * t + 2) + 1) hpr _ _ hc.symm with
          | inl h => cases ZMod.nozd (2 * (3 * t + 2) + 1) hpr _ _ h with
            | inl h' => exact h'
            | inr h' => exact h'
          | inr h => exact h
        have hx0 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) x = (ring (2 * (3 * t + 2) + 1 + 1)).zero := by
          rw [hS1, show -2 * x = 2 * -x by lib_int, HasseDavenport.castZ_mul, CubeAp.castTwo, HasseDavenport.castZ_neg] at h1
          cases ZMod.nozd (2 * (3 * t + 2) + 1) hpr _ _ h1 with
          | inl h => exact absurd h (Eisen.two_ne_zero' (2 * (3 * t + 2) + 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
          | inr h =>
            rw [← DetChain.neg_neg' (ring (2 * (3 * t + 2) + 1 + 1)) (castZ (ring (2 * (3 * t + 2) + 1 + 1)) x), h]
            exact (DetChain.neg_unique (ring (2 * (3 * t + 2) + 1 + 1)) _ _ ((ring (2 * (3 * t + 2) + 1 + 1)).zero_add _)).symm
        match HasseDavenport.castZ_zero_dvd _ x hx0, hx with
        | ⟨q, hq⟩, ⟨s, hs⟩ =>
          have q0 : q = 0 := HasseDavenport.sq_zero q (small3 (2 * (3 * t + 2) + 1) x y q hxy hq)
          rw [q0] at hq
          exact EisenAp.three_ne_r (-s) 1 (fun e => Nat.noConfusion e) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
            (by show _ = 1; rw [show 3 * -s = -(3 * s + 1) + 1 by lib_int, ← hs, hq]; lib_int)
    have hre := EisenCube.eisen_cube (2 * (3 * t + 2) + 1) hpr h3 x y hxy hx ⟨Z, Int.ofNat W⟩ hNorm hU hZ1
    have hre' : Z = x * x * x - 9 * (x * (y * y)) := hre
    rw [hZs, hS1, hre', ← hxy]; lib_int

end CubeAp3

#print axioms CubeAp3.small3
#print axioms CubeAp3.psi_same
#print axioms CubeAp3.h_gen
#print axioms CubeAp3.cube_ap3
