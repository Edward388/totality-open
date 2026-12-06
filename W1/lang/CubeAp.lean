/-
  lang/CubeAp — T43, cycle 163: a(𝔽_{p³}) = a_p³ − 3p a_p for y² = x³ − x at every p ≡ 1 (mod 12).

  S₁ = Σ_{𝔽_p} χ(x³ − x) = −a_p = −2a (SignCM3, a + bi primary of norm p), S₃ = Σ_{𝔽_{p³}} χ(z³ − z) = −2A (CubeTrace,
  A + Bi primary of norm p³). CubeHasse: S₃ ≡ S₁³ (mod p). If p | A then p | S₁, so p | a, impossible for 0 < a² < p.
  GaussCube then gives A = a³ − 3ab² = Re π³, i.e.
    cube_ap      a(𝔽_{p³}) = a_p³ − 3p a_p
  the third coefficient of the local zeta function: with α + β = a_p, αβ = p, a(𝔽_{p³}) = α³ + β³ — the Hecke L-factor of
  ψ at p governs the point count over 𝔽_{p³} as well.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.CubeHasse
import W1.lang.GaussCube
import W1.lang.SignCM3
import W1.lang.GaussAp
import W1.lang.Eisen

namespace CubeAp

open FTAChain ZMod YMChain FiniteRecChain LibRing GaussInt GaussFactor

theorem castP (p : Nat) : castZ (ring (p + 1)) (Int.ofNat (p + 1 + 1)) = (ring (p + 1)).zero := by
  show castN (ring (p + 1)) (p + 1 + 1) = _
  rw [IntCast.castN_mk]; exact Subtype.ext (ZMod.dv_md_zero (p + 1) _ ⟨1, by lib_nat⟩)

theorem castTwo {R : Type} (K : DetChain.CRing R) : castZ K 2 = K.add K.one K.one := by
  show K.add K.one (K.add K.one K.zero) = _
  rw [DetChain.add_zero']

/-- a² + b² = p with a = p q forces q = 0. -/
theorem small (p : Nat) (a b q : Int) (hab : a * a + b * b = Int.ofNat (p + 1 + 1)) (hq : a = Int.ofNat (p + 1 + 1) * q) :
    q * q = 0 := by
  match StrictHasse.sq_nat q, StrictHasse.sq_nat b with
  | ⟨nq, hnq⟩, ⟨nb, hnb⟩ =>
    have e : (p + 1 + 1) * (p + 1 + 1) * (nq * nq) + nb * nb = p + 1 + 1 := Int.ofNat.inj (by
      show Int.ofNat (p + 1 + 1) * Int.ofNat (p + 1 + 1) * Int.ofNat (nq * nq) + Int.ofNat (nb * nb) = Int.ofNat (p + 1 + 1)
      have hab' := hab
      rw [hq] at hab'
      rw [← hnq, ← hnb]
      exact (show Int.ofNat (p + 1 + 1) * Int.ofNat (p + 1 + 1) * (q * q) + b * b = Int.ofNat (p + 1 + 1) * q * (Int.ofNat (p + 1 + 1) * q) + b * b by lib_int).trans hab')
    cases hn : nq * nq with
    | zero => rw [hnq, hn]; rfl
    | succ n =>
      rw [hn] at e
      exfalso
      have e2 := FermatUnique.add_cancel (p + 1 + 1) _ 0 ((show (p + 1 + 1) + ((p * p + 3 * p + 1) + 1 + (p + 1 + 1) * (p + 1 + 1) * n + nb * nb)
        = (p + 1 + 1) * (p + 1 + 1) * (n + 1) + nb * nb by lib_nat).trans e)
      exact Nat.noConfusion ((show (p * p + 3 * p + 1) + 1 + (p + 1 + 1) * (p + 1 + 1) * n + nb * nb
        = (p * p + 3 * p + 1 + (p + 1 + 1) * (p + 1 + 1) * n + nb * nb) + 1 by lib_nat).symm.trans e2)

/-- **a(𝔽_{p³}) = a_p³ − 3p a_p** (p = 4k + 5 ≡ 1 mod 12, 𝔽_{p³} = 𝔽_p[∛c]). -/
theorem cube_ap (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (c : Zp (2 * (2 * k + 1) + 1 + 1)) (m : Nat)
    (hJ : 2 * (2 * k + 1) + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * (2 * k + 1) + 1 + 1)).zero) (hω : Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) c m ≠ (ring (2 * (2 * k + 1) + 1 + 1)).one) :
    -(sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = (-(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))) * (-(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))) * (-(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))) - 3 * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * (-(sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))) := by
  match GaussAp.exists_i k hpr with
  | ⟨i, hi⟩ =>
  match CubeTrace.cube_trace (2 * k + 1) c m hpr hJ hc0 hω i hi, SignCM3.ap_primary k hpr with
  | ⟨A, B, hAB, hPA, hS3⟩, ⟨a, b, hab, hPa, hS1⟩ =>
    have hc := CubeHasse.cube_hasse k hpr c m hJ hc0 hω
    generalize (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = s3 at hS3 hc ⊢
    generalize (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) = s1 at hS1 hc ⊢
    have hA : ¬ ∃ w, A = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * w := fun hex => match hex with
      | ⟨w, hw⟩ => by
        have h3 : castZ (ring (2 * (2 * k + 1) + 1 + 1)) s3 = (ring (2 * (2 * k + 1) + 1 + 1)).zero := by
          rw [show s3 = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * (-2 * w) by rw [show s3 = -(-s3) by lib_int, hS3, hw]; lib_int,
            HasseDavenport.castZ_mul, castP, DetChain.zero_mul']
        rw [h3] at hc
        have h1 : castZ (ring (2 * (2 * k + 1) + 1 + 1)) s1 = (ring (2 * (2 * k + 1) + 1 + 1)).zero := by
          cases ZMod.nozd (2 * (2 * k + 1) + 1) hpr _ _ hc.symm with
          | inl h => cases ZMod.nozd (2 * (2 * k + 1) + 1) hpr _ _ h with
            | inl h' => exact h'
            | inr h' => exact h'
          | inr h => exact h
        have ha : castZ (ring (2 * (2 * k + 1) + 1 + 1)) a = (ring (2 * (2 * k + 1) + 1 + 1)).zero := by
          rw [show s1 = 2 * -a by rw [show s1 = -(-s1) by lib_int, hS1]; lib_int, HasseDavenport.castZ_mul, castTwo,
            HasseDavenport.castZ_neg] at h1
          cases ZMod.nozd (2 * (2 * k + 1) + 1) hpr _ _ h1 with
          | inl h => exact absurd h (Eisen.two_ne_zero' (2 * (2 * k + 1) + 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
          | inr h =>
            rw [← DetChain.neg_neg' (ring (2 * (2 * k + 1) + 1 + 1)) (castZ (ring (2 * (2 * k + 1) + 1 + 1)) a), h]
            exact (DetChain.neg_unique (ring (2 * (2 * k + 1) + 1 + 1)) _ _ ((ring (2 * (2 * k + 1) + 1 + 1)).zero_add _)).symm
        match HasseDavenport.castZ_zero_dvd _ a ha with
        | ⟨q, hq⟩ =>
          have q0 : q = 0 := HasseDavenport.sq_zero q (small (2 * (2 * k + 1) + 1) a b q hab hq)
          rw [q0] at hq
          match hPa with
          | ⟨⟨e, he⟩, ⟨t, ht⟩⟩ =>
            have he' : b = 2 * e := he
            have ht' : a + b - 1 = 4 * t := ht
            exact GaussInt.two_ne_one (e - 2 * t) (by rw [show 2 * (e - 2 * t) = 2 * e - 4 * t by lib_int, ← he', ← ht', hq]; lib_int)
    have hN : gnorm ⟨A, B⟩ = ipow (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) 3 := by
      show A * A + B * B = 1 * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)
      rw [hAB]; show Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) = _; lib_int
    have hre := GaussCube.cube_primary (2 * (2 * k + 1) + 1) hpr a b hab hPa ⟨A, B⟩ hPA hN hA
    have hre' : A = a * a * a - 3 * (a * (b * b)) := hre
    rw [hS3, hS1, hre', ← hab]; lib_int

end CubeAp

#print axioms CubeAp.castP
#print axioms CubeAp.castTwo
#print axioms CubeAp.small
#print axioms CubeAp.cube_ap
