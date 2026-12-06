/-
  lang/CubeHasse3 — T43, cycle 168: y² = x³ + 1 at p = 6t + 7: S(𝔽_{p³}) ≡ S(𝔽_p)³ (mod p).

  S₁ = ψ(1) over 𝔽_p, S₃ = ψ(1) over 𝔽_{p³} = 𝔽_p[∛c] (CubicInst.ffc).
    hF3', idx…      h = (p³ − 1)/2 = a + (a + ap)p, 2h/3 = c + (c + cp)p, a = 3t + 3, c = 2t + 2
    cast_S3'        S₃ ≡ −C(a, c)³                  (FinHasse3 over 𝔽_{p³}, Lucas twice)
    cube_hasse3     S₃ ≡ S₁³ (mod p)                 (SplitHasse3.cast_S1_3)

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.CubeHasse
import W1.lang.SplitHasse3
import W1.lang.FermatUnique

namespace CubeHasse3

open FTAChain ZMod YMChain FiniteRecChain LibRing Frobenius

theorem ia_gen (t P : Nat) : 3 * (t * (1 + P + P * P) + P + P * P) + 3 = (3 * t + 3) + ((3 * t + 3) + (3 * t + 3) * P) * P := by lib_nat
theorem ic_gen (t P : Nat) : 2 * (t * (1 + P + P * P) + P + P * P) + 2 = ((2 * t + 2) * P + (2 * t + 2)) * P + (2 * t + 2) := by lib_nat

theorem cube_gen (t P : Nat) (h : 6 * t + 7 = P) : 2 * (3 * (t * (1 + P + P * P) + P + P * P) + 3) + 1 = P * (P * P) := by
  have e : 6 * t * (1 + P + P * P) + 7 * (1 + P + P * P) = P + P * P + P * (P * P) := by
    rw [show 6 * t * (1 + P + P * P) + 7 * (1 + P + P * P) = (6 * t + 7) * (1 + P + P * P) by lib_nat, h]; lib_nat
  apply FermatUnique.add_cancel (P + P * P)
  rw [show P + P * P + (2 * (3 * (t * (1 + P + P * P) + P + P * P) + 3) + 1) = 6 * t * (1 + P + P * P) + 7 * (1 + P + P * P) by lib_nat, e]

theorem two_cancel (a b : Nat) (h : 2 * a + 1 = 2 * b + 1) : a = b :=
  Int.ofNat.inj (CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) _ _ (congrArg Int.ofNat (Nat.succ.inj h)))

theorem hF3' (t : Nat) : 4 * (3 * t + 2) * (3 * t + 2) * (3 * t + 2) + 18 * (3 * t + 2) * (3 * t + 2) + 27 * (3 * t + 2) + 12 + 1 = 3 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3 :=
  two_cancel _ _ ((CubicInst.cube_form (3 * t + 2)).symm.trans (cube_gen t (2 * (3 * t + 2) + 1 + 1 + 1) (by lib_nat)).symm)

theorem ia (t : Nat) : 3 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3 = (3 * t + 3) + ((3 * t + 3) + (3 * t + 3) * (2 * (3 * t + 2) + 1 + 1 + 1)) * (2 * (3 * t + 2) + 1 + 1 + 1) := ia_gen t (2 * (3 * t + 2) + 1 + 1 + 1)
theorem ic (t : Nat) : 2 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2 = ((2 * t + 2) * (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * t + 2)) * (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * t + 2) := ic_gen t (2 * (3 * t + 2) + 1 + 1 + 1)

variable (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (c : Zp (2 * (3 * t + 2) + 1 + 1)) (m : Nat)
  (hJ : 2 * (3 * t + 2) + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero) (hω : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c m ≠ (ring (2 * (3 * t + 2) + 1 + 1)).one)

theorem cast_S3' : castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = (ring (2 * (3 * t + 2) + 1 + 1)).neg ((ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one) (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one)) (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one)) := by
  have hk : (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).h = 3 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3 := hF3' t
  have e1 : castZ (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.neg (nsm (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K (Frobenius.C (3 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3) (2 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 2)) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) := by
    show castZ (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) ((CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.add (FinCubic.cube (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) x) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one)) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).els) = _
    rw [FinCast.cast_sum_ff, hk]
    rw [sumK_ext (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K _ (fun x => Frobenius.pw (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K ((CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.add (Frobenius.pw (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K x 3) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) (3 * (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + 3)) (fun x => by
      rw [show FinCubic.cube (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) x = Frobenius.pw (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K x 3 by
        show (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.mul x ((CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.mul x x) = (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.mul ((CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.mul ((CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.mul (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one x) x) x; lib_ring])]
    exact FinHasse3.fin_hasse3 (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (t * (1 + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) + (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * (3 * t + 2) + 1 + 1 + 1) * (2 * (3 * t + 2) + 1 + 1 + 1)) hk
  have proj : ∀ Cn : Nat, castZ (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.neg (nsm (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K Cn (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) →
      castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (nsm (ring (2 * (3 * t + 2) + 1 + 1)) Cn (ring (2 * (3 * t + 2) + 1 + 1)).one) := fun Cn h => by
    have h3 := congrArg Prod.fst h
    rw [show castZ (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = castZ (Cubic.cubic (ring (2 * (3 * t + 2) + 1 + 1)) c) (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) from rfl, CubeHasse.castZ_cubic] at h3
    refine h3.trans ?_
    show ((Cubic.cubic (ring (2 * (3 * t + 2) + 1 + 1)) c).neg (nsm (Cubic.cubic (ring (2 * (3 * t + 2) + 1 + 1)) c) Cn (Cubic.cubic (ring (2 * (3 * t + 2) + 1 + 1)) c).one)).1 = _
    rw [CubicFrob.nsm_cubic]
    rfl
  rw [proj _ e1, ia t, ic t,
    Lucas.lucas (ring (2 * (3 * t + 2) + 1 + 1)) (2 * (3 * t + 2) + 1) hpr (ZMod.char_p _) (3 * t + 3) (2 * t + 2) (SplitHasse3.lt3 t) (SplitHasse3.lt3' t),
    CubeHasse.nsm_prod,
    Lucas.lucas (ring (2 * (3 * t + 2) + 1 + 1)) (2 * (3 * t + 2) + 1) hpr (ZMod.char_p _) (3 * t + 3) (2 * t + 2) (SplitHasse3.lt3 t) (SplitHasse3.lt3' t),
    CubeHasse.nsm_prod]

/-- **S₃ ≡ S₁³ (mod p)** for y² = x³ + 1. -/
theorem cube_hasse3 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω) (CubicInst.ffc (3 * t + 2) c m hpr hJ hc0 hω).K.one) = (ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one)) (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one))) (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one)) := by
  rw [cast_S3', SplitHasse3.cast_S1_3 t hpr]
  generalize (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one) = M
  lib_ring

end CubeHasse3

#print axioms CubeHasse3.ia_gen
#print axioms CubeHasse3.ic_gen
#print axioms CubeHasse3.cube_gen
#print axioms CubeHasse3.two_cancel
#print axioms CubeHasse3.hF3'
#print axioms CubeHasse3.ia
#print axioms CubeHasse3.ic
#print axioms CubeHasse3.cast_S3'
#print axioms CubeHasse3.cube_hasse3
