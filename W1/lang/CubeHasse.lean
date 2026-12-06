/-
  lang/CubeHasse — T43, cycle 162: a(𝔽_{p³}) ≡ a_p³ (mod p) for y² = x³ − x at p ≡ 1 (mod 12).

  S₁ = Σ_{𝔽_p} χ(x³ − x), S₃ = Σ_{𝔽_{p³}} χ(z³ − z), 𝔽_{p³} = 𝔽_p[∛c] (CubicInst.ffc), p = 4k + 5.
    castN_cubic, castZ_cubic   ℤ → 𝔽_{p³} lands in 𝔽_p
    hF3, idx…                  h = (p³ − 1)/2 = a + (a + a p) p,  h/2 = c + (c + c p) p,  a = 2k + 2, c = k + 1
    cast_S3                    S₃ ≡ −C(a, c)³ (−1)^(k+1)               (FinHasse over 𝔽_{p³}, Lucas twice)
    cube_hasse                 S₃ ≡ S₁³ (mod p)                          (HasseCM over 𝔽_p)
  With a = −S: a(𝔽_{p³}) ≡ a_p³ (mod p), the shadow of a(𝔽_{p³}) = a_p³ − 3p a_p; since p ∤ a_p, p ∤ a(𝔽_{p³}).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.SplitHasse
import W1.lang.CubeTrace

namespace CubeHasse

open FTAChain ZMod YMChain FiniteRecChain LibRing Frobenius

section Cub
variable {S : Type} (K : DetChain.CRing S) (c : S)

theorem castN_cubic : ∀ n, castN (Cubic.cubic K c) n = (castN K n, K.zero, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Cubic.cubic K c).add (Cubic.cubic K c).one (castN (Cubic.cubic K c) n) = (K.add K.one (castN K n), K.zero, K.zero)
    rw [castN_cubic n]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · show K.add K.zero K.zero = K.zero; exact K.zero_add _
      · show K.add K.zero K.zero = K.zero; exact K.zero_add _

theorem castZ_cubic (z : Int) : castZ (Cubic.cubic K c) z = (castZ K z, K.zero, K.zero) := by
  rw [IntCast.castZ_repr, IntCast.castZ_repr K z, castN_cubic, castN_cubic]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
    · show K.add K.zero (K.neg K.zero) = K.zero; lib_ring

end Cub

theorem negone_odd_mul {R : Type} (K : DetChain.CRing R) (s t : Nat) :
    Frobenius.pw K (K.neg K.one) (2 * s + t) = Frobenius.pw K (K.neg K.one) t := by
  rw [HasseCM.pw_add', SplitHasse.negone_even, K.one_mul]

theorem hF3 (k : Nat) : 4 * (2 * k + 1) * (2 * k + 1) * (2 * k + 1) + 18 * (2 * k + 1) * (2 * k + 1) + 27 * (2 * k + 1) + 12 + 1 = 2 * (16 * k * k * k + 60 * k * k + 75 * k + 30) + 2 := by lib_nat
theorem idx3a (k : Nat) : 2 * (16 * k * k * k + 60 * k * k + 75 * k + 30) + 2 = (2 * k + 2) + ((2 * k + 2) + (2 * k + 2) * (2 * (2 * k + 1) + 1 + 1 + 1)) * (2 * (2 * k + 1) + 1 + 1 + 1) := by lib_nat
theorem idx3c (k : Nat) : 16 * k * k * k + 60 * k * k + 75 * k + 30 + 1 = ((k + 1) * (2 * (2 * k + 1) + 1 + 1 + 1) + (k + 1)) * (2 * (2 * k + 1) + 1 + 1 + 1) + (k + 1) := by lib_nat
theorem idx3e (k : Nat) : 16 * k * k * k + 60 * k * k + 75 * k + 30 + 1 = 2 * (8 * k * k * k + 30 * k * k + 37 * k + 15) + (k + 1) := by lib_nat

variable (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (c : Zp (2 * (2 * k + 1) + 1 + 1)) (m : Nat)
  (hJ : 2 * (2 * k + 1) + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * (2 * k + 1) + 1 + 1)).zero) (hω : Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) c m ≠ (ring (2 * (2 * k + 1) + 1 + 1)).one)

theorem nsm_prod {R : Type} (K : DetChain.CRing R) (x y : Nat) : nsm K (x * y) K.one = K.mul (nsm K x K.one) (nsm K y K.one) := by
  rw [Frobenius.nsm_mul_nat, Frobenius.nsm_eq_mul, K.mul_comm]

theorem neg_one_cubic {S : Type} (K : DetChain.CRing S) (c : S) :
    (Cubic.cubic K c).neg (Cubic.cubic K c).one = (K.neg K.one, K.zero, K.zero) :=
  Prod.ext rfl (Prod.ext (DetChain.neg_unique K _ _ (K.zero_add _)).symm (DetChain.neg_unique K _ _ (K.zero_add _)).symm)

/-- **S₃ ≡ −C(2k + 2, k + 1)³ (−1)^(k+1) in 𝔽_p.** -/
theorem cast_S3 :
    castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = (ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one) (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one)) (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1))) := by
  have hk : (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).h = 2 * (16 * k * k * k + 60 * k * k + 75 * k + 30) + 2 := hF3 k
  have e1 := FinCast.cast_sum_ff (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω))
  rw [hk] at e1
  have e2 := e1.trans (FinHasse.fin_hasse (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (16 * k * k * k + 60 * k * k + 75 * k + 30) hk)
  have proj : ∀ (Cn e : Nat), castZ (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K.neg (nsm (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K Cn (Frobenius.pw (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K ((CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K.neg (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K.one) e)) →
      castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (nsm (ring (2 * (2 * k + 1) + 1 + 1)) Cn (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) e)) := fun Cn e h => by
    have h3 := congrArg Prod.fst h
    rw [show castZ (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).K (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = castZ (Cubic.cubic (ring (2 * (2 * k + 1) + 1 + 1)) c) (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) from rfl, castZ_cubic] at h3
    refine h3.trans ?_
    show ((Cubic.cubic (ring (2 * (2 * k + 1) + 1 + 1)) c).neg (nsm (Cubic.cubic (ring (2 * (2 * k + 1) + 1 + 1)) c) Cn (Frobenius.pw (Cubic.cubic (ring (2 * (2 * k + 1) + 1 + 1)) c) ((Cubic.cubic (ring (2 * (2 * k + 1) + 1 + 1)) c).neg (Cubic.cubic (ring (2 * (2 * k + 1) + 1 + 1)) c).one) e))).1 = _
    rw [neg_one_cubic, CubicFrob.pw_embed3, CubicFrob.nsm_cubic]
    rfl
  have e4 := proj _ _ e2
  rw [e4, Frobenius.nsm_eq_mul, idx3e k, negone_odd_mul, idx3a k, ← idx3e k, idx3c k,
    Lucas.lucas (ring (2 * (2 * k + 1) + 1 + 1)) (2 * (2 * k + 1) + 1) hpr (ZMod.char_p _) (2 * k + 2) (k + 1) (SplitHasse.lt_p k) (SplitHasse.lt_p' k),
    nsm_prod,
    Lucas.lucas (ring (2 * (2 * k + 1) + 1 + 1)) (2 * (2 * k + 1) + 1) hpr (ZMod.char_p _) (2 * k + 2) (k + 1) (SplitHasse.lt_p k) (SplitHasse.lt_p' k),
    nsm_prod]

/-- **S₃ ≡ S₁³ (mod p)**, i.e. a(𝔽_{p³}) ≡ a_p³. -/
theorem cube_hasse :
    castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * k + 1) c m hpr hJ hc0 hω).els) = (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul (castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))) (castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))))) (castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))) := by
  rw [cast_S3, SplitHasse.cast_S1 k hpr, Frobenius.nsm_eq_mul (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1))]
  have hs : (ring (2 * (2 * k + 1) + 1 + 1)).mul (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1)) = (ring (2 * (2 * k + 1) + 1 + 1)).one := by
    rw [← Frobenius.pw_mul, show (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = (ring (2 * (2 * k + 1) + 1 + 1)).one by lib_ring, TwoPower.pwone]
  generalize (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1)) = Q at hs ⊢
  generalize (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one) = M
  rw [show (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul M Q)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul M Q))) ((ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul M Q))
      = (ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul M M) M) Q) ((ring (2 * (2 * k + 1) + 1 + 1)).mul Q Q)) by lib_ring, hs]
  lib_ring

end CubeHasse

#print axioms CubeHasse.castN_cubic
#print axioms CubeHasse.castZ_cubic
#print axioms CubeHasse.negone_odd_mul
#print axioms CubeHasse.hF3
#print axioms CubeHasse.idx3a
#print axioms CubeHasse.idx3c
#print axioms CubeHasse.idx3e
#print axioms CubeHasse.nsm_prod
#print axioms CubeHasse.neg_one_cubic
#print axioms CubeHasse.cast_S3
#print axioms CubeHasse.cube_hasse
