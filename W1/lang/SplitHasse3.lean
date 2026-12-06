/-
  lang/SplitHasse3 — T43, cycle 103: y² = x³ + 1 at a split prime p = 6t + 7: S(𝔽_{p²}) ≡ −S(𝔽_p)² (mod p).

  S₁ = Σ_{𝔽_p} χ(x³ + 1) = ψ(1),  S₂ = Σ_{𝔽_{p²}} χ(z³ + 1)  (𝔽_{p²} = 𝔽_p[√n]).
    cast_chi_p        castZ(χ(z)) = z^((p−1)/2) in 𝔽_p, any odd p
    hasse_eisen'      HasseEisen.hasse_eisen transported to the index form p = 2m + 3
    cast_S1_3         S₁ ≡ −C(3t + 3, 2t + 2)
    cast_S2_3         S₂ ≡ −C(3t + 3, 2t + 2)²       (FinHasse3 over 𝔽_{p²}, Lucas: (p²−1)/2 = a + ap, (p²−1)/3 = c + cp)
    split_hasse3      S₂ ≡ −S₁² (mod p)

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.FinHasse3
import W1.lang.SplitHasse
import W1.lang.FinCubicExact

namespace SplitHasse3

open FTAChain ZMod YMChain FiniteRecChain LibRing Frobenius

theorem cast_chi_p (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (z : Zp (2 * m + 1 + 1)) :
    castZ (ring (2 * m + 1 + 1)) (QChar.chi m z) = Frobenius.pw (ring (2 * m + 1 + 1)) z (m + 1) := by
  by_cases hz : z = (ring (2 * m + 1 + 1)).zero
  · rw [hz]
    show castZ (ring (2 * m + 1 + 1)) (QChar.chi m (ring (2 * m + 1 + 1)).zero) = _
    rw [QChar.chi_zero]
    exact (HasseCM.pw_zero_succ (ring (2 * m + 1 + 1)) m).symm
  · cases Euler.euler_pm m hpr z hz with
    | inl h =>
      rw [QChar.chi_one_of m z hz h, h]
      show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).zero = _
      exact DetChain.add_zero' (ring (2 * m + 1 + 1)) _
    | inr h =>
      have h' : Frobenius.pw (ring (2 * m + 1 + 1)) z (m + 1) ≠ (ring (2 * m + 1 + 1)).one := fun e => QChar.ne_pm m (h.symm.trans e)
      rw [QChar.chi_neg_of m z hz h', h]
      show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).zero) = _
      rw [DetChain.add_zero']

theorem hasse_eisen' (t J : Nat) (hJ : 6 * t + 5 = J) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) :
    sumK (ring (J + 1)) (fun x => Frobenius.pw (ring (J + 1)) ((ring (J + 1)).add (Frobenius.pw (ring (J + 1)) x 3) (ring (J + 1)).one) (3 * t + 3)) (CMInert.allZ (J + 1) (J + 1 + 1))
      = (ring (J + 1)).neg (nsm (ring (J + 1)) (C (3 * t + 3) (2 * t + 2)) (ring (J + 1)).one) := by
  subst hJ
  exact HasseEisen.hasse_eisen t hpr

theorem cast_S1_3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) :
    castZ (ring (2 * (3 * t + 2) + 1 + 1)) (CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one) := by
  show castZ (ring (2 * (3 * t + 2) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (3 * t + 2) ((ring (2 * (3 * t + 2) + 1 + 1)).add (CubicJacob.cube (3 * t + 2) x) (ring (2 * (3 * t + 2) + 1 + 1)).one)) (ConicSum.L (3 * t + 2))) = _
  rw [IntCast.castZ_sum, sumK_ext (ring (2 * (3 * t + 2) + 1 + 1)) _ _ (fun x => cast_chi_p (3 * t + 2) hpr _)]
  rw [sumK_ext (ring (2 * (3 * t + 2) + 1 + 1)) _ (fun x => Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) ((ring (2 * (3 * t + 2) + 1 + 1)).add (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) x 3) (ring (2 * (3 * t + 2) + 1 + 1)).one) (3 * t + 3)) (fun x => by
    rw [show CubicJacob.cube (3 * t + 2) x = Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) x 3 by show (ring (2 * (3 * t + 2) + 1 + 1)).mul x ((ring (2 * (3 * t + 2) + 1 + 1)).mul x x) = (ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul (ring (2 * (3 * t + 2) + 1 + 1)).one x) x) x; lib_ring])]
  exact hasse_eisen' t (2 * (3 * t + 2) + 1) (by lib_nat) hpr

theorem hF3 (t : Nat) : (2 * (3 * t + 2) + 1 + 1 + 1 + 1) * (3 * t + 2 + 1) = 3 * (6 * t * t + 14 * t + 7) + 3 := by lib_nat
theorem ia3 (t : Nat) : 3 * (6 * t * t + 14 * t + 7) + 3 = (3 * t + 3) + (3 * t + 3) * (2 * (3 * t + 2) + 1 + 1 + 1) := by lib_nat
theorem ic3 (t : Nat) : 2 * (6 * t * t + 14 * t + 7) + 2 = (2 * t + 2) * (2 * (3 * t + 2) + 1 + 1 + 1) + (2 * t + 2) := by lib_nat
theorem lt3 (t : Nat) : 3 * t + 3 < 2 * (3 * t + 2) + 1 + 1 + 1 := Nat.le.intro (k := 3 * t + 3) (by lib_nat)
theorem lt3' (t : Nat) : 2 * t + 2 < 2 * (3 * t + 2) + 1 + 1 + 1 := Nat.le.intro (k := 4 * t + 4) (by lib_nat)

theorem cast_S2_3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) :
    castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one) := by
  have hk : (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = 3 * (6 * t * t + 14 * t + 7) + 3 := hF3 t
  have h2 : castZ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one)
      = (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.neg (nsm (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one) := by
    show castZ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (3 * t + 2) hpr n hn) ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.add (FinCubic.cube (Fq2Inst.ffq (3 * t + 2) hpr n hn) x) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one)) (Fq2Inst.ffq (3 * t + 2) hpr n hn).els) = _
    rw [FinCast.cast_sum_ff, hk]
    rw [sumK_ext (Fq2Inst.ffq (3 * t + 2) hpr n hn).K _ (fun x => Frobenius.pw (Fq2Inst.ffq (3 * t + 2) hpr n hn).K ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.add (Frobenius.pw (Fq2Inst.ffq (3 * t + 2) hpr n hn).K x 3) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one) (3 * (6 * t * t + 14 * t + 7) + 3)) (fun x => by
      rw [show FinCubic.cube (Fq2Inst.ffq (3 * t + 2) hpr n hn) x = Frobenius.pw (Fq2Inst.ffq (3 * t + 2) hpr n hn).K x 3 by show (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.mul x ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.mul x x) = (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.mul ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.mul ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.mul (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one x) x) x; lib_ring])]
    rw [FinHasse3.fin_hasse3 (Fq2Inst.ffq (3 * t + 2) hpr n hn) (6 * t * t + 14 * t + 7) hk, ia3 t, ic3 t,
      Lucas.lucas (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (2 * (3 * t + 2) + 1) hpr (QuadFrob.char_quad (2 * (3 * t + 2) + 1) n) (3 * t + 3) (2 * t + 2) (lt3 t) (lt3' t)]
  have h := congrArg Prod.fst h2
  rw [show castZ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K = castZ (Quad.quad (ring (2 * (3 * t + 2) + 1 + 1)) n) from rfl, FinCast.castZ_quad] at h
  refine h.trans ?_
  show (ring (2 * (3 * t + 2) + 1 + 1)).neg (nsm (Quad.quad (ring (2 * (3 * t + 2) + 1 + 1)) n) _ ((ring (2 * (3 * t + 2) + 1 + 1)).one, (ring (2 * (3 * t + 2) + 1 + 1)).zero)).1 = _
  rw [QuadFrob.nsm_quad]

/-- **y² = x³ + 1 at split p = 6t + 7: S₂ ≡ −S₁² (mod p).** -/
theorem split_hasse3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) :
    castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one)
      = (ring (2 * (3 * t + 2) + 1 + 1)).neg ((ring (2 * (3 * t + 2) + 1 + 1)).mul (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one)) (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (CubicJacob.psi (3 * t + 2) (ring (2 * (3 * t + 2) + 1 + 1)).one))) := by
  rw [cast_S2_3 t hpr n hn, cast_S1_3 t hpr, nsm_mul_nat, nsm_eq_mul _ _ (nsm _ _ _)]
  lib_ring

end SplitHasse3

#print axioms SplitHasse3.cast_chi_p
#print axioms SplitHasse3.hasse_eisen'
#print axioms SplitHasse3.cast_S1_3
#print axioms SplitHasse3.hF3
#print axioms SplitHasse3.ia3
#print axioms SplitHasse3.ic3
#print axioms SplitHasse3.lt3
#print axioms SplitHasse3.lt3'
#print axioms SplitHasse3.cast_S2_3
#print axioms SplitHasse3.split_hasse3
