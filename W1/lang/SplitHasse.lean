/-
  lang/SplitHasse — T43, cycle 100: at a split prime p = 4k + 5, the trace over 𝔽_{p²} is −(trace over 𝔽_p)² mod p.

  S₁ = Σ_{x ∈ 𝔽_p} χ(x³ − x),  S₂ = Σ_{z ∈ 𝔽_{p²}} χ(z³ − z)  (𝔽_{p²} = 𝔽_p[√n], Fq2Inst.ffq).
    negone_even     (−1)^(2s) = 1
    hF              h(𝔽_{p²}) = (p² − 1)/2 = 2m + 2,  m = 4k² + 10k + 5
    cast_S2         S₂ ≡ −C(2m + 2, m + 1)                         (FinCast + FinHasse over 𝔽_{p²})
    lucas_S2        C(2m + 2, m + 1) ≡ C(2k + 2, k + 1)² (mod p)    (Lucas: (p²−1)/2 = a + a p, (p²−1)/4 = c + c p)
    cast_S1         S₁ ≡ −(−1)^(k+1) C(2k + 2, k + 1)               (HasseCM, GaussCong)
    split_hasse     S₂ ≡ −S₁² (mod p)
  With S₁ = −a_p, S₂ = −a(𝔽_{p²}): a(𝔽_{p²}) ≡ a_p² (mod p), the shadow mod p of a(𝔽_{p²}) = a_p² − 2p (Hasse–Davenport).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.FinHasse
import W1.lang.FinCast
import W1.lang.Lucas
import W1.lang.Fq2Inst
import W1.lang.GaussCong
import W1.lang.FinSign

namespace SplitHasse

open FTAChain ZMod YMChain FiniteRecChain LibRing Frobenius

theorem negone_even {R : Type} (K : DetChain.CRing R) : ∀ s, Frobenius.pw K (K.neg K.one) (2 * s) = K.one
  | 0 => rfl
  | s + 1 => by
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by lib_nat]
    show K.mul (K.mul (Frobenius.pw K (K.neg K.one) (2 * s)) (K.neg K.one)) (K.neg K.one) = K.one
    rw [negone_even K s]
    lib_ring

theorem hF (k : Nat) : (2 * (2 * k + 1) + 1 + 1 + 1 + 1) * (2 * k + 1 + 1) = 2 * (4 * k * k + 10 * k + 5) + 2 := by lib_nat

theorem idx_a (k : Nat) : 2 * (4 * k * k + 10 * k + 5) + 2 = (2 * k + 2) + (2 * k + 2) * (2 * (2 * k + 1) + 1 + 1 + 1) := by lib_nat
theorem idx_c (k : Nat) : 4 * k * k + 10 * k + 5 + 1 = (k + 1) * (2 * (2 * k + 1) + 1 + 1 + 1) + (k + 1) := by lib_nat
theorem idx_e (k : Nat) : 4 * k * k + 10 * k + 5 + 1 = 2 * (2 * k * k + 5 * k + 3) := by lib_nat

theorem lt_p (k : Nat) : 2 * k + 2 < 2 * (2 * k + 1) + 1 + 1 + 1 := Nat.le.intro (k := 2 * k + 2) (by lib_nat)
theorem lt_p' (k : Nat) : k + 1 < 2 * (2 * k + 1) + 1 + 1 + 1 := Nat.le.intro (k := 3 * k + 3) (by lib_nat)

variable (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1)
  (n : Zp (2 * (2 * k + 1) + 1 + 1))
  (hn : Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) n (2 * k + 1 + 1) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one)

/-- **S₂ ≡ −C(2k + 2, k + 1)² in 𝔽_{p²}.** -/
theorem cast_S2 :
    castZ (Fq2Inst.ffq (2 * k + 1) hpr n hn).K
      (sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (2 * k + 1) hpr n hn) (FinSign.f (Fq2Inst.ffq (2 * k + 1) hpr n hn) x)) (Fq2Inst.ffq (2 * k + 1) hpr n hn).els)
      = (Fq2Inst.ffq (2 * k + 1) hpr n hn).K.neg
          (nsm (Fq2Inst.ffq (2 * k + 1) hpr n hn).K (C (2 * k + 2) (k + 1) * C (2 * k + 2) (k + 1)) (Fq2Inst.ffq (2 * k + 1) hpr n hn).K.one) := by
  have hk : (Fq2Inst.ffq (2 * k + 1) hpr n hn).h = 2 * (4 * k * k + 10 * k + 5) + 2 := hF k
  rw [FinCast.cast_sum_ff, hk]
  refine (FinHasse.fin_hasse (Fq2Inst.ffq (2 * k + 1) hpr n hn) (4 * k * k + 10 * k + 5) hk).trans ?_
  rw [idx_e k, negone_even, idx_a k, ← idx_e k, idx_c k]
  rw [Lucas.lucas (Fq2Inst.ffq (2 * k + 1) hpr n hn).K (2 * (2 * k + 1) + 1) hpr
    (QuadFrob.char_quad (2 * (2 * k + 1) + 1) n) (2 * k + 2) (k + 1) (lt_p k) (lt_p' k)]

/-- the same in 𝔽_p (first coordinate). -/
theorem cast_S2_p :
    castZ (ring (2 * (2 * k + 1) + 1 + 1))
      (sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (2 * k + 1) hpr n hn) (FinSign.f (Fq2Inst.ffq (2 * k + 1) hpr n hn) x)) (Fq2Inst.ffq (2 * k + 1) hpr n hn).els)
      = (ring (2 * (2 * k + 1) + 1 + 1)).neg (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1) * C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one) := by
  have h := congrArg Prod.fst (cast_S2 k hpr n hn)
  rw [show castZ (Fq2Inst.ffq (2 * k + 1) hpr n hn).K = castZ (Quad.quad (ring (2 * (2 * k + 1) + 1 + 1)) n) from rfl,
    FinCast.castZ_quad] at h
  refine h.trans ?_
  show (ring (2 * (2 * k + 1) + 1 + 1)).neg (nsm (Quad.quad (ring (2 * (2 * k + 1) + 1 + 1)) n) _ ((ring (2 * (2 * k + 1) + 1 + 1)).one, (ring (2 * (2 * k + 1) + 1 + 1)).zero)).1 = _
  rw [QuadFrob.nsm_quad]

theorem cast_S1 (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)))
      = (ring (2 * (2 * k + 1) + 1 + 1)).neg (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1))) := by
  rw [IntCast.castZ_sum]
  rw [sumK_ext (ring (2 * (2 * k + 1) + 1 + 1)) _ _ (fun x => GaussCong.cast_chi k hpr (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x))]
  exact HasseCM.hasse_cm k hpr

/-- **At a split prime p = 4k + 5: S₂ ≡ −S₁² (mod p).** -/
theorem split_hasse :
    castZ (ring (2 * (2 * k + 1) + 1 + 1))
      (sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (2 * k + 1) hpr n hn) (FinSign.f (Fq2Inst.ffq (2 * k + 1) hpr n hn) x)) (Fq2Inst.ffq (2 * k + 1) hpr n hn).els)
      = (ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul
          (castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))))
          (castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))))) := by
  rw [cast_S2_p, cast_S1 k hpr]
  have e1 : nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1) * C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one
      = (ring (2 * (2 * k + 1) + 1 + 1)).mul (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one) (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one) := by
    rw [nsm_mul_nat]; exact nsm_eq_mul _ _ _
  have e2 : nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1))
      = (ring (2 * (2 * k + 1) + 1 + 1)).mul (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1)) := nsm_eq_mul _ _ _
  have hs : (ring (2 * (2 * k + 1) + 1 + 1)).mul (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1)) = (ring (2 * (2 * k + 1) + 1 + 1)).one := by
    rw [← Frobenius.pw_mul, show (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = (ring (2 * (2 * k + 1) + 1 + 1)).one by lib_ring, TwoPower.pwone]
  rw [e1, e2]
  generalize Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1) = P at hs
  generalize nsm (ring (2 * (2 * k + 1) + 1 + 1)) (C (2 * k + 2) (k + 1)) (ring (2 * (2 * k + 1) + 1 + 1)).one = N
  rw [show (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul N P)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul N P)) = (ring (2 * (2 * k + 1) + 1 + 1)).mul ((ring (2 * (2 * k + 1) + 1 + 1)).mul N N) ((ring (2 * (2 * k + 1) + 1 + 1)).mul P P) by lib_ring, hs]
  lib_ring

end SplitHasse

#print axioms SplitHasse.negone_even
#print axioms SplitHasse.hF
#print axioms SplitHasse.idx_a
#print axioms SplitHasse.idx_c
#print axioms SplitHasse.idx_e
#print axioms SplitHasse.lt_p
#print axioms SplitHasse.lt_p'
#print axioms SplitHasse.cast_S2
#print axioms SplitHasse.cast_S2_p
#print axioms SplitHasse.cast_S1
#print axioms SplitHasse.split_hasse
