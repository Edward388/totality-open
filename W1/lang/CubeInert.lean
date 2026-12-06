/-
  lang/CubeInert — T43, cycle 164: a(𝔽_{p³}) = 0 = a_p³ − 3p a_p for y² = x³ − x at inert p ≡ 7 (mod 12).

    odd_vanish     over any finite field with χ(−1) = −1:  Σ_x χ(x³ − x) = 0          (x ↦ −x)
    negone_odd     (−1)^(2s+1) = −1
    chi_m1_cube    χ(−1) = −1 over 𝔽_{p³}, p = 4j + 3 ((p³ − 1)/2 odd)
    cube_inert     a(𝔽_{p³}) = a_p³ − 3p a_p (both sides 0)
  With CubeAp (p ≡ 1 mod 12) the identity holds at every p ≡ 1 (mod 3) where 𝔽_{p³} = 𝔽_p[∛c].

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.CubeAp
import W1.lang.InertFq

namespace CubeInert

open FTAChain ZMod YMChain FiniteRecChain LibInt

variable {R : Type} [DecidableEq R]

theorem odd_vanish (F : FinField.FF R) (hm1 : FinField.chi F (F.K.neg F.K.one) = -1) :
    sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els = 0 := by
  have hre := reindex LibInt.intR F.els F.comp F.K.neg F.K.neg (fun x => DetChain.neg_neg' F.K x) (fun x => DetChain.neg_neg' F.K x)
    (fun x => FinField.chi F (FinSign.f F x))
  have hodd : ∀ x, FinField.chi F (FinSign.f F (F.K.neg x)) = LibInt.intR.mul (-1) (FinField.chi F (FinSign.f F x)) := fun x => by
    rw [FinSign.f_neg, show F.K.neg (FinSign.f F x) = F.K.mul (F.K.neg F.K.one) (FinSign.f F x) by
      rw [DetChain.neg_mul_left, F.K.one_mul], FinField.chi_mul, hm1]
    rfl
  rw [sumK_ext LibInt.intR _ _ hodd, ← mul_sumK] at hre
  generalize sumK LibInt.intR (fun x => FinField.chi F (FinSign.f F x)) F.els = S at hre ⊢
  have hre' : -1 * S = S := hre
  have h2 : (2 : Int) * S = 2 * 0 := by
    rw [show (2 : Int) * S = S + -(-1 * S) by lib_int, hre']; lib_int
  exact CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) S 0 h2

theorem chi_m1_odd (F : FinField.FF R) (s : Nat) (hh : F.h = 2 * s + 1) : FinField.chi F (F.K.neg F.K.one) = -1 := by
  apply FinField.chi_neg_of
  · intro e
    apply F.ne_pm
    rw [e, ← DetChain.neg_neg' F.K F.K.one, e]
    exact DetChain.neg_unique F.K _ _ (F.K.zero_add _)
  · rw [hh, HasseCM.pw_add', SplitHasse.negone_even, F.K.one_mul]
    show F.K.mul F.K.one (F.K.neg F.K.one) ≠ F.K.one
    rw [F.K.one_mul]; exact F.ne_pm

theorem hF7 (j : Nat) : 4 * (2 * j) * (2 * j) * (2 * j) + 18 * (2 * j) * (2 * j) + 27 * (2 * j) + 12 + 1 = 2 * (16 * j * j * j + 36 * j * j + 27 * j + 6) + 1 := by lib_nat

/-- **a(𝔽_{p³}) = a_p³ − 3p a_p at p = 4j + 3 ≡ 7 (mod 12)** (both sides vanish). -/
theorem cube_inert (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (c : Zp (2 * (2 * j) + 1 + 1)) (m : Nat)
    (hJ : 2 * (2 * j) + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * (2 * j) + 1 + 1)).zero) (hω : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) c m ≠ (ring (2 * (2 * j) + 1 + 1)).one) :
    -(sumK LibInt.intR (fun x => FinField.chi (CubicInst.ffc (2 * j) c m hpr hJ hc0 hω) (FinSign.f (CubicInst.ffc (2 * j) c m hpr hJ hc0 hω) x)) (CubicInst.ffc (2 * j) c m hpr hJ hc0 hω).els) = (-(sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j)))) * (-(sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j)))) * (-(sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j)))) - 3 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) * (-(sumK LibInt.intR (fun x => QChar.chi (2 * j) (CMInert.cub (ring (2 * (2 * j) + 1 + 1)) x)) (ConicSum.L (2 * j)))) := by
  rw [odd_vanish (CubicInst.ffc (2 * j) c m hpr hJ hc0 hω) (chi_m1_odd (CubicInst.ffc (2 * j) c m hpr hJ hc0 hω) (16 * j * j * j + 36 * j * j + 27 * j + 6) (hF7 j)), InertFq.s1_inert j hpr]
  rfl

end CubeInert
#print axioms CubeInert.odd_vanish
#print axioms CubeInert.chi_m1_odd
#print axioms CubeInert.hF7
#print axioms CubeInert.cube_inert
