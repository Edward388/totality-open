/-
  lang/BaseChange — T43, cycle 87: base change of GL2 at an inert prime, a_{(p)} = a_p² − 2p, for both CM curves.

  Over ℚ the Frobenius at p has eigenvalues α, β with α + β = a_p, αβ = p; over the quadratic field where p is inert the
  Frobenius at (p) is Frob_p², with trace α² + β² = a_p² − 2p. Proved as integer identities between the point counts over
  𝔽_p and over 𝔽_{p²}:
    chi_negone            χ(−1) = −1 in 𝔽_p for p = 4j + 3
    base_change_i         y² = x³ − x, p = 4j + 3:   −Σ_{𝔽_{p²}} χ(z³ − z) = (−Σ_{𝔽_p} χ(x³ − x))² − 2p
    base_change_omega     y² = x³ + 1, p = 12i + 11: −Σ_{𝔽_{p²}} χ(z³ + 1) = (−Σ_{𝔽_p} χ(x³ + 1))² − 2p
  (QuarticFamily.phi_inert, SexticFamily.psi_inert give a_p = 0; SuperSing, CubicSuper give a_{(p)} = −2p.)

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.SuperSing
import W1.lang.CubicSuper
import W1.lang.QuarticFamily
import W1.lang.SexticFamily

namespace BaseChange

open FTAChain ZMod YMChain FiniteRecChain FinConic

theorem chi_negone (j : Nat)
    (hn : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) (2 * j + 1) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) :
    QChar.chi (2 * j) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) = -1 := by
  have h0 : (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one ≠ (ring (2 * (2 * j) + 1 + 1)).zero := fun e => by
    apply PowerSum.one_ne_zero' (2 * (2 * j) + 1)
    have := congrArg (fun z => (ring (2 * (2 * j) + 1 + 1)).add (ring (2 * (2 * j) + 1 + 1)).one z) e
    rw [(ring (2 * (2 * j) + 1 + 1)).add_neg, DetChain.add_zero'] at this
    exact this.symm
  unfold QChar.chi
  rw [ite_neg' _ _ h0, ite_neg' _ _ (by rw [hn]; exact fun e => GaussSplit.one_ne_negone _ e.symm)]

/-- **Base change at an inert prime of ℚ(i).** -/
theorem base_change_i (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) (2 * j + 1) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) :
    -sumK Z (fun x => FinField.chi (Fp2Inst.ff2 (2 * j) hpr hn) (FinSign.f (Fp2Inst.ff2 (2 * j) hpr hn) x)) (Fp2Inst.ff2 (2 * j) hpr hn).els
      = (-Jacobsthal.phi (2 * j) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one)) * (-Jacobsthal.phi (2 * j) ((ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one)) + -2 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1) := by
  rw [SuperSing.supersingular j hpr hn, QuarticFamily.phi_inert (2 * j) hpr (chi_negone j hn)]
  show -(2 * Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) = _
  lib_int

/-- **Base change at an inert prime of ℚ(√−3)** (p ≡ 11 mod 12). -/
theorem base_change_omega (i : Nat) (hpr : ∀ d, Dv d (2 * (2 * (3 * i + 2)) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * (3 * i + 2)) + 1 + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * (3 * i + 2)) + 1 + 1)) ((ring (2 * (2 * (3 * i + 2)) + 1 + 1)).neg (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).one) (2 * (3 * i + 2) + 1) = (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).neg (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).one) :
    -FinCubic.psi (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn) (Fp2Inst.ff2 (2 * (3 * i + 2)) hpr hn).K.one
      = (-CubicJacob.psi (2 * (3 * i + 2)) (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).one) * (-CubicJacob.psi (2 * (3 * i + 2)) (ring (2 * (2 * (3 * i + 2)) + 1 + 1)).one) + -2 * Int.ofNat (2 * (2 * (3 * i + 2)) + 1 + 1 + 1) := by
  rw [CubicSuper.cubic_super i hpr hn,
    SexticFamily.psi_inert (2 * (3 * i + 2)) hpr (8 * i + 7) (by lib_nat)]
  show -(2 * Int.ofNat (2 * (2 * (3 * i + 2)) + 1 + 1 + 1)) = _
  lib_int

end BaseChange

#print axioms BaseChange.chi_negone
#print axioms BaseChange.base_change_i
#print axioms BaseChange.base_change_omega
