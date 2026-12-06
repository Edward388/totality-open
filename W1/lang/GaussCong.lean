/-
  lang/GaussCong — T43, cycle 48: Gauss's congruence (1825). For p = 4k + 5 = u² + v² (u, v from CMModular):
      C(2k + 2, k + 1) ≡ ±2u  (mod p).

  The integer a_p-sum S = Σ_x χ(x³ − x) = ±2u (CMModular.cm_trace) is reduced mod p (IntCast): castZ(χ(z)) = z^((p−1)/2)
  (Euler), so castZ(S) = Σ_x (x³ − x)^((p−1)/2) = −(−1)^(k+1) C(2k + 2, k + 1) (HasseCM.hasse_cm). Hence
    cast_chi        castZ(χ(z)) = z^((p−1)/2)
    negone_pow      (−1)^n = ±1
    gauss_cong      mk C(2k+2, k+1) = mk (2u) or = −mk (2u), with u² + v² = p
  The Hasse invariant (a_p mod p) and the Hecke-character trace (a_p in ℤ) agree: the two halves of the CM
  correspondence for y² = x³ − x meet in Gauss's binomial congruence.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.CMModular
import W1.lang.IntCast
import W1.lang.HasseCM

namespace GaussCong

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum JacobMoment LibRing

variable (k : Nat)

theorem cast_chi (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) (z : Zp (2 * (2 * k + 1) + 1 + 1)) :
    castZ (ring (2 * (2 * k + 1) + 1 + 1)) (chi (2 * k + 1) z) = Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) z ((2 * k + 1) + 1) := by
  by_cases hz : z = (ring (2 * (2 * k + 1) + 1 + 1)).zero
  · rw [hz, chi_zero]
    exact (HasseCM.pw_zero_succ (ring (2 * (2 * k + 1) + 1 + 1)) (2 * k + 1)).symm
  · cases Euler.euler_pm (2 * k + 1) hpr z hz with
    | inl h =>
      rw [chi_one_of (2 * k + 1) z hz h, h]
      show (ring (2 * (2 * k + 1) + 1 + 1)).add (ring (2 * (2 * k + 1) + 1 + 1)).one (ring (2 * (2 * k + 1) + 1 + 1)).zero = (ring (2 * (2 * k + 1) + 1 + 1)).one
      exact DetChain.add_zero' (ring (2 * (2 * k + 1) + 1 + 1)) _
    | inr h =>
      have h' : Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) z ((2 * k + 1) + 1) ≠ (ring (2 * (2 * k + 1) + 1 + 1)).one := fun e => ne_pm (2 * k + 1) (h.symm.trans e)
      rw [chi_neg_of (2 * k + 1) z hz h', h]
      show (ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).add (ring (2 * (2 * k + 1) + 1 + 1)).one (ring (2 * (2 * k + 1) + 1 + 1)).zero) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one
      rw [DetChain.add_zero']

theorem negone_pow : ∀ n, Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) n = (ring (2 * (2 * k + 1) + 1 + 1)).one ∨
    Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) n = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one
  | 0 => Or.inl rfl
  | n + 1 => by
    cases negone_pow n with
    | inl h =>
      right
      show (ring (2 * (2 * k + 1) + 1 + 1)).mul (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) n) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one
      rw [h, (ring (2 * (2 * k + 1) + 1 + 1)).one_mul]
    | inr h =>
      left
      show (ring (2 * (2 * k + 1) + 1 + 1)).mul (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) n) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) = (ring (2 * (2 * k + 1) + 1 + 1)).one
      rw [h]; exact TwoPower.negone_sq' _

theorem nsm_mk (n : Nat) : Frobenius.nsm (ring (2 * (2 * k + 1) + 1 + 1)) n (ring (2 * (2 * k + 1) + 1 + 1)).one = mk _ n :=
  Subtype.ext (nsm_one_val _ n)

/-- **Gauss's congruence.** -/
theorem gauss_cong (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    ∃ u v : Nat, u * u + v * v = 2 * (2 * k + 1) + 1 + 1 + 1 ∧
      (mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1)) = mk (2 * (2 * k + 1) + 1 + 1) (2 * u) ∨
       mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1)) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (mk (2 * (2 * k + 1) + 1 + 1) (2 * u))) := by
  match CMModular.cm_trace k hpr with
  | ⟨u, v, huv, hS⟩ =>
    refine ⟨u, v, huv, ?_⟩
    have hc : castZ (ring (2 * (2 * k + 1) + 1 + 1)) (sumK LibInt.intR (fun x => chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (L (2 * k + 1)))
        = (ring (2 * (2 * k + 1) + 1 + 1)).neg (Frobenius.nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1))) := by
      rw [IntCast.castZ_sum]
      rw [sumK_ext (ring (2 * (2 * k + 1) + 1 + 1)) _ _ (fun x => cast_chi k hpr (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x))]
      exact HasseCM.hasse_cm k hpr
    rw [Frobenius.nsm_eq_mul, nsm_mk] at hc
    have key : ∀ X s : Zp (2 * (2 * k + 1) + 1 + 1), (s = (ring (2 * (2 * k + 1) + 1 + 1)).one ∨ s = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) →
        (X = mk (2 * (2 * k + 1) + 1 + 1) (2 * u) ∨ X = (ring (2 * (2 * k + 1) + 1 + 1)).neg (mk (2 * (2 * k + 1) + 1 + 1) (2 * u))) →
        X = (ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).mul (mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1))) s) →
        (mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1)) = mk (2 * (2 * k + 1) + 1 + 1) (2 * u) ∨
         mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1)) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (mk (2 * (2 * k + 1) + 1 + 1) (2 * u))) := by
      intro X s hs hX e
      have nn : ∀ y : Zp (2 * (2 * k + 1) + 1 + 1), (ring (2 * (2 * k + 1) + 1 + 1)).neg ((ring (2 * (2 * k + 1) + 1 + 1)).neg y) = y := DetChain.neg_neg' (ring (2 * (2 * k + 1) + 1 + 1))
      cases hs with
      | inl hs1 =>
        rw [hs1, (ring (2 * (2 * k + 1) + 1 + 1)).mul_comm, (ring (2 * (2 * k + 1) + 1 + 1)).one_mul] at e
        cases hX with
        | inl h => right; rw [← nn (mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1))), ← e, h]
        | inr h => left; rw [← nn (mk (2 * (2 * k + 1) + 1 + 1) (Frobenius.C (2 * k + 2) (k + 1))), ← e, h, nn]
      | inr hs1 =>
        rw [hs1, mul_neg_r (ring (2 * (2 * k + 1) + 1 + 1)), (ring (2 * (2 * k + 1) + 1 + 1)).mul_comm, (ring (2 * (2 * k + 1) + 1 + 1)).one_mul, nn] at e
        cases hX with
        | inl h => left; rw [← e, h]
        | inr h => right; rw [← e, h]
    apply key _ _ (negone_pow k (k + 1)) _ hc
    cases hS with
    | inl h => left; rw [h]; exact IntCast.castN_mk _ _
    | inr h => right; rw [h, IntCast.castZ_neg_nat, IntCast.castN_mk]

end GaussCong

#print axioms GaussCong.cast_chi
#print axioms GaussCong.negone_pow
#print axioms GaussCong.nsm_mk
#print axioms GaussCong.gauss_cong
