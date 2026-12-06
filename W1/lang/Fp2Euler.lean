/-
  lang/Fp2Euler — T43, cycle 69: Euler's criterion in 𝔽_{p²} through the norm.

  p = J + 2 = 2m + 1 with −1 a non-residue, F2 = 𝔽_p[i], N(a + bi) = a² + b², h₂ = (p + 1) m = (p² − 1)/2.
    pw_p1         x^(p+1) = (N x, 0)                       (Frobenius = conjugation, QuadFrob.frob_conj)
    pw_h2         x^h₂ = (N(x)^m, 0)
    euler_pm2     x ≠ 0 ⇒ x^h₂ = ±1
    euler_sq2     y ≠ 0 ⇒ (y²)^h₂ = 1
  So the quadratic character of 𝔽_{p²} is χ_p ∘ N — the restriction of the GL1 data of 𝔽_{p²} to 𝔽_p through the norm.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Fp2
import W1.lang.Euler

namespace Fp2Euler

open FTAChain ZMod Quad QuadFrob Fp2

variable (J m : Nat)

theorem neg_embed (a : Zp (J + 1)) : (F2 J).neg (a, (ring (J + 1)).zero) = ((ring (J + 1)).neg a, (ring (J + 1)).zero) := by
  apply Prod.ext
  · rfl
  · show (ring (J + 1)).neg (ring (J + 1)).zero = (ring (J + 1)).zero
    exact (DetChain.neg_unique (ring (J + 1)) _ _ ((ring (J + 1)).zero_add (ring (J + 1)).zero)).symm

theorem pw_p1 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1)
    (hn : Frobenius.pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) :
    Frobenius.pw (F2 J) x (J + 1 + 1 + 1) = (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x, (ring (J + 1)).zero) := by
  show (F2 J).mul (Frobenius.pw (F2 J) x (J + 1 + 1)) x = _
  rw [show Frobenius.pw (F2 J) x (J + 1 + 1) = Frobenius.pw (quad (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one)) (x.1, x.2) (J + 1 + 1) from rfl,
    frob_conj J ((ring (J + 1)).neg (ring (J + 1)).one) hpr m hJ hn x.1 x.2, (F2 J).mul_comm]
  exact mul_self_norm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x

theorem pw_h2 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1)
    (hn : Frobenius.pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) :
    Frobenius.pw (F2 J) x ((J + 1 + 1 + 1) * m) = (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x) m, (ring (J + 1)).zero) := by
  rw [← TwoPower.pwpow, pw_p1 J m hpr hJ hn]
  exact pw_embed J ((ring (J + 1)).neg (ring (J + 1)).one) _ m

theorem euler_pm2 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) (hx : x ≠ (F2 J).zero) :
    Frobenius.pw (F2 J) x ((J + 1 + 1 + 1) * m) = (F2 J).one ∨
      Frobenius.pw (F2 J) x ((J + 1 + 1 + 1) * m) = (F2 J).neg (F2 J).one := by
  have hJ' : J + 1 = 2 * m := Nat.succ.inj (hJ.trans rfl)
  have hN := norm_ne_zero J ((ring (J + 1)).neg (ring (J + 1)).one) hpr m hJ' h1 hn x.1 x.2 hx
  have hsq : (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x) m) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) x) m) = (ring (J + 1)).one := by
    rw [← HasseCM.pw_add', show m + m = J + 1 by rw [hJ']; lib_nat]
    exact unit_pow J hpr _ hN
  rw [pw_h2 J m hpr hJ hn]
  cases Euler.sq_one (ring (J + 1)) (nozd J hpr) _ hsq with
  | inl h => left; rw [h]; rfl
  | inr h => right; rw [h]; show ((ring (J + 1)).neg (ring (J + 1)).one, (ring (J + 1)).zero) = (F2 J).neg ((ring (J + 1)).one, (ring (J + 1)).zero); rw [neg_embed]

theorem euler_sq2 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) m = (ring (J + 1)).neg (ring (J + 1)).one) (y : Zp (J + 1) × Zp (J + 1)) (hy : y ≠ (F2 J).zero) :
    Frobenius.pw (F2 J) ((F2 J).mul y y) ((J + 1 + 1 + 1) * m) = (F2 J).one := by
  rw [Frobenius.pw_mul]
  cases euler_pm2 J m hpr hJ h1 hn y hy with
  | inl h => rw [h, (F2 J).one_mul]
  | inr h => rw [h, DetChain.neg_mul_left, (F2 J).one_mul, DetChain.neg_neg']

end Fp2Euler

#print axioms Fp2Euler.neg_embed
#print axioms Fp2Euler.pw_p1
#print axioms Fp2Euler.pw_h2
#print axioms Fp2Euler.euler_pm2
#print axioms Fp2Euler.euler_sq2
