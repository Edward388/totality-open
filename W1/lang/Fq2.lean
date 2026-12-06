/-
  lang/Fq2 — T43, cycle 88: 𝔽_{p²} = 𝔽_p[√n] for any non-residue n (generalising Fp2/Fp2Euler from n = −1).

  p = J + 2 = 2m + 1, n^m = −1, G2 = quad 𝔽_p n, N(a + b√n) = a² − n b², h₂ = (p + 1) m.
    iv, iv_zero, iv_mul, iv_hom, nozd     inverses x⁻¹ = x̄ · N(x)^(p−2), no zero divisors
    pw_p1, pw_h2                          x^(p+1) = N(x),  x^h₂ = N(x)^m
    euler_pm, euler_sq                    x^h₂ = ±1 (x ≠ 0),  (y²)^h₂ = 1
  The element list is Fp2.pairs (independent of n). This removes the restriction p ≡ 3 (mod 4): with n a non-residue
  (e.g. found by Euler's criterion) every 𝔽_{p²} is available, the input for point counts over 𝔽_{p²} at all p.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Fp2Euler

namespace Fq2

open FTAChain ZMod Quad QuadFrob Fp2

variable (J : Nat) (n : Zp (J + 1)) (m : Nat)

abbrev G2 : DetChain.CRing (Zp (J + 1) × Zp (J + 1)) := quad (ring (J + 1)) n

def iv (x : Zp (J + 1) × Zp (J + 1)) : Zp (J + 1) × Zp (J + 1) :=
  (G2 J n).mul (qconj (ring (J + 1)) x) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) J, (ring (J + 1)).zero)

theorem embed_mul (a b : Zp (J + 1)) : (G2 J n).mul (a, (ring (J + 1)).zero) (b, (ring (J + 1)).zero) = ((ring (J + 1)).mul a b, (ring (J + 1)).zero) := by
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul a b) ((ring (J + 1)).mul n ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero)) = (ring (J + 1)).mul a b
    lib_ring
  · show (ring (J + 1)).add ((ring (J + 1)).mul a (ring (J + 1)).zero) ((ring (J + 1)).mul (ring (J + 1)).zero b) = (ring (J + 1)).zero
    lib_ring

theorem iv_zero : iv J n (G2 J n).zero = (G2 J n).zero := by
  apply Prod.ext
  · show (ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n ((ring (J + 1)).zero, (ring (J + 1)).zero)) J))
      ((ring (J + 1)).mul n ((ring (J + 1)).mul ((ring (J + 1)).neg (ring (J + 1)).zero) (ring (J + 1)).zero)) = (ring (J + 1)).zero
    lib_ring
  · show (ring (J + 1)).add ((ring (J + 1)).mul (ring (J + 1)).zero (ring (J + 1)).zero) ((ring (J + 1)).mul ((ring (J + 1)).neg (ring (J + 1)).zero) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n ((ring (J + 1)).zero, (ring (J + 1)).zero)) J)) = (ring (J + 1)).zero
    lib_ring

theorem iv_mul (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 2 * m) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) (hx : x ≠ (G2 J n).zero) :
    (G2 J n).mul (iv J n x) x = (G2 J n).one := by
  rw [(G2 J n).mul_comm]
  exact quad_inv J n hpr m hJ h1 hn x hx

theorem iv_hom (x y : Zp (J + 1) × Zp (J + 1)) : iv J n ((G2 J n).mul x y) = (G2 J n).mul (iv J n x) (iv J n y) := by
  unfold iv
  rw [Quad.conj_mul, Quad.norm_mul, Frobenius.pw_mul, ← embed_mul]
  show qmul (ring (J + 1)) n (qmul (ring (J + 1)) n (qconj (ring (J + 1)) x) (qconj (ring (J + 1)) y))
      (qmul (ring (J + 1)) n (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) J, (ring (J + 1)).zero) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n y) J, (ring (J + 1)).zero))
    = qmul (ring (J + 1)) n (qmul (ring (J + 1)) n (qconj (ring (J + 1)) x) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) J, (ring (J + 1)).zero))
      (qmul (ring (J + 1)) n (qconj (ring (J + 1)) y) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n y) J, (ring (J + 1)).zero))
  rw [qmul_assoc, ← qmul_assoc (ring (J + 1)) n (qconj (ring (J + 1)) y), qmul_comm (ring (J + 1)) n (qconj (ring (J + 1)) y),
    qmul_assoc, ← qmul_assoc]

theorem nozd (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 = 2 * m) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) : DetChain.NoZD (G2 J n) := fun x y e => by
  by_cases hx : x = (G2 J n).zero
  · exact Or.inl hx
  · right
    have hi := iv_mul J n m hpr hJ h1 hn x hx
    calc y = (G2 J n).mul (G2 J n).one y := ((G2 J n).one_mul y).symm
      _ = (G2 J n).mul (G2 J n).one y := rfl
      _ = (G2 J n).mul ((G2 J n).mul (iv J n x) x) y := by rw [hi]
      _ = (G2 J n).mul (iv J n x) ((G2 J n).mul x y) := (G2 J n).mul_assoc _ _ _
      _ = (G2 J n).zero := by rw [e]; exact DetChain.mul_zero (G2 J n) _


theorem neg_embed (a : Zp (J + 1)) : (G2 J n).neg (a, (ring (J + 1)).zero) = ((ring (J + 1)).neg a, (ring (J + 1)).zero) := by
  apply Prod.ext
  · rfl
  · show (ring (J + 1)).neg (ring (J + 1)).zero = (ring (J + 1)).zero
    exact (DetChain.neg_unique (ring (J + 1)) _ _ ((ring (J + 1)).zero_add (ring (J + 1)).zero)).symm

theorem pw_p1 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) :
    Frobenius.pw (G2 J n) x (J + 1 + 1 + 1) = (qnorm (ring (J + 1)) n x, (ring (J + 1)).zero) := by
  show (G2 J n).mul (Frobenius.pw (G2 J n) x (J + 1 + 1)) x = _
  rw [show Frobenius.pw (G2 J n) x (J + 1 + 1) = Frobenius.pw (quad (ring (J + 1)) n) (x.1, x.2) (J + 1 + 1) from rfl,
    frob_conj J n hpr m hJ hn x.1 x.2, (G2 J n).mul_comm]
  exact mul_self_norm (ring (J + 1)) n x

theorem pw_h2 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) :
    Frobenius.pw (G2 J n) x ((J + 1 + 1 + 1) * m) = (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) m, (ring (J + 1)).zero) := by
  rw [← TwoPower.pwpow, pw_p1 J n m hpr hJ hn]
  exact pw_embed J n _ m

theorem euler_pm (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (x : Zp (J + 1) × Zp (J + 1)) (hx : x ≠ (G2 J n).zero) :
    Frobenius.pw (G2 J n) x ((J + 1 + 1 + 1) * m) = (G2 J n).one ∨
      Frobenius.pw (G2 J n) x ((J + 1 + 1 + 1) * m) = (G2 J n).neg (G2 J n).one := by
  have hJ' : J + 1 = 2 * m := Nat.succ.inj (hJ.trans rfl)
  have hN := norm_ne_zero J n hpr m hJ' h1 hn x.1 x.2 hx
  have hsq : (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) m) (Frobenius.pw (ring (J + 1)) (qnorm (ring (J + 1)) n x) m) = (ring (J + 1)).one := by
    rw [← HasseCM.pw_add', show m + m = J + 1 by rw [hJ']; lib_nat]
    exact unit_pow J hpr _ hN
  rw [pw_h2 J n m hpr hJ hn]
  cases Euler.sq_one (ring (J + 1)) (ZMod.nozd J hpr) _ hsq with
  | inl h => left; rw [h]; rfl
  | inr h => right; rw [h]; show ((ring (J + 1)).neg (ring (J + 1)).one, (ring (J + 1)).zero) = (G2 J n).neg ((ring (J + 1)).one, (ring (J + 1)).zero); rw [neg_embed]

theorem euler_sq (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hJ : J + 1 + 1 = 2 * m + 1) (h1 : 1 ≤ J)
    (hn : Frobenius.pw (ring (J + 1)) n m = (ring (J + 1)).neg (ring (J + 1)).one) (y : Zp (J + 1) × Zp (J + 1)) (hy : y ≠ (G2 J n).zero) :
    Frobenius.pw (G2 J n) ((G2 J n).mul y y) ((J + 1 + 1 + 1) * m) = (G2 J n).one := by
  rw [Frobenius.pw_mul]
  cases euler_pm J n m hpr hJ h1 hn y hy with
  | inl h => rw [h, (G2 J n).one_mul]
  | inr h => rw [h, DetChain.neg_mul_left, (G2 J n).one_mul, DetChain.neg_neg']

end Fq2

#print axioms Fq2.embed_mul
#print axioms Fq2.iv_zero
#print axioms Fq2.iv_mul
#print axioms Fq2.iv_hom
#print axioms Fq2.nozd
#print axioms Fq2.neg_embed
#print axioms Fq2.pw_p1
#print axioms Fq2.pw_h2
#print axioms Fq2.euler_pm
#print axioms Fq2.euler_sq
