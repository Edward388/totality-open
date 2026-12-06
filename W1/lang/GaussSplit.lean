/-
  lang/GaussSplit — T43, cycle 23 (GL1 for ℚ(i)): the splitting law of ℤ[i].

  For every odd prime p, −1 is a square in ℤ/p exactly when p ≡ 1 (mod 4):
    two_ne_zero          1 + 1 ≠ 0 in ℤ/p (p odd)
    one_ne_negone        1 ≠ −1 in ℤ/p
    split_one_mod_four   p = 4k + 5  ⇒  ∃ y, y² = −1          (Euler's criterion, EulerHard.euler_hard)
    inert_three_mod_four p = 4k + 3  ⇒  ∀ y, y² ≠ −1          (y^(p−1) = (y²)^(2k+1) = −1 ≠ 1, ZMod.unit_pow)
  So the Artin symbol of p in ℚ(i)/ℚ (split ⇔ x² + 1 has a root mod p) is the Dirichlet character χ₋₄(p) of
  conductor 4: GL1 reciprocity for ℚ(i), the Hecke-character input of the CM form of y² = x³ − x (lang/CMInert).
  The case p = 4k + 1 is written p = 4k + 5 together with p = 5 at k = 0.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.EulerHard
import W1.lang.TwoPower

namespace GaussSplit

open FTAChain ZMod

/-- `1 + 1 ≠ 0` in ℤ/(j + 2), j ≥ 1. -/
theorem two_ne_zero (j : Nat) :
    (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero := fun h => by
  have hv := congrArg Subtype.val h
  have h2 : ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one (ring (j + 1 + 1)).one).val = 2 := by
    show md (j + 1 + 1) (md (j + 1 + 1) 1 + md (j + 1 + 1) 1) = 2
    rw [md_small _ 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))]
    exact md_small _ 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
  rw [h2] at hv
  exact Nat.noConfusion hv

theorem one_ne_negone (j : Nat) : (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one := fun h => by
  apply two_ne_zero j
  have := congrArg (fun z => (ring (j + 1 + 1)).add z (ring (j + 1 + 1)).one) h
  exact this.trans (DetChain.add_neg' (ring (j + 1 + 1)) _)

/-- **Split primes**: p = 4k + 5 ⇒ −1 is a square mod p. -/
theorem split_one_mod_four (k : Nat)
    (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    ∃ y : Zp (2 * (2 * k + 1) + 1 + 1),
      (ring (2 * (2 * k + 1) + 1 + 1)).mul y y = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one := by
  apply EulerHard.euler_hard (2 * k + 1) hpr
  show Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) _ (2 * (k + 1)) = _
  rw [← TwoPower.pwpow]
  have e2 : Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) 2
      = (ring (2 * (2 * k + 1) + 1 + 1)).one := by
    show (ring _).mul ((ring _).mul (ring _).one _) _ = _
    rw [(ring _).one_mul]
    exact TwoPower.negone_sq' (2 * (2 * k + 1) + 1)
  rw [e2, TwoPower.pwone]

/-- **Inert primes**: p = 4k + 3 ⇒ −1 is not a square mod p. -/
theorem inert_three_mod_four (k : Nat)
    (hpr : ∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1)
    (y : Zp (2 * (2 * k) + 1 + 1)) :
    (ring (2 * (2 * k) + 1 + 1)).mul y y ≠ (ring (2 * (2 * k) + 1 + 1)).neg (ring (2 * (2 * k) + 1 + 1)).one := fun h => by
  have hy : y ≠ (ring (2 * (2 * k) + 1 + 1)).zero := fun e => by
    rw [e, DetChain.mul_zero] at h
    have := congrArg (fun z => (ring (2 * (2 * k) + 1 + 1)).add z (ring (2 * (2 * k) + 1 + 1)).one) h
    have h1 : (ring (2 * (2 * k) + 1 + 1)).one = (ring (2 * (2 * k) + 1 + 1)).zero :=
      ((ring _).zero_add _).symm.trans (this.trans (DetChain.add_neg' (ring _) _))
    exact one_ne_negone (2 * (2 * k)) (h1.trans h)
  have hu := unit_pow (2 * (2 * k) + 1) hpr y hy
  have e : Frobenius.pw (ring (2 * (2 * k) + 1 + 1)) y (2 * (2 * k) + 1 + 1)
      = Frobenius.pw (ring (2 * (2 * k) + 1 + 1)) (Frobenius.pw (ring (2 * (2 * k) + 1 + 1)) y 2) (2 * k + 1) :=
    (TwoPower.pwpow _ y 2 (2 * k + 1)).symm
  have e2 : Frobenius.pw (ring (2 * (2 * k) + 1 + 1)) y 2 = (ring (2 * (2 * k) + 1 + 1)).mul y y := by
    show (ring _).mul ((ring _).mul (ring _).one y) y = _
    rw [(ring _).one_mul]
  rw [e, e2, h, TwoPower.negone_odd' (2 * (2 * k) + 1) k] at hu
  exact one_ne_negone (2 * (2 * k)) hu.symm

end GaussSplit

#print axioms GaussSplit.two_ne_zero
#print axioms GaussSplit.one_ne_negone
#print axioms GaussSplit.split_one_mod_four
#print axioms GaussSplit.inert_three_mod_four
