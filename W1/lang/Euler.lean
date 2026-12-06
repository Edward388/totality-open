/-
  lang/Euler — T43, cycle 17 (GL1 over ℚ, quadratic characters): Euler's criterion, the easy half.

  p = 2m + 3 odd prime, ℤ/p (lang/ZMod), x^(p−1) = 1 for x ≠ 0.
    sq_one          y² = 1 ⇒ y = 1 ∨ y = −1   (no zero divisors)
    euler_pm        x ≠ 0 ⇒ x^((p−1)/2) = 1 ∨ x^((p−1)/2) = −1
    euler_square    x = y², y ≠ 0 ⇒ x^((p−1)/2) = 1
    legendre_mul    (xy)^((p−1)/2) = x^((p−1)/2) y^((p−1)/2)
  So χ(x) = x^((p−1)/2) is a ±1-valued character of (ℤ/p)^×, trivial on squares — the Hecke character of
  the quadratic field ℚ(√(±p)) read on ℤ/p.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ZMod
import W1.lang.TwoPower

namespace Euler

open FTAChain ZMod TwoPower

variable {R : Type} (K : DetChain.CRing R)

theorem sq_one (hK : DetChain.NoZD K) (y : R) (h : K.mul y y = K.one) : y = K.one ∨ y = K.neg K.one := by
  -- (y − 1)(y + 1) = y² − 1 = 0
  have e : K.mul (K.add y (K.neg K.one)) (K.add y K.one) = K.zero := by
    rw [K.distrib, DetChain.right_distrib, DetChain.right_distrib, h, K.mul_comm y K.one, K.one_mul,
      DetChain.neg_mul_left, DetChain.neg_mul_left, K.one_mul, K.one_mul]
    rw [K.add_assoc, ← K.add_assoc (K.neg y) y (K.neg K.one), DetChain.add_neg' K y, K.zero_add, K.add_neg]
  cases hK _ _ e with
  | inl h1 =>
    left
    have := congrArg (fun z => K.add z K.one) h1
    have h' : K.add (K.add y (K.neg K.one)) K.one = K.add K.zero K.one := this
    rw [K.add_assoc, DetChain.add_neg' K K.one, DetChain.add_zero', K.zero_add] at h'
    exact h'
  | inr h2 =>
    right
    exact DetChain.neg_unique K _ _ h2

variable (m : Nat)

/-- **Euler, ±1.** `p = 2m + 3`; `x^(m+1)` squares to `x^(p−1) = 1`. -/
theorem euler_pm (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ZMod.ring (2 * m + 1 + 1)).zero) :
    Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) x (m + 1) = (ZMod.ring (2 * m + 1 + 1)).one ∨
    Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) x (m + 1) = (ZMod.ring (2 * m + 1 + 1)).neg (ZMod.ring (2 * m + 1 + 1)).one := by
  apply sq_one (ZMod.ring (2 * m + 1 + 1)) (nozd (2 * m + 1) hpr)
  have hu := unit_pow (2 * m + 1) hpr x hx
  rw [← LinkIntegralZN.pw_add (ZMod.ring (2 * m + 1 + 1)) x (m + 1) (m + 1)]
  have e : m + 1 + (m + 1) = 2 * m + 1 + 1 := by
    have h2 : 2 * m = m + m := by rw [nmul_comm 2 m]; show m * 1 + m = m + m; rw [nmul_one]
    rw [h2, ← Nat.add_assoc (m + 1) m 1, Nat.add_right_comm m 1 m]
  rw [e]
  exact hu

/-- **Squares are quadratic residues.** -/
theorem euler_square (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (y : Zp (2 * m + 1 + 1)) (hy : y ≠ (ZMod.ring (2 * m + 1 + 1)).zero) :
    Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) ((ZMod.ring (2 * m + 1 + 1)).mul y y) (m + 1) = (ZMod.ring (2 * m + 1 + 1)).one := by
  rw [Frobenius.pw_mul, ← LinkIntegralZN.pw_add (ZMod.ring (2 * m + 1 + 1)) y (m + 1) (m + 1)]
  have e : m + 1 + (m + 1) = 2 * m + 1 + 1 := by
    have h2 : 2 * m = m + m := by rw [nmul_comm 2 m]; show m * 1 + m = m + m; rw [nmul_one]
    rw [h2, ← Nat.add_assoc (m + 1) m 1, Nat.add_right_comm m 1 m]
  rw [e]
  exact unit_pow (2 * m + 1) hpr y hy

/-- **The Legendre symbol is multiplicative.** -/
theorem legendre_mul (x y : Zp (2 * m + 1 + 1)) :
    Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) ((ZMod.ring (2 * m + 1 + 1)).mul x y) (m + 1)
      = (ZMod.ring (2 * m + 1 + 1)).mul (Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) x (m + 1))
          (Frobenius.pw (ZMod.ring (2 * m + 1 + 1)) y (m + 1)) :=
  Frobenius.pw_mul _ x y (m + 1)

end Euler

#print axioms Euler.sq_one
#print axioms Euler.euler_pm
#print axioms Euler.euler_square
#print axioms Euler.legendre_mul
