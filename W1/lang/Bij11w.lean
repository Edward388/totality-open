/-
  lang/Bij11w — T51 (11a weight-one factor, the reindexing step; cf. lang/Bij27w): the exponent of the double pentagonal
  sum of η(2z)η(22z) (lang/Coef11w, 2G(j) = 3j² + j) is a norm from O = ℤ[ω], ω = (1 + √−11)/2, N(a + bω) = a² + ab + 3b²:
    rep11      1 + 3j² + j + 33k² + 11k = N(a + bω),  a = j + 5k + 1, b = k − j,  a + b = 6k + 1
    inv11      every (a, b) with a + b = 6k + 1 is hit: j = k − b
    sgn11      (−1)^(j+k) = (−1)^b  (j + k and k − j have the same parity)
  So [q^n] η(2z)η(22z) = Σ_(N(a+bω) = n, a + b ≡ 1 (mod 6)) (−1)^b (measured in data/t51/bij11b.py).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lib.IntRing

namespace Bij11w

/-- **the exponent as a norm from ℤ[(1 + √−11)/2].** -/
theorem rep11 (j k : Int) :
    1 + 3 * (j * j) + j + 33 * (k * k) + 11 * k =
      (j + 5 * k + 1) * (j + 5 * k + 1) + (j + 5 * k + 1) * (k - j) + 3 * ((k - j) * (k - j)) := by
  lib_int

/-- a + b = 6k + 1. -/
theorem sum11 (j k : Int) : (j + 5 * k + 1) + (k - j) = 6 * k + 1 := by lib_int

/-- **inverse**: (a, b) with a + b = 6k + 1 comes from j = k − b. -/
theorem inv11 (a b k : Int) (h : a + b = 6 * k + 1) : a = (k - b) + 5 * k + 1 ∧ b = k - (k - b) := by
  constructor
  · calc a = (a + b) - b := by lib_int
      _ = (6 * k + 1) - b := by rw [h]
      _ = (k - b) + 5 * k + 1 := by lib_int
  · lib_int

/-- **the sign**: j + k = (k − j) + 2j. -/
theorem sgn11 (j k : Int) : j + k = (k - j) + 2 * j := by lib_int

end Bij11w

#print axioms Bij11w.rep11
#print axioms Bij11w.sum11
#print axioms Bij11w.inv11
#print axioms Bij11w.sgn11
