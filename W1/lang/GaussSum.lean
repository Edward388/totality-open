/-
  lang/GaussSum — G1 (T43): the quadratic Gauss sum over ℤ[ζ_p], algebraically.

  p = 2m + 3 prime, χ the quadratic character of 𝔽_p (QChar). The group ring ℤ[C_p] is the ring of functions 𝔽_p → ℤ with the
  convolution (f ⋆ h)(c) = Σ_a f(a) h(c − a); ζ^a is the point mass at a, and ℤ[ζ_p] = ℤ[C_p]/(N) with N = Σ_a ζ^a (the constant
  function 1). The Gauss sum is g = Σ_a χ(a) ζ^a, i.e. the function χ itself.
    term          χ(a) χ(c − a) = χ(−1) χ((a + 0)(a − c))
    gauss_ne      c ≠ 0:  (g ⋆ g)(c) = −χ(−1)                    (ConicSum.conic_sum)
    gauss_zero    (g ⋆ g)(0) = χ(−1)(p − 1)                      (χ(a²) = 1 for a ≠ 0)
    gauss_sq      g ⋆ g = χ(−1)·(p·ζ⁰ − N)                       in ℤ[C_p]
    gauss_N       g ⋆ N = 0                                       (QChar.chi_sum)
    gauss_star    g ⋆ g + χ(−1)·N = p*·ζ⁰ with p* = χ(−1)·p:  g² = p* in ℤ[ζ_p] = ℤ[C_p]/(N)
  So √p* = g ∈ ℤ[ζ_p]: the quadratic field ℚ(√p*) lies in the cyclotomic field ℚ(ζ_p) (Kronecker–Weber for the quadratic
  character of conductor p).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.ConicSum

namespace GaussSum

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- convolution in ℤ[C_p]. -/
def conv (f h : Zp (2 * m + 1 + 1) → Int) (c : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun a => f a * h ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (L m)

/-- the norm element N = Σ_a ζ^a. -/
def N : Zp (2 * m + 1 + 1) → Int := fun _ => 1

/-- ζ⁰ = 1. -/
def d0 (c : Zp (2 * m + 1 + 1)) : Int := delta LibInt.intR c (ring (2 * m + 1 + 1)).zero

theorem sum_one : ∀ k, sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) k) = Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    show sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) k ++ [mk (2 * m + 1 + 1) k]) = _
    rw [sumK_append, sum_one k]
    show Int.ofNat k + (1 + 0) = Int.ofNat (k + 1)
    rfl

theorem term (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c a : Zp (2 * m + 1 + 1)) :
    chi m a * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg c))) := by
  rw [← chi_mul m hpr, ← chi_mul m hpr]
  congr 1
  lib_ring

theorem neg_ne (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).zero ≠ (ring (2 * m + 1 + 1)).neg c := fun e => by
  apply hc
  calc c = (ring (2 * m + 1 + 1)).add c (ring (2 * m + 1 + 1)).zero := (DetChain.add_zero' (ring (2 * m + 1 + 1)) c).symm
    _ = (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg c) := by rw [e]
    _ = (ring (2 * m + 1 + 1)).zero := (ring (2 * m + 1 + 1)).add_neg c

/-- **c ≠ 0: (g ⋆ g)(c) = −χ(−1).** -/
theorem gauss_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    conv m (chi m) (chi m) c = - chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  show sumK LibInt.intR (fun a => chi m a * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (L m) = _
  rw [sumK_ext LibInt.intR _ _ (term m hpr c)]
  refine (mul_sumK LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) _ (L m)).symm.trans ?_
  rw [conic_sum m hpr _ _ (neg_ne m c hc)]
  show chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * -1 = _
  lib_int

/-- **(g ⋆ g)(0) = χ(−1)(p − 1).** -/
theorem gauss_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : conv m (chi m) (chi m) (ring (2 * m + 1 + 1)).zero = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (Int.ofNat (2 * m + 1 + 1 + 1) - 1) := by
  have pt : ∀ a, chi m a * chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a)) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (1 + -1 * d0 m a) := fun a => by
    rw [show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) a by lib_ring, chi_mul m hpr]
    by_cases ha : a = (ring (2 * m + 1 + 1)).zero
    · rw [ha, chi_zero]
      show (0 : Int) * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * 0) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (1 + -1 * (if (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero then 1 else 0))
      rw [ite_pos' _ _ rfl]; lib_int
    · have h1 : chi m a * chi m a = 1 := by rw [← chi_mul m hpr]; exact chi_sq m hpr a ha
      show chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * chi m a) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (1 + -1 * (if a = (ring (2 * m + 1 + 1)).zero then 1 else 0))
      rw [ite_neg' _ _ ha, show chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * chi m a) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (chi m a * chi m a) by lib_int, h1]
      lib_int
  show sumK LibInt.intR (fun a => chi m a * chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a))) (L m) = _
  rw [sumK_ext LibInt.intR _ _ pt]
  refine (mul_sumK LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (fun a => LibInt.intR.add 1 (LibInt.intR.mul (-1) (d0 m a))) (L m)).symm.trans ?_
  rw [sumK_add, ← mul_sumK]
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  rw [show sumK LibInt.intR (fun a => d0 m a) (L m) = 1 from hc]
  show chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) + -1 * 1) = _
  rw [sum_one]
  lib_int

/-- **g² = χ(−1)·(p − N) in ℤ[C_p].** -/
theorem gauss_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) :
    conv m (chi m) (chi m) c = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (Int.ofNat (2 * m + 1 + 1 + 1) * d0 m c - N m c) := by
  by_cases hc : c = (ring (2 * m + 1 + 1)).zero
  · rw [hc, gauss_zero m hpr]
    show _ = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (Int.ofNat (2 * m + 1 + 1 + 1) * (if (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero then 1 else 0) - 1)
    rw [ite_pos' _ _ rfl]; lib_int
  · rw [gauss_ne m hpr c hc]
    show _ = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (Int.ofNat (2 * m + 1 + 1 + 1) * (if c = (ring (2 * m + 1 + 1)).zero then 1 else 0) - 1)
    rw [ite_neg' _ _ hc]; lib_int

/-- **g ⋆ N = 0**: g lies in the augmentation ideal. -/
theorem gauss_N (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) : conv m (chi m) (N m) c = 0 := by
  show sumK LibInt.intR (fun a => chi m a * 1) (L m) = 0
  rw [sumK_ext LibInt.intR _ (chi m) (fun a => by lib_int)]
  exact chi_sum m hpr

/-- **g² = p* in ℤ[ζ_p] = ℤ[C_p]/(N)**, p* = χ(−1)·p: (g ⋆ g)(c) + χ(−1)·N(c) = p*·ζ⁰(c) for every c. -/
theorem gauss_star (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) :
    conv m (chi m) (chi m) c + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * N m c = (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * Int.ofNat (2 * m + 1 + 1 + 1)) * d0 m c := by
  rw [gauss_sq m hpr c]; lib_int

end GaussSum

#print axioms GaussSum.conv
#print axioms GaussSum.sum_one
#print axioms GaussSum.term
#print axioms GaussSum.neg_ne
#print axioms GaussSum.gauss_ne
#print axioms GaussSum.gauss_zero
#print axioms GaussSum.gauss_sq
#print axioms GaussSum.gauss_N
#print axioms GaussSum.gauss_star
