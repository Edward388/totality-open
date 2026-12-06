/-
  lang/Jacobsthal — T43, cycle 43: Jacobsthal sums φ(a) = Σ_x χ(x (x² + a)) and their scaling law.

  p = 2m + 3, χ from lang/QChar.
    chi_cube      χ(t³) = χ(t)
    phi_scale     t ≠ 0 ⇒ φ(a t²) = χ(t) φ(a)             (x ↦ t x)
    phi_zero      φ(0) = Σ_x χ(x³) = 0
  For y² = x³ − x: a_p = −φ(−1) (the Frobenius trace is minus the character sum). Next: Σ_a φ(a)² = 2p(p − 1) for
  p ≡ 1 (mod 4) (ConicSum), whence φ(1)² + φ(n)² = 4p and a_p = ±2u with p = u² + v² — the CM modularity of
  y² = x³ − x in integers.

  Lean 4 core only, proofs by hand (lib_ring, lib_int from lib_shared), no axioms.
-/
import W1.lang.ConicSum

namespace Jacobsthal

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

def phi (a : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a))) (L m)

theorem chi_cube (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) :
    chi m ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) = chi m t := by
  by_cases ht : t = (ring (2 * m + 1 + 1)).zero
  · rw [ht, DetChain.zero_mul']
  · rw [chi_mul m hpr, chi_sq m hpr t ht]; lib_int

theorem reindex_mul (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (ring (2 * m + 1 + 1)).zero) (F : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun x => F ((ring (2 * m + 1 + 1)).mul t x)) (L m) = sumK LibInt.intR F (L m) :=
  reindex LibInt.intR _ (CMInert.complete_allZ _ LibInt.intR) ((ring (2 * m + 1 + 1)).mul t) ((ring (2 * m + 1 + 1)).mul (iv m t))
    (fun x => by rw [← (ring (2 * m + 1 + 1)).mul_assoc, iv_mul_self m hpr t ht, (ring (2 * m + 1 + 1)).one_mul])
    (fun y => by rw [← (ring (2 * m + 1 + 1)).mul_assoc, (ring (2 * m + 1 + 1)).mul_comm t, iv_mul_self m hpr t ht, (ring (2 * m + 1 + 1)).one_mul]) F

/-- **φ(a t²) = χ(t) φ(a).** -/
theorem phi_scale (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (ring (2 * m + 1 + 1)).zero) : phi m ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul t t)) = chi m t * phi m a := by
  have h := reindex_mul m hpr t ht (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul t t)))))
  show sumK LibInt.intR _ (L m) = _
  rw [← h]
  have pt : ∀ x, chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).mul t x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul t t))))
      = LibInt.intR.mul (chi m t) (chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a))) := fun x => by
    have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).mul t x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul t t)))
        = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) a)) := by lib_ring
    rw [e, chi_mul m hpr, chi_cube m hpr]
    rfl
  rw [sumK_ext LibInt.intR _ _ pt, ← mul_sumK]
  rfl

/-- **φ(0) = 0.** -/
theorem phi_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : phi m (ring (2 * m + 1 + 1)).zero = 0 := by
  show sumK LibInt.intR _ (L m) = 0
  have pt : ∀ x, chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) (ring (2 * m + 1 + 1)).zero)) = chi m x := fun x => by
    rw [DetChain.add_zero', ← (ring (2 * m + 1 + 1)).mul_assoc]
    have : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x) := by lib_ring
    rw [this, chi_cube m hpr]
  rw [sumK_ext LibInt.intR _ _ pt]
  exact chi_sum m hpr

end Jacobsthal

#print axioms Jacobsthal.chi_cube
#print axioms Jacobsthal.reindex_mul
#print axioms Jacobsthal.phi_scale
#print axioms Jacobsthal.phi_zero
