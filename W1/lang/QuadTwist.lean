/-
  lang/QuadTwist — T43, cycle 294: quadratic twists of an arbitrary Weierstrass curve, every odd p.

  p = 2m + 3, χ the Legendre symbol (QChar), W(a, b) = Σ_x χ(x³ + ax + b) (so a_p(y² = x³ + ax + b) = −W(a, b)).
    quad_twist   t ≠ 0 ⇒ W(t²a, t³b) = χ(t) W(a, b)              (x ↦ t x, χ(t³) = χ(t))
    twist_sq     t ≠ 0 ⇒ W(t⁴a, t⁶b) = W(a, b)                     (isomorphic curves)
    sum_b        Σ_b W(a, b) = 0                                   (the a_p of the pencil b ↦ E_{a,b} average to 0)
  The twist by a non-square multiplies a_p by −1 — for every curve, not only the CM ones.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.Jacobsthal

namespace QuadTwist

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal

variable (m : Nat)

def W (a b : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b))) (L m)

/-- **Quadratic twist**: W(t²a, t³b) = χ(t) W(a, b). -/
theorem quad_twist (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b t : Zp (2 * m + 1 + 1)) (ht : t ≠ (ring (2 * m + 1 + 1)).zero) :
    W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b) = chi m t * W m a b := by
  unfold W
  rw [← reindex_mul m hpr t ht]
  have h : ∀ x, chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).mul t x)))
      ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul t x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b)))
      = chi m t * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b)) := fun x => by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t x) ((ring (2 * m + 1 + 1)).mul t x)))
        ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) a) ((ring (2 * m + 1 + 1)).mul t x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) b))
        = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul t t)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b)) by lib_ring,
      chi_mul m hpr, chi_cube m hpr]
  rw [sumK_ext LibInt.intR _ _ h, show chi m t * sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b))) (L m)
      = LibInt.intR.mul (sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b))) (L m)) (chi m t) by
        exact LibInt.intR.mul_comm _ _, sumK_mul]
  exact sumK_ext LibInt.intR _ _ (fun x => LibInt.intR.mul_comm _ _) _

/-- **Twisting by a square does nothing**: W(t⁴a, t⁶b) = W(a, b). -/
theorem twist_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b t : Zp (2 * m + 1 + 1)) (ht : t ≠ (ring (2 * m + 1 + 1)).zero) :
    W m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).mul t t)) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).mul t t))) b)
      = W m a b := by
  have htt : (ring (2 * m + 1 + 1)).mul t t ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    cases nozd (2 * m + 1) hpr _ _ e with
    | inl h => exact ht h
    | inr h => exact ht h
  have h := quad_twist m hpr a b ((ring (2 * m + 1 + 1)).mul t t) htt
  rw [chi_sq m hpr t ht] at h
  calc _ = 1 * W m a b := h
    _ = W m a b := by lib_int

theorem sum_zero : ∀ l : List (Zp (2 * m + 1 + 1)), sumK LibInt.intR (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by
    show LibInt.intR.add 0 (sumK LibInt.intR (fun _ => (0 : Int)) l) = 0
    rw [sum_zero l]; rfl

/-- **The traces of the curves y² = x³ + ax + b sum to zero over b**: Σ_b W(a, b) = 0. -/
theorem sum_b (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) : sumK LibInt.intR (fun b => W m a b) (L m) = 0 := by
  unfold W
  rw [← sumK_swap LibInt.intR (fun x b => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b))) (L m) (L m)]
  have h : ∀ x, sumK LibInt.intR (fun b => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b))) (L m) = 0 := fun x => by
    have e := shift_sum m (chi m) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x))
    rw [sumK_ext LibInt.intR _ (fun b => chi m ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x)))) (fun b => by
          rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) b) = (ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a x)) by lib_ring]) _,
      e]
    exact chi_sum m hpr
  rw [sumK_ext LibInt.intR _ _ h]
  exact sum_zero m _

end QuadTwist

#print axioms QuadTwist.quad_twist
#print axioms QuadTwist.twist_sq
#print axioms QuadTwist.sum_zero
#print axioms QuadTwist.sum_b
