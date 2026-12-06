/-
  lang/Quat11R — T51 / G4 (b2), step (E1a-2c1): **product of real parts of the cubic character**.
  With re(a + bζ) = 2a − b = 2 Re(a + bζ) on ℤ[ζ₃] and χ = Chi11.w11:
    re_pair   re(x)·re(y) = re(x y) + re(x ȳ) for x, y ∈ {0, 1, ζ, ζ²}
    re_w      re χ(α) · re χ(β) = re(χ(α)χ(β)) + re(χ(α)χ(β̄))
  Summed over N α + N β = 2n, the second term is the first after β ↦ β̄ (norm preserving), so
  (Σ_(Nα=k) re χ(α))(Σ_(Nβ=l) re χ(β)) summed over k + l = 2n is 2 Σ re Φ — the step from 16 a_η(n) (Theta11A)
  to the class count 4 a_η(n) = r_Λ(n) − r_(Λ_ω)(2n).
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Quat11X

namespace Quat11R

open All27w (sg)
open Chi11 (w11 tbl sg_pm)
open Quat11X (conj3)

/-- 2·Re on ℤ[ζ₃]. -/
def re (p : Int × Int) : Int := 2 * p.1 - p.2

theorem re_pair (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    re (tbl u v) * re (tbl s t) =
      re ((Cyclo3.cyc3 LibInt.intR).mul (tbl u v) (tbl s t)) + re ((Cyclo3.cyc3 LibInt.intR).mul (tbl u v) (conj3 (tbl s t))) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl

/-- **re χ(α) · re χ(β) = re(χ(α)χ(β)) + re(χ(α)χ(β̄)).** -/
theorem re_w (a b : Int × Int) :
    re (w11 a) * re (w11 b) =
      re ((Cyclo3.cyc3 LibInt.intR).mul (w11 a) (w11 b)) + re ((Cyclo3.cyc3 LibInt.intR).mul (w11 a) (w11 (Euc11.cj b))) := by
  rw [Quat11X.w11_cj b]
  exact re_pair _ _ _ _ (sg_pm a.1) (sg_pm a.2) (sg_pm b.1) (sg_pm b.2)

end Quat11R

#print axioms Quat11R.re
#print axioms Quat11R.re_pair
#print axioms Quat11R.re_w
