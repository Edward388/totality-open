/-
  stmt/hodgef/Hdg2.lean — rational Hodge cycles with the corrected basic forms (stmt/hodgef/Basic2).
  As stmt/hodgef/Hdg.HodgeCycle, with BasicForm2 (continuity on ℂᴺ⁺¹ ∖ 0) in place of BasicForm.
  Definitions only. Lean 4 core plus stmt/hodgef/Basic2, stmt/hodgef/Hdg.
-/
import W2.stmt.hodgef.Basic2
import W2.stmt.hodgef.Hdg

namespace Open.HodgeF
open LibRat Open.RQ

/-- γ is a rational Hodge cycle of degree 2m on X (triangulated by T): ∫_γ ω = 0 for every closed continuous
    form ω ∈ F^{m+1} on X. -/
def HodgeCycle2 (N : Nat) (eqs : List CPoly) (T : Triang) (m : Nat) (γ : Chain) : Prop :=
  IsCycle T.K (2 * m) γ ∧
  ∀ ω : Form, BasicForm2 N ω → InFm1 m ω → ClosedOn N eqs (2 * m) ω → ∀ v, ChainInt T γ ω v → EqC v zeroC

end Open.HodgeF

#print axioms Open.HodgeF.HodgeCycle2
