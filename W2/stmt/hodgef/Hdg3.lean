/-
  stmt/hodgef/Hdg3.lean — closed forms and rational Hodge cycles with integrals as Riemann nets (stmt/hodgef/Net).
  As stmt/hodgef/Hdg (ClosedOn, ChainInt) and stmt/hodgef/Hdg2 (HodgeCycle2), but every integral is the Riemann net
  of stmt/hodgef/Net instead of a value v : CR assumed to exist. In ClosedOn and HodgeCycle2 the integrals appear as
  "for every v with IntSimplex ... v", which holds vacuously when no such v is given; with nets nothing is assumed.
    ClosedOnN N eqs k ω    Σᵢ (−1)ⁱ ∫_{faceᵢ τ} ω = 0 (as nets) for every C¹ simplex τ of dimension k + 1 in the cone of X
    chainNet T γ ω         the net of Σ_s q_s ∫_{σ_s} ω for the rational chain γ = Σ q_s s of T
    HodgeCycle3            γ is a 2m-cycle of T with ∫_γ ω = 0 (as nets) for every closed continuous form ω ∈ F^{m+1}
  Definitions only. Lean 4 core plus stmt/hodgef/Net, stmt/hodgef/Basic2, stmt/hodgef/Hdg.
-/
import W2.stmt.hodgef.Net
import W2.stmt.hodgef.Basic2
import W2.stmt.hodgef.Hdg

namespace Open.HodgeF
open LibRat Open.RQ

/-- ω is closed on X: the alternating sum of its Riemann nets over the faces of every C¹ simplex of dimension
    k + 1 in the cone of X has limit 0. -/
def ClosedOnN (N : Nat) (eqs : List CPoly) (k : Nat) (ω : Form) : Prop :=
  ∀ τ : SSimplex, τ.d = k + 1 → IsSmooth N τ → (∀ t, InSimplex τ.d t → PtX N eqs (τ.map t)) →
    NetEq (netComb ((List.range (k + 2)).map (fun i => if i % 2 = 0 then (oneQ, zeroQ) else (negQ oneQ, zeroQ)))
      ((List.range (k + 2)).map (fun i => intNet (faceS τ i) ω))) zeroNet

/-- The net of Σ_s q_s ∫_{σ_s} ω for the chain γ of T. -/
def chainNet (T : Triang) (γ : Chain) (ω : Form) : CNet :=
  netComb (γ.map (fun e => (e.2, zeroQ))) (γ.map (fun e => intNet (T.sig e.1) ω))

/-- γ is a rational Hodge cycle of degree 2m on X (triangulated by T): ∫_γ ω = 0 for every closed continuous form
    ω ∈ F^{m+1} on X, integrals as nets. -/
def HodgeCycle3 (N : Nat) (eqs : List CPoly) (T : Triang) (m : Nat) (γ : Chain) : Prop :=
  IsCycle T.K (2 * m) γ ∧
  ∀ ω : Form, BasicForm2 N ω → InFm1 m ω → ClosedOnN N eqs (2 * m) ω → NetEq (chainNet T γ ω) zeroNet

end Open.HodgeF

#print axioms Open.HodgeF.ClosedOnN
#print axioms Open.HodgeF.chainNet
#print axioms Open.HodgeF.HodgeCycle3
