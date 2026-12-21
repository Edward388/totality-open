/-
  stmt/hodgef/TriangS.lean — layer H2 of the full Hodge statement, shell form: a C¹ triangulation of X(ℂ) whose
  simplices stay uniformly away from 0 in ℂᴺ⁺¹.
  ShellOn σ: there is r > 0 with |σ(t)|² ≥ r² for every point t of the simplex (at the approximation level, from some
  index on). Classically this follows from IsTriang (σ is continuous with nonzero values on a compact simplex); without
  axioms a uniform bound from pointwise positivity is a fan-theorem principle, so it is asked for explicitly. It is
  what the integrals of the forms of BasicForm2 (continuous on the shells 1/R² ≤ |z|² ≤ R² only) need.
  Definitions only. Lean 4 core plus stmt/hodgef/Triang.
-/
import W2.stmt.hodgef.Triang

namespace Open.HodgeF
open LibRat Open.RQ

/-- σ stays uniformly away from 0: |σ(t)|² ≥ r² on the simplex, from some approximation index on. -/
def ShellOn (σ : SSimplex) : Prop :=
  ∃ r, PosQ r ∧ ∀ t, InSimplex σ.d t → ∃ M : Nat, ∀ n, M ≤ n →
    leQ (mulQ r r) (sumQL (((σ.map t).map (fun c => c n)).map gnorm2))

/-- T is a C¹ triangulation of X whose simplices stay uniformly away from 0. -/
def IsTriangS (N : Nat) (eqs : List CPoly) (T : Triang) : Prop :=
  IsTriang N eqs T ∧ ∀ s, s ∈ T.K → ShellOn (T.sig s)

end Open.HodgeF

#print axioms Open.HodgeF.ShellOn
#print axioms Open.HodgeF.IsTriangS
