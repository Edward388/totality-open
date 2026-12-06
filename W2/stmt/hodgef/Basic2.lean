/-
  stmt/hodgef/Basic2.lean — corrected continuity condition for basic forms (layer H4, part 1).
  stmt/hodgef/Basic.BasicForm uses Simplex.ContCoef, which asks for continuity of the coefficients on every ball
  |z| ≤ R, including near z = 0. The coefficients of a basic form of positive degree are homogeneous of degree
  (−|I|, −|J|) and are unbounded near 0, so that condition forces every basic form of positive degree to vanish
  (and made the earlier statement stmt/HodgeFull vacuous). Here continuity is asked on the shells
  1/R² ≤ |z|² ≤ R², the compact subsets of ℂᴺ⁺¹ ∖ 0, which is continuity on ℙᴺ.
    ContCoefS N ω    a modulus of continuity on each shell
    BasicForm2 N ω   canonical, continuous on shells, homogeneous, horizontal (a continuous form on ℙᴺ)
  Definitions only. Lean 4 core plus stmt/hodgef/Basic.
-/
import W2.stmt.hodgef.Basic

namespace Open.HodgeF
open LibRat Open.RQ

/-- Coefficients are continuous on ℂᴺ⁺¹ ∖ 0: a modulus of continuity on each shell 1/R² ≤ |z|² ≤ R². -/
def ContCoefS (N : Nat) (ω : Form) : Prop :=
  ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = N + 1 → w.length = N + 1 →
    leQ (invQ (mulQ R R)) (sumQL (z.map gnorm2)) → leQ (sumQL (z.map gnorm2)) (mulQ R R) →
    leQ (invQ (mulQ R R)) (sumQL (w.map gnorm2)) → leQ (sumQL (w.map gnorm2)) (mulQ R R) →
    (∀ i, i ≤ N → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
    leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)

/-- ω is (the pullback of) a continuous form on ℙᴺ. -/
def BasicForm2 (N : Nat) (ω : Form) : Prop :=
  Canonical N ω ∧ ContCoefS N ω ∧ Homogeneous N ω ∧ HorizE N ω ∧ HorizEb N ω

end Open.HodgeF

#print axioms Open.HodgeF.BasicForm2
