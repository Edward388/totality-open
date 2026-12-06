/-
  lang/OpenStmt — the open statements T21 and G4b2 of window 1 in the form of the open annex (Open/Langlands.lean):
  each is a Prop fixed on concrete definitions of the chain.
  Area: Langlands
    T21     cuspidal rank of the relation matrix of Γ₀(π) for the Bianchi groups (lang/BianchiCusp.T21)
    G4b2    modularity of 11a for every n: η(z)²η(11z)² has the L-series coefficients of 11a (lang/OpenLang.G4b2)
  Lean 4 core only; definitions, no axioms.
-/
import W1.lang.BianchiCusp
import W1.lang.OpenLang

namespace Open.Langlands

/-- T21: at every prime π of prime norm in O_d (d = 1, 2, 7, 11) the relation matrix of Γ₀(π) loses rank only along the cuspidal and Eisenstein directions. -/
def T21 : Prop := BianchiCusp.T21

/-- G4b2: for every n ≥ 1 the n-th coefficient of η(z)²η(11z)² equals the n-th L-series coefficient of 11a. -/
def G4b2 : Prop := OpenLang.G4b2

end Open.Langlands

#print axioms Open.Langlands.T21
#print axioms Open.Langlands.G4b2
