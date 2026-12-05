/-
  stmt/NS.lean — fixed open statement of the Navier–Stokes part of the chain (T37, cell G795), on the concrete
  Galerkin scheme ns/GalerkinQ (rational Fourier coefficients on T³, truncation box R, Leray projection, implicit
  viscosity and explicit nonlinearity, step h = 1/N).
    G795   for every real divergence-free datum with finitely many modes, every ν > 0 and every time T, the enstrophy
           of the scheme stays below one bound B for all truncations R, all steps h = 1/N with N ≥ N₀ and all times
           t·h ≤ T.
  This is the truncation- and step-uniform enstrophy bound that the convergence chain needs (closeness of the
  truncations on [0, T], NS_MAP G795); its continuum limit is global regularity. Definitions only, left open.
  Lean 4 core plus ns/GalerkinQ.
-/
import W2.ns.GalerkinQ

namespace Open.NS
open LibRat GalerkinQ

/-- G795: truncation- and step-uniform enstrophy bound for the concrete Galerkin scheme. -/
def G795 : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ N R t : Nat, N0 ≤ N → 0 < N → t ≤ T * N →
      leQ (enstrophy R (run R ν (invQ (qI (Int.ofNat N))) (fieldOf L) t)) B

end Open.NS

#print axioms Open.NS.G795
