/-
  stmt/NSCN.lean — fixed open statement G795cn: the Crank–Nicolson form of G795 (stmt/NS), on the concrete Galerkin
  data of ns/GalerkinQ and the CN step relation of ns/GalerkinCN. For every real divergence-free datum with finitely
  many modes, every ν > 0 and every time T there are B and N₀ such that every CN run (any sequence of fields
  satisfying the step relation from the truncated datum), for every truncation R and step h = 1/N, N ≥ N₀, has
  enstrophy ≤ B up to time T. Definitions only, left open.
  Lean 4 core plus ns/GalerkinCN.
-/
import W2.ns.GalerkinCN

namespace Open.NS
open LibRat GalerkinQ GalerkinCN

/-- G795cn: truncation- and step-uniform enstrophy bound for every Crank–Nicolson run. -/
def G795cn : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat) (a : Nat → K3 → V), N0 ≤ N → 0 < N →
      a 0 = trunc R (fieldOf L) →
      (∀ t, CNStep R ν (invQ (qI (Int.ofNat N))) (a t) (a (t + 1))) →
      ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

end Open.NS

#print axioms Open.NS.G795cn
