/-
  stmt/NSCNR2.lean — fixed open statement G795cnR2, the Crank–Nicolson form of G795 (stmt/NS) with approximate
  steps along real divergence-free states; replaces stmt/NSCNR.lean (G795cnR).
  Why it replaces it: G795cnR bounded every approximate run (stmt/NSCNR.CNRunE). The residual tolerance h^4 lets
  a run pick up, step by step, components that are not real (a_{-k} differs from conj a_k) or not divergence free;
  on such states the nonlinear term is no longer energy neutral, so the bound asked for more than the standard
  Galerkin approximation, which only follows real divergence-free fields. G795cnR2 asks the same existence and
  bound for runs whose states are all good: zero outside box R, real, and divergence free in box R.
  For every real divergence-free datum with finitely many modes, every ν > 0 and every time T there are B and N₀
  such that for every N ≥ N₀ and every truncation R
    (existence)  a good approximate run exists, and
    (bound)      every good approximate run has enstrophy ≤ B up to time T (t ≤ T·N steps).
  Definitions only, left open.
  Area: Navier–Stokes
  Main text: https://yoonsulee.org/v1se79.html (Section 79)
  Lean 4 core plus stmt/NSCNR.
-/
import W2.stmt.NSCNR

namespace Open.NS
open LibRat GalerkinQ GalerkinCN

/-- A good state: zero outside box R, real, divergence free in box R. -/
def GoodState (R : Nat) (a : K3 → V) : Prop :=
  (∀ k, inBox R k = false → a k = vz) ∧ (∀ k, vconj (a k) = a (kneg k)) ∧
    (∀ k, inBox R k = true → kdot k (a k) = cz)

/-- An approximate CN run all of whose states are good. -/
def CNRunG (R N : Nat) (ν : Q) (L : List (K3 × V)) (a : Nat → K3 → V) : Prop :=
  CNRunE R N ν L a ∧ ∀ t, GoodState R (a t)

/-- G795cnR2: good approximate CN runs exist, and every one has a truncation- and step-uniform enstrophy bound. -/
def G795cnR2 : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      (∃ a : Nat → K3 → V, CNRunG R N ν L a) ∧
      ∀ a : Nat → K3 → V, CNRunG R N ν L a → ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

end Open.NS

#print axioms Open.NS.GoodState
#print axioms Open.NS.CNRunG
#print axioms Open.NS.G795cnR2
