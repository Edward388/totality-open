/-
  stmt/NSCNR.lean — fixed open statement G795cnR, the Crank–Nicolson form of G795 (stmt/NS) with approximate steps;
  replaces stmt/NSCN.lean (G795cn).
  Why it replaces it: G795cn quantified over every sequence a with CNStep (ns/GalerkinCN) holding exactly over ℚ.
  The step is an implicit quadratic equation, whose solutions are in general irrational, so for most data no such
  sequence exists and G795cn held vacuously. G795cnR uses steps with a small residual and asks for existence:
    a′ is an ε-step from a (truncation R, viscosity ν, step h) when a′_k = 0 outside box R and
        Σ_{k ∈ box R} |a′_k − a_k − h·(nonlin R s k − ν|k|² s_k)|² ≤ ε,   s = (a + a′)/2;
  with h = 1/N and ε = h⁴. For every real divergence-free datum with finitely many modes, every ν > 0 and every
  time T there are B and N₀ such that for every N ≥ N₀ and every truncation R
    (existence)  an ε-run exists: a sequence from the truncated datum whose steps are ε-steps, and
    (bound)      every ε-run has enstrophy ≤ B up to time T (t ≤ T·N steps).
  Definitions only, left open.
  Area: Navier–Stokes
  Main text: https://yoonsulee.org/v1se79.html (Section 79)
  Lean 4 core plus ns/GalerkinCN.
-/
import W2.ns.GalerkinCN

namespace Open.NS
open LibRat GalerkinQ GalerkinCN

/-- The CN residual at k: a′_k − a_k − h·(nonlin R s k − ν|k|² s_k), s = (a + a′)/2. -/
def cnRes (R : Nat) (ν h : Q) (a a' : K3 → V) (k : K3) : V :=
  vadd (a' k) (vneg (vadd (a k) (vsc h (vadd (nonlin R (mid a a') k) (vneg (vsc (mulQ ν (k2 k)) (mid a a' k)))))))

/-- a′ is a Crank–Nicolson step from a up to squared residual ε (and vanishes outside box R). -/
def CNStepE (R : Nat) (ν h ε : Q) (a a' : K3 → V) : Prop :=
  (∀ k : K3, inBox R k = false → a' k = vz) ∧ leQ (qsum (box R) (fun k => vnorm2 (cnRes R ν h a a' k))) ε

/-- h⁴ -/
def pow4 (h : Q) : Q := mulQ (mulQ h h) (mulQ h h)

/-- An approximate CN run from the truncated datum, step h = 1/N, tolerance h⁴. -/
def CNRunE (R N : Nat) (ν : Q) (L : List (K3 × V)) (a : Nat → K3 → V) : Prop :=
  a 0 = trunc R (fieldOf L) ∧
  ∀ t, CNStepE R ν (invQ (qI (Int.ofNat N))) (pow4 (invQ (qI (Int.ofNat N)))) (a t) (a (t + 1))

/-- G795cnR: approximate CN runs exist, and every one has a truncation- and step-uniform enstrophy bound. -/
def G795cnR : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      (∃ a : Nat → K3 → V, CNRunE R N ν L a) ∧
      ∀ a : Nat → K3 → V, CNRunE R N ν L a → ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

end Open.NS

#print axioms Open.NS.cnRes
#print axioms Open.NS.CNStepE
#print axioms Open.NS.G795cnR
