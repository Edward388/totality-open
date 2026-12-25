/-
  stmt/NSCNR3.lean — fixed open statement G795cnR3, the Crank–Nicolson form of G795 (stmt/NS) asking for one bounded
  good approximate run (existence form); refines stmt/NSCNR2.lean (G795cnR2), which stays as it is.
  Why it is added: G795cnR2 bounds every good approximate run. The implicit CN step can have, besides the small
  branch produced by the Picard iteration (ns/PicardRun, ns/MidRun), a far branch whose midpoint enstrophy is of
  size 1/h (ns/MidEnergy, ns/MidGap, ns/MidOut3); whether such branches exist is open, and if they do, G795cnR2 is
  false for a reason that has nothing to do with the flow. The Galerkin approximation of the standard statement
  follows one solution per truncation, so G795cnR3 asks for one good run per (N, R) with the uniform bound:
  For every real divergence-free datum with finitely many modes, every nu > 0 and every time T there are B and N0
  such that for every N >= N0 and every truncation R some good approximate run has enstrophy <= B up to time T.
    G795cnR3      the statement (left open)
    r3_of_r2      G795cnR2 implies G795cnR3
  Area: Navier–Stokes
  Main text: https://yoonsulee.org/v1se79.html (Section 79)
  Lean 4 core plus stmt/NSCNR2.
-/
import W2.stmt.NSCNR2

namespace Open.NS
open LibRat GalerkinQ GalerkinCN

/-- G795cnR3: for every truncation and step count past N0 some good approximate CN run keeps the enstrophy below a
bound B that depends only on the datum, nu and T. -/
def G795cnR3 : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      ∃ a : Nat → K3 → V, CNRunG R N ν L a ∧ ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

/-- **G795cnR2 implies G795cnR3.** -/
theorem r3_of_r2 (h : G795cnR2) : G795cnR3 := fun L ν T hr hd hν => by
  obtain ⟨B, N0, hB⟩ := h L ν T hr hd hν
  refine ⟨B, N0, fun N R hN hN0 => ?_⟩
  obtain ⟨ex, bd⟩ := hB N R hN hN0
  obtain ⟨a, ha⟩ := ex
  exact ⟨a, ha, bd a ha⟩

end Open.NS

#print axioms Open.NS.G795cnR3
#print axioms Open.NS.r3_of_r2
