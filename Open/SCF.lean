/-
  stmt/Open/StandardConj.lean — Grothendieck's standard conjectures (entry SC, the prize statement) as a fixed open statement, for
  every smooth projective complex variety, with Betti cohomology (classes compared through integrals of closed basic
  forms, on window 2's stmt/hodgef layers):
    (existence)  it is not the case that X has no C¹ triangulation (double-negation form, as in HodgeConjR2: the
                 plain existence would decide whether X(ℂ) is empty);
    (B)          for every triangulation X0 and every i ≤ n, an algebraic correspondence on X × X inverts L^(n−i),
                 L the wedge with a Poincaré-dual form of an algebraic hyperplane section;
    (C)          the Künneth projectors are algebraic;
    (D)          numerically trivial rational cycles are homologically trivial;
    (I)          (−1)^k ⟨L^(n−2k) x, x⟩ ≥ 0 on primitive algebraic classes of codimension k ≤ n/2, with equality only
                 for homologically trivial x.
  Layers: stmt/scf/Prod (X × X, pullbacks, wedge), stmt/scf/Cyc (cycles, Poincaré duals, intersection numbers),
  stmt/scf/Conj (StdB, StdC, StdD, StdI, StdConj). Checklist: SC_MAP.md.
  Definitions only; SC is left open. Lean 4 core plus stmt/scf/Conj.
  This statement replaces SC (in progress): the entry SC of OPEN.md and PRIZE.md is now Open.SCF.SC.
  Area: Motives
  Main text: sec:sc (SECTION_SC, The Standard Conjectures; the link follows the latest web build)
-/
import W1.stmt.scf.Conj

namespace Open.SCF

/-- SC: every smooth projective complex variety has a triangulation (in the double-negation sense: it is not the
    case that it has none), and for every triangulation the standard conjectures B (Lefschetz type), C (Künneth
    type), D (homological = numerical equivalence) and I (Hodge index type) hold, with all the cycles,
    Poincaré-dual forms and integrals used existing. -/
def SC : Prop := StdConj

end Open.SCF

#print axioms Open.SCF.SC
