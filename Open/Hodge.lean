/-
  stmt/Hodge.lean — fixed open statements of the Hodge part of the chain (T41) on Fermat varieties, at the level of
  characters, with the concrete predicate AlgStd.AlgStd (hodge/AlgStd: closure of pairs, Hasse–Davenport tuples and
  Aoki's ξ₁₂ under sum, permutation, cancellation, Galois twist and pullback). Each open statement is a definition of
  a proposition, left open (no proof here).
    G758    the length-5 seed [2, 10, 50, 54, 64] at m = 72 (= 2·[1, 5, 25, 27, 32] at m = 36) is in AlgStd
    G510b   the two remaining length-5 seeds, [1, 16, 25, 38, 40] at m = 48 and [2, 10, 50, 54, 64] at m = 72
    G479c   the length-6 Hodge characters not reached by the inductive method at m = 140 (108 characters, 6 unit
            orbits) and m = 144 (776 characters, 50 unit orbits): every orbit representative below is in AlgStd
            (AlgStd is closed under the Galois twist, so the representatives suffice)
  The seeds and representatives are balanced and indecomposable (hodge/Seeds5, hodge/Seed48, hodge/Open148; the
  representatives at m = 144 from the reach computation a2_rodd 31945365, unit orbits recomputed).
  Lean 4 core plus hodge/AlgStd.
-/
import W2.hodge.AlgStd

namespace Open.Hodge
open AlgStd

/-- Orbit representatives of the unreached length-6 Hodge characters at m = 140. -/
def reps140 : List (List Nat) := [
    [1, 36, 71, 74, 106, 132], [1, 58, 71, 86, 90, 114], [2, 12, 86, 90, 114, 116], [2, 40, 48, 84, 122, 124],
    [2, 40, 58, 86, 114, 120], [2, 45, 58, 86, 114, 115]]

/-- Orbit representatives of the unreached length-6 Hodge characters at m = 144. -/
def reps144 : List (List Nat) := [
    [1, 6, 23, 119, 141, 142], [1, 22, 73, 98, 100, 138], [1, 23, 50, 98, 119, 141], [1, 25, 73, 97, 98, 138],
    [1, 37, 73, 76, 109, 136], [1, 50, 52, 73, 118, 138], [1, 50, 69, 73, 98, 141], [1, 50, 73, 78, 98, 132],
    [1, 50, 73, 96, 98, 114], [1, 50, 73, 98, 102, 108], [2, 12, 22, 118, 138, 140], [2, 20, 50, 114, 118, 128],
    [2, 20, 74, 100, 104, 132], [2, 20, 74, 100, 108, 128], [2, 20, 74, 108, 112, 116], [2, 22, 36, 114, 118, 140],
    [2, 22, 39, 111, 118, 140], [2, 22, 48, 102, 118, 140], [2, 22, 52, 100, 118, 138], [2, 26, 74, 98, 100, 132],
    [2, 38, 74, 80, 110, 128], [2, 38, 74, 96, 110, 112], [2, 52, 56, 74, 116, 132], [2, 52, 66, 74, 100, 138],
    [2, 52, 74, 80, 108, 116], [2, 52, 74, 84, 100, 120], [2, 52, 74, 96, 100, 108], [3, 18, 21, 117, 135, 138],
    [3, 21, 54, 102, 117, 135], [3, 32, 57, 75, 129, 136], [3, 39, 75, 84, 111, 120], [3, 42, 51, 81, 117, 138],
    [3, 48, 51, 81, 117, 132], [3, 48, 57, 75, 120, 129], [3, 51, 54, 75, 123, 126], [3, 51, 54, 81, 117, 126],
    [3, 51, 66, 81, 114, 117], [4, 16, 52, 108, 116, 136], [4, 20, 24, 116, 132, 136], [4, 20, 42, 100, 128, 138],
    [4, 20, 42, 114, 116, 136], [4, 20, 48, 108, 116, 136], [4, 20, 48, 112, 116, 132], [4, 20, 54, 100, 126, 128],
    [4, 20, 56, 104, 116, 132], [4, 20, 56, 108, 116, 128], [4, 28, 76, 100, 104, 120], [4, 56, 60, 76, 104, 132],
    [6, 27, 63, 99, 102, 135], [9, 45, 48, 81, 117, 132]]

/-- G758: the length-5 seed at m = 72 is algebraic (in AlgStd). -/
def G758 : Prop := AlgStd 72 [2, 10, 50, 54, 64]

/-- G510b: the remaining length-5 seeds at m = 48 and m = 72 are algebraic. -/
def G510b : Prop := AlgStd 48 [1, 16, 25, 38, 40] ∧ AlgStd 72 [2, 10, 50, 54, 64]

/-- G479c: every unreached length-6 orbit at m = 140 and m = 144 is algebraic. -/
def G479c : Prop := (∀ c, c ∈ reps140 → AlgStd 140 c) ∧ (∀ c, c ∈ reps144 → AlgStd 144 c)

end Open.Hodge

#print axioms Open.Hodge.G758
#print axioms Open.Hodge.G510b
#print axioms Open.Hodge.G479c
