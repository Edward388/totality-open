/-
  stmt/HodgeQ.lean — the rational form of the Fermat cell G479c (stmt/Hodge.lean). The Hodge conjecture concerns
  rational classes: a character c is rationally algebraic when some positive multiple k·c (c repeated k times) is in
  the integral closure AlgStd.AlgStd. G479cQ states this for every orbit representative at m = 140 and m = 144.
  (G479c itself, the integral statement, stays open.)
    rep       c repeated k times
    G479cQ    the rational statement
  Lean 4 core plus stmt/Hodge.
-/
import W2.stmt.Hodge

namespace Open.Hodge
open AlgStd

/-- The list c repeated k times (the character k·c). -/
def rep : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, c => c ++ rep k c

/-- G479cQ: every unreached length-6 orbit at m = 140 and m = 144 is rationally algebraic. -/
def G479cQ : Prop :=
  (∀ c, c ∈ reps140 → ∃ k, 0 < k ∧ AlgStd 140 (rep k c)) ∧ (∀ c, c ∈ reps144 → ∃ k, 0 < k ∧ AlgStd 144 (rep k c))

end Open.Hodge

#print axioms Open.Hodge.G479cQ
