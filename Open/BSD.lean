/-
  stmt/T39.lean — fixed open statements of the Birch–Swinnerton-Dyer part of the chain (T39), on the congruent
  number curves E_n : y² = x³ − n²x. Every object is a concrete definition of the chain:
    Tunnell.tA, Tunnell.tB   Tunnell's counts (bsd/Tunnell): for odd n, A = #{x² + 2y² + 8z² = n},
                             B = #{x² + 2y² + 32z² = n}; for even n = 2m, A = #{x² + 4y² + 8z² = m},
                             B = #{x² + 4y² + 32z² = m}, over (x, y, z) ∈ ℤ³
    Squarefree n             no square k² > 1 divides n
    PtY n                    E_n has a rational point with y ≠ 0, in the integer model x = u/d², y = v/d³:
                             v² = u(u² − n²d⁴), d ≠ 0, v ≠ 0
  In the chain, PtY n is equivalent to "n is a congruent number" and, with the torsion of E_n equal to E_n[2]
  (G906b), to rank E_n(ℚ) > 0. Each open statement is a definition of a proposition, left open (no proof here).
    T39a   PtY n ⇒ A = 2B                 (Tunnell's criterion; the chain has no proof yet)
    T39b   A = 2B ⇒ PtY n                 (the converse; the BSD direction for E_n)
    T39    both, for every squarefree n ≥ 1
  The general statement (ord_{s=1} L(E, s) = rank E(ℚ) for every E/ℚ, with the leading-coefficient formula) waits on
  the definition of L(E, s) inside the chain.
  Lean 4 core plus bsd/Tunnell.
-/
import W2.bsd.Tunnell

namespace Open.BSD

/-- n is squarefree: the only k with k² ∣ n is k = 1. -/
def Squarefree (n : Nat) : Prop := ∀ k : Nat, k * k ∣ n → k = 1

/-- E_n : y² = x³ − n²x has a rational point with y ≠ 0 (integer model x = u/d², y = v/d³). -/
def PtY (n : Nat) : Prop :=
  ∃ u v d : Int, d ≠ 0 ∧ v ≠ 0 ∧
    v * v = u * (u * u - Int.ofNat n * Int.ofNat n * (d * d * (d * d)))

/-- T39a (Tunnell's criterion): a rational point with y ≠ 0 forces A = 2B. -/
def T39a : Prop :=
  ∀ n : Nat, 0 < n → Squarefree n → PtY n → Tunnell.tA n = 2 * Tunnell.tB n

/-- T39b (the converse, the BSD direction for E_n): A = 2B gives a rational point with y ≠ 0. -/
def T39b : Prop :=
  ∀ n : Nat, 0 < n → Squarefree n → Tunnell.tA n = 2 * Tunnell.tB n → PtY n

/-- T39: n squarefree is congruent (E_n has a point with y ≠ 0) exactly when A = 2B. -/
def T39 : Prop := T39a ∧ T39b

end Open.BSD

#print axioms Open.BSD.T39a
#print axioms Open.BSD.T39b
#print axioms Open.BSD.T39
