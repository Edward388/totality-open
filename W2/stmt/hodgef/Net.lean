/-
  stmt/hodgef/Net.lean — integrals as Riemann nets (HODGE goal HC-T3f). The integral of a form over a C¹ simplex is
  kept as the double net I(k, n) = rsumS σ ω k n of its Riemann sums (grid 1/k, approximation index n) instead of a
  single Cauchy sequence v : CR. A single v would have to be chosen along the grids (one grid for each tolerance and
  one approximation index for each grid), which needs countable choice; the net needs no choice, and two integrals
  are compared through their nets.
    CNet              a double net of Gaussian rationals (k, n)
    intNet σ ω        the Riemann net of ω over σ
    zeroNet           the zero net
    NetCauchy I       I(k, .) is Cauchy for every k > 0, and the limits along k are Cauchy
    NetEq I J         lim I = lim J: for every e > 0 the k-th rows are e-close from some grid on
    netComb cs Is     the net of Σ cᵢ Iᵢ
  Definitions only. Lean 4 core plus stmt/hodgef/Simplex.
-/
import W2.stmt.hodgef.Simplex

namespace Open.HodgeF
open LibRat Open.RQ

/-- A double net of Gaussian rationals: grid k, approximation index n. -/
abbrev CNet := Nat → Nat → GQ

/-- The Riemann net of ω over σ: I(k, n) = rsumS σ ω k n. -/
def intNet (σ : SSimplex) (ω : Form) : CNet := fun k n => rsumS σ ω k n

/-- The zero net. -/
def zeroNet : CNet := fun _ _ => gzero

/-- The net has a limit: every row with k > 0 is a Cauchy complex number, and the rows are Cauchy along k. -/
def NetCauchy (I : CNet) : Prop :=
  (∀ k, 0 < k → CauchyC (I k)) ∧
  ∀ e, PosQ e → ∃ K0, 0 < K0 ∧ ∀ k1 k2, K0 ≤ k1 → K0 ≤ k2 → DistC (I k1) (I k2) e

/-- lim I = lim J: for every e > 0, from some grid on the rows of I and J are e-close. -/
def NetEq (I J : CNet) : Prop := ∀ e, PosQ e → ∃ K0, ∀ k, K0 ≤ k → DistC (I k) (J k) e

/-- The net of Σᵢ cᵢ Iᵢ (coefficients and nets read by position). -/
def netComb (cs : List GQ) (Is : List CNet) : CNet := fun k n =>
  (List.range cs.length).foldl (fun s i => gadd s (gmul (nthD cs i gzero) (nthD Is i zeroNet k n))) gzero

end Open.HodgeF

#print axioms Open.HodgeF.intNet
#print axioms Open.HodgeF.NetCauchy
#print axioms Open.HodgeF.NetEq
#print axioms Open.HodgeF.netComb
