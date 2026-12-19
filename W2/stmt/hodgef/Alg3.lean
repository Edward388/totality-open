/-
  stmt/hodgef/Alg3.lean — classes of algebraic cycles with integrals as Riemann nets (stmt/hodgef/Net).
  As stmt/hodgef/Alg (AlgCycle, AlgInt), with the orientation condition ε_s Re(u_m ∫_{σ_s} V_m) > 0 read on the
  Riemann net of V_m over σ_s (from some grid on, and for each such grid from some approximation index on, the
  signed real part is at least a fixed c > 0) instead of on every value v assumed to exist.
    AlgCycle3 N eqs m Z   Z is a triangulated subvariety of X of pure dimension m with its orientation signs
    algNet Z ω            the net of ∫_{[Z]} ω = Σ ε_s ∫_{σ_s} ω
  Definitions only. Lean 4 core plus stmt/hodgef/Alg, stmt/hodgef/Hdg3.
-/
import W2.stmt.hodgef.Alg
import W2.stmt.hodgef.Hdg3

namespace Open.HodgeF
open LibRat Open.RQ

/-- Z is a subvariety of X of pure dimension m with the complex orientation on its top simplices (nets). -/
def AlgCycle3 (N : Nat) (eqs : List CPoly) (m : Nat) (Z : ZData) : Prop :=
  (∀ f, f ∈ eqs → f ∈ Z.eqsZ) ∧ (∀ f, f ∈ Z.eqsZ → (∀ c, c ∈ f → CauchyC c.1) ∧ ∃ d, HomogC f d) ∧
  IsTriang N Z.eqsZ Z.TZ ∧
  -- the top simplices are exactly the simplices of dimension 2m, and every simplex lies in one
  (∀ e, e ∈ Z.top → e.1 ∈ Z.TZ.K ∧ e.1.length = 2 * m + 1) ∧
  (∀ s, s ∈ Z.TZ.K → s.length = 2 * m + 1 → ∃ b, (s, b) ∈ Z.top) ∧
  (∀ s, s ∈ Z.TZ.K → ∃ e, e ∈ Z.top ∧ ∀ v, v ∈ s → v ∈ e.1) ∧
  -- orientation: ε_s Re(u_m ∫_{σ_s} V_m) > 0, read on the Riemann net
  (∀ e, e ∈ Z.top → ∃ c, PosQ c ∧ ∃ K0, ∀ k, K0 ≤ k → ∃ K, ∀ n, K ≤ n →
      leQ c (let w := (gmul (uM m) (intNet (Z.TZ.sig e.1) (volForm N m) k n)).1; if e.2 then w else negQ w)) ∧
  -- the signed top simplices form a cycle
  IsCycle Z.TZ.K (2 * m) (Z.top.map (fun e => (e.1, if e.2 then oneQ else negQ oneQ)))

/-- The net of ∫_{[Z]} ω. -/
def algNet (Z : ZData) (ω : Form) : CNet :=
  chainNet Z.TZ (Z.top.map (fun e => (e.1, if e.2 then oneQ else negQ oneQ))) ω

end Open.HodgeF

#print axioms Open.HodgeF.AlgCycle3
#print axioms Open.HodgeF.algNet
