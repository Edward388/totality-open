/-
  stmt/hodgef/Alg.lean — layer H5 of the full Hodge statement: classes of algebraic cycles.
  An algebraic subvariety Z ⊂ X of pure dimension m is cut out by more homogeneous equations (those of X among them);
  it is given with a C¹ triangulation (one exists for every algebraic set) whose top simplices have real dimension 2m
  and contain every simplex. Its fundamental class is the cycle Σ ε_s s over the top simplices, ε_s = ±1 the complex
  orientation: ε_s · Re(u_m ∫_{σ_s} V_m) > 0, where
      V_m = Σ_{|I| = |J| = m} det(h_{IJ}) dz_I ∧ dz̄_J,   h_{jk}(z) = (|z|² δ_{jk} − z̄_j z_k)/|z|⁴,
  u_m = iᵐ (−1)^{m(m−1)/2}, so that u_m V_m = ω_FS^m/(m! 2^{−m}) restricts to a positive multiple of the volume form
  on the smooth part of Z (ω_FS the Fubini–Study form).
    AlgCycle N eqs m Z   Z is such a triangulated subvariety of X with its orientation signs
    AlgInt Z ω v         v = ∫_{[Z]} ω = Σ ε_s ∫_{σ_s} ω
  Definitions only. Lean 4 core plus stmt/hodgef/Hdg.
-/
import W1.stmt.hodgef.Hdg

namespace Open.HodgeF
open LibRat Open.RQ

/-- The increasing index lists of length m below b. -/
def subsets : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | m + 1, b + 1 => subsets (m + 1) b ++ (subsets m b).map (fun l => l ++ [b])

/-- h_{jk}(z) = (|z|² δ_{jk} − z̄_j z_k)/|z|⁴. -/
def hFS (z : List GQ) (j k : Nat) : GQ :=
  let r := sumQL (z.map gnorm2)
  let a := gsub (if j = k then (r, zeroQ) else gzero) (gmul (gconj (nthD z j gzero)) (nthD z k gzero))
  gmul a (invQ (mulQ r r), zeroQ)

/-- V_m = Σ det(h_{IJ}) dz_I ∧ dz̄_J on ℂᴺ⁺¹. -/
def volForm (N m : Nat) : Form :=
  (subsets m (N + 1)).foldl (fun acc I => acc ++ (subsets m (N + 1)).map (fun J =>
    ({ coef := fun z => gdet m (I.map (fun j => J.map (fun k => hFS z j k))), I := I, J := J } : FTerm))) []

/-- u_m = iᵐ (−1)^{m(m−1)/2}. -/
def uM (m : Nat) : GQ := let s := gpow (zeroQ, oneQ) m; if (m * (m - 1) / 2) % 2 = 0 then s else gneg s

/-- An oriented, triangulated algebraic subvariety: its equations, triangulation, top simplices with signs. -/
structure ZData where
  eqsZ : List CPoly
  TZ : Triang
  top : List (Simp × Bool)

/-- Z is a subvariety of X of pure dimension m with the complex orientation on its top simplices. -/
def AlgCycle (N : Nat) (eqs : List CPoly) (m : Nat) (Z : ZData) : Prop :=
  (∀ f, f ∈ eqs → f ∈ Z.eqsZ) ∧ (∀ f, f ∈ Z.eqsZ → (∀ c, c ∈ f → CauchyC c.1) ∧ ∃ d, HomogC f d) ∧
  IsTriang N Z.eqsZ Z.TZ ∧
  -- the top simplices are exactly the simplices of dimension 2m, and every simplex lies in one
  (∀ e, e ∈ Z.top → e.1 ∈ Z.TZ.K ∧ e.1.length = 2 * m + 1) ∧
  (∀ s, s ∈ Z.TZ.K → s.length = 2 * m + 1 → ∃ b, (s, b) ∈ Z.top) ∧
  (∀ s, s ∈ Z.TZ.K → ∃ e, e ∈ Z.top ∧ ∀ v, v ∈ s → v ∈ e.1) ∧
  -- orientation: ε_s Re(u_m ∫_{σ_s} V_m) > 0
  (∀ e, e ∈ Z.top → ∀ v, IntSimplex (Z.TZ.sig e.1) (volForm N m) v →
    ∃ c, PosQ c ∧ ∃ K, ∀ n, K ≤ n →
      leQ c (let w := (gmul (uM m) (v n)).1; if e.2 then w else negQ w)) ∧
  -- the signed top simplices form a cycle
  IsCycle Z.TZ.K (2 * m) (Z.top.map (fun e => (e.1, if e.2 then oneQ else negQ oneQ)))

/-- v = ∫_{[Z]} ω. -/
def AlgInt (Z : ZData) (ω : Form) (v : CR) : Prop :=
  ChainInt Z.TZ (Z.top.map (fun e => (e.1, if e.2 then oneQ else negQ oneQ))) ω v

end Open.HodgeF

#print axioms Open.HodgeF.AlgCycle
#print axioms Open.HodgeF.AlgInt
