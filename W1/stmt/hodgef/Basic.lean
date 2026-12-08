/-
  stmt/hodgef/Basic.lean — layer H4 (part 1) of the full Hodge statement: forms on ℙᴺ as basic forms on the cone.
  A form ω = Σ f_{I,J} dz_I ∧ dz̄_J on ℂᴺ⁺¹ ∖ 0 is the pullback of a form on ℙᴺ exactly when
    (homogeneity)  f_{I,J}(λz) = λ^{−|I|} λ̄^{−|J|} f_{I,J}(z) for λ ∈ ℂ^×  (ω is invariant under z ↦ λz), and
    (horizontal)   ι_E ω = 0 and ι_Ē ω = 0 for the Euler fields E = Σ zⱼ ∂/∂zⱼ, Ē = Σ z̄ⱼ ∂/∂z̄ⱼ.
  Then ∫_σ ω over a lift σ of a simplex in ℙᴺ does not depend on the lift. Forms are written canonically
  (I, J strictly increasing, each pair (I, J) at most once); both conditions are stated at rational points
  (the coefficients are continuous).
    ι_E (dz_I ∧ dz̄_J) = Σ_a (−1)^a z_{I_a} dz_{I∖I_a} ∧ dz̄_J,   ι_Ē (dz_I ∧ dz̄_J) = Σ_c (−1)^{|I|+c} z̄_{J_c} dz_I ∧ dz̄_{J∖J_c}
  Definitions only. Lean 4 core plus stmt/hodgef/Simplex.
-/
import W1.stmt.hodgef.Simplex

namespace Open.HodgeF
open LibRat Open.RQ

/-- 1/a for a nonzero Gaussian rational. -/
def ginv (a : GQ) : GQ := let r := invQ (gnorm2 a); (mulQ a.1 r, negQ (mulQ a.2 r))

/-- Strictly increasing index list. -/
def IncrN : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a < b ∧ IncrN (b :: l)

/-- Canonical: indices increasing and below N + 1, each (I, J) at most once. -/
def Canonical (N : Nat) (ω : Form) : Prop :=
  (∀ τ, τ ∈ ω → IncrN τ.I ∧ IncrN τ.J ∧ (∀ i, i ∈ τ.I → i ≤ N) ∧ (∀ j, j ∈ τ.J → j ≤ N)) ∧
  ω.Pairwise (fun a b => ¬ (a.I = b.I ∧ a.J = b.J))

/-- The coefficient of dz_I ∧ dz̄_J in ω (zero if absent). -/
def coefAt (ω : Form) (I J : List Nat) (z : List GQ) : GQ :=
  ω.foldl (fun s τ => if τ.I = I ∧ τ.J = J then gadd s (τ.coef z) else s) gzero

/-- Insert j into the increasing list I; returns the position, or none if j ∈ I. -/
def insertPos : List Nat → Nat → Option (Nat × List Nat)
  | [], j => some (0, [j])
  | a :: l, j =>
    if j < a then some (0, j :: a :: l)
    else if j = a then none
    else match insertPos l j with
      | none => none
      | some (p, l') => some (p + 1, a :: l')

def gscale (z : List GQ) (lam : GQ) : List GQ := z.map (gmul lam)

/-- Homogeneity of every coefficient. -/
def Homogeneous (N : Nat) (ω : Form) : Prop :=
  ∀ τ, τ ∈ ω → ∀ z : List GQ, ∀ l : GQ, z.length = N + 1 → l ≠ gzero →
    τ.coef (gscale z l) = gmul (gmul (gpow (ginv l) τ.I.length) (gpow (gconj (ginv l)) τ.J.length)) (τ.coef z)

/-- ι_E ω = 0: for all I′, J the coefficient Σ_j ± z_j f_{I′ ∪ j, J} vanishes. -/
def HorizE (N : Nat) (ω : Form) : Prop :=
  ∀ (I' J : List Nat) (z : List GQ), z.length = N + 1 →
    (List.range (N + 1)).foldl (fun s j =>
      match insertPos I' j with
      | none => s
      | some (a, I) =>
        let t := gmul (nthD z j gzero) (coefAt ω I J z)
        gadd s (if a % 2 = 0 then t else gneg t)) gzero = gzero

/-- ι_Ē ω = 0: for all I, J′ the coefficient Σ_j ± z̄_j f_{I, J′ ∪ j} vanishes. -/
def HorizEb (N : Nat) (ω : Form) : Prop :=
  ∀ (I J' : List Nat) (z : List GQ), z.length = N + 1 →
    (List.range (N + 1)).foldl (fun s j =>
      match insertPos J' j with
      | none => s
      | some (c, J) =>
        let t := gmul (gconj (nthD z j gzero)) (coefAt ω I J z)
        gadd s (if (I.length + c) % 2 = 0 then t else gneg t)) gzero = gzero

/-- ω is (the pullback of) a continuous form on ℙᴺ. -/
def BasicForm (N : Nat) (ω : Form) : Prop :=
  Canonical N ω ∧ ContCoef N ω ∧ Homogeneous N ω ∧ HorizE N ω ∧ HorizEb N ω

end Open.HodgeF

#print axioms Open.HodgeF.BasicForm
