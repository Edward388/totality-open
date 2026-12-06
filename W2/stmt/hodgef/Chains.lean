/-
  stmt/hodgef/Chains.lean — layer H2 (combinatorial part) of the full Hodge statement: finite simplicial complexes,
  rational simplicial chains, the boundary map, cycles and homologous chains.
    Complex K      a list of simplices, each a strictly increasing list of vertices, closed under faces
    Chain          a finite list of (simplex, rational coefficient); coefficients of equal simplices add
    bd             ∂[v₀ … v_d] = Σᵢ (−1)ⁱ [v₀ … v̂ᵢ … v_d]
    IsCycle K d γ  γ is a d-chain of K with ∂γ = 0
    Homologous     γ − γ′ = ∂β for some (d + 1)-chain β of K
  With a triangulation |K| ≅ X(ℂ) (layer H2, geometric part) these compute H_d(X(ℂ), ℚ).
  Definitions only. Lean 4 core plus stmt/bsdf/RealQ.
-/
import W2.stmt.bsdf.RealQ

namespace Open.HodgeF
open LibRat Open.RQ

/-- A simplex: its vertices in increasing order. -/
abbrev Simp := List Nat

/-- Strictly increasing. -/
def Incr : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a < b ∧ Incr (b :: l)

/-- A finite simplicial complex: simplices strictly increasing, closed under taking faces. -/
def IsComplex (K : List Simp) : Prop :=
  (∀ s, s ∈ K → s ≠ [] ∧ Incr s) ∧
  ∀ s, s ∈ K → ∀ i, i < s.length → 2 ≤ s.length → eraseAt s i ∈ K

/-- A rational chain. -/
abbrev Chain := List (Simp × Q)

/-- The coefficient of s in γ. -/
def coeffOf (γ : Chain) (s : Simp) : Q := γ.foldl (fun a e => if e.1 = s then addQ a e.2 else a) zeroQ

/-- ∂γ: each simplex [v₀ … v_d] with coefficient c gives (−1)ⁱ c on the i-th face. -/
def bd (γ : Chain) : Chain :=
  γ.foldl (fun acc e =>
    acc ++ (List.range e.1.length).map (fun i => (eraseAt e.1 i, if i % 2 = 0 then e.2 else negQ e.2))) []

/-- γ − γ′. -/
def chainSub (γ γ' : Chain) : Chain := γ ++ γ'.map (fun e => (e.1, negQ e.2))

/-- Two chains are equal as functions on simplices. -/
def ChainEq (γ γ' : Chain) : Prop := ∀ s, coeffOf γ s = coeffOf γ' s

/-- γ is a chain of K made of d-simplices. -/
def ChainOf (K : List Simp) (d : Nat) (γ : Chain) : Prop := ∀ e, e ∈ γ → e.1 ∈ K ∧ e.1.length = d + 1

/-- γ is a d-cycle of K. -/
def IsCycle (K : List Simp) (d : Nat) (γ : Chain) : Prop := ChainOf K d γ ∧ ChainEq (bd γ) []

/-- γ and γ′ are homologous in K. -/
def Homologous (K : List Simp) (d : Nat) (γ γ' : Chain) : Prop :=
  ∃ β : Chain, ChainOf K (d + 1) β ∧ ChainEq (chainSub γ γ') (bd β)

end Open.HodgeF

#print axioms Open.HodgeF.IsCycle
#print axioms Open.HodgeF.Homologous
