/-
  lang/Quat11X — T51 / G4 (b2), step (E1a-2b): **the character Φ(α + βj) = χ(α)χ(β) on the class Λ₁ = (1 + j)Λ**,
  with χ = Chi11.w11 the cubic character of (O/2)^× ≅ 𝔽₄^× (values 0, 1, ζ, ζ² in ℤ[ζ₃]), O = ℤ[θ], θ = (1 + √−11)/2.
    conj3, w11_cj   χ(ᾱ) = conj χ(α)  (the Frobenius of 𝔽₄ is complex conjugation on μ₃)
    key             the sign table: on α + β̄ ≡ 0 (mod 2), χ(α)χ(β) = 1 or both χ vanish
    cls1            the same, stated on the parities of α + β̄
    jm_phi          for x = (1 + j)(γ + δj) (Quat11J.jm): Φ(x) = 1, or α ≡ β ≡ 0 (mod 2)
    keyW, keyW2     on β ≡ θᾱ, θ²ᾱ (mod 2): Φ = ζ, ζ², or both even
    cover           N α + N β even ⇒ (α, β) lies in one of the three classes
    swapW           (α, β) ↦ (ᾱ, β̄) maps the class θᾱ onto the class θ²ᾱ (so the two counts agree)
  So on Λ₁ the weight Φ is the indicator of the odd vectors; with Quat11J this turns the Λ₁ part of
  4 a_η(n) = Σ_(N x = 2n) Φ(x) (measured, data/t51/e1a_test.py) into a count of norm-n vectors of Λ.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Chi11
import W1.lang.Quat11J
import W1.lib.IntRing

namespace Quat11X

open All27w (sg)
open Chi11 (w11 tbl mne sg_pm)
open Euc11 (cj)

/-- complex conjugation on ℤ[ζ₃]: a + bζ ↦ a + bζ² = (a − b) − bζ. -/
def conj3 (p : Int × Int) : Int × Int := (p.1 - p.2, -p.2)

theorem tbl_cj (u v : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) : tbl (u * v) v = conj3 (tbl u v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rfl

/-- **χ(ᾱ) = conj χ(α).** -/
theorem w11_cj (z : Int × Int) : w11 (cj z) = conj3 (w11 z) := by
  have e1 : sg (cj z).1 = sg z.1 * sg z.2 := Theta11A.sg_add z.1 z.2
  have e2 : sg (cj z).2 = sg z.2 := Sel11B.sg_neg z.2
  rw [Chi11.w11_eq _ _ _ e1 e2]
  exact tbl_cj _ _ (sg_pm z.1) (sg_pm z.2)

/-- **the sign table on α + β̄ ≡ 0 (mod 2).** -/
theorem key (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : u * (s * t) = 1) (h2 : v * t = 1) :
    (Cyclo3.cyc3 LibInt.intR).mul (tbl u v) (tbl s t) = (1, 0) ∨ (tbl u v = (0, 0) ∧ tbl s t = (0, 0)) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd h1 mne
    | exact absurd h2 mne

/-- **on Λ₁ (α + β̄ ≡ 0 mod 2): Φ = 1 or α, β both even.** -/
theorem cls1 (a b : Int × Int) (h1 : sg (a.1 + (b.1 + b.2)) = 1) (h2 : sg (a.2 + -b.2) = 1) :
    (Cyclo3.cyc3 LibInt.intR).mul (w11 a) (w11 b) = (1, 0) ∨ (w11 a = (0, 0) ∧ w11 b = (0, 0)) := by
  rw [Theta11A.sg_add, Theta11A.sg_add] at h1
  rw [Theta11A.sg_add, Sel11B.sg_neg] at h2
  exact key _ _ _ _ (sg_pm a.1) (sg_pm a.2) (sg_pm b.1) (sg_pm b.2) h1 h2

theorem sg_two (x : Int) : sg (2 * x) = 1 := by
  rw [show 2 * x = 0 + 2 * x by lib_int, All27w.sg_even]
  rfl

/-- **Φ on (1 + j)Λ.** -/
theorem jm_phi (g d : Int × Int) :
    (Cyclo3.cyc3 LibInt.intR).mul (w11 (Quat11J.jm g d).1) (w11 (Quat11J.jm g d).2) = (1, 0) ∨
      (w11 (Quat11J.jm g d).1 = (0, 0) ∧ w11 (Quat11J.jm g d).2 = (0, 0)) := by
  have f := Quat11J.jm_fst g d
  have e1 : (Quat11J.jm g d).1.1 + ((Quat11J.jm g d).2.1 + (Quat11J.jm g d).2.2) = 2 * g.1 := congrArg Prod.fst f
  have e2 : (Quat11J.jm g d).1.2 + -(Quat11J.jm g d).2.2 = 2 * g.2 := congrArg Prod.snd f
  exact cls1 _ _ (by rw [e1]; exact sg_two g.1) (by rw [e2]; exact sg_two g.2)

/-- **the sign table on β ≡ θ·ᾱ (mod 2)**: Φ = ζ or both even. -/
theorem keyW (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : s * v = 1) (h2 : t * u = 1) :
    (Cyclo3.cyc3 LibInt.intR).mul (tbl u v) (tbl s t) = (0, 1) ∨ (tbl u v = (0, 0) ∧ tbl s t = (0, 0)) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd h1 mne
    | exact absurd h2 mne

/-- **the sign table on β ≡ θ²·ᾱ (mod 2)**: Φ = ζ² or both even. -/
theorem keyW2 (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : s * u = 1) (h2 : t * (u * v) = 1) :
    (Cyclo3.cyc3 LibInt.intR).mul (tbl u v) (tbl s t) = (-1, -1) ∨ (tbl u v = (0, 0) ∧ tbl s t = (0, 0)) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd h1 mne
    | exact absurd h2 mne

/-- **covering**: if α, β are both odd or both even (N α + N β even), (α, β) lies in one of the three classes
    β ≡ ᾱ, θᾱ, θ²ᾱ (mod 2), written on the signs (sg a₁, sg a₂, sg b₁, sg b₂). -/
theorem cover (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hp : (u = 1 ∧ v = 1) ↔ (s = 1 ∧ t = 1)) :
    (u * (s * t) = 1 ∧ v * t = 1) ∨ (s * v = 1 ∧ t * u = 1) ∨ (s * u = 1 ∧ t * (u * v) = 1) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | exact absurd (hp.1 ⟨rfl, rfl⟩).1 mne
    | exact absurd (hp.1 ⟨rfl, rfl⟩).2 mne
    | exact absurd (hp.2 ⟨rfl, rfl⟩).1 mne
    | exact absurd (hp.2 ⟨rfl, rfl⟩).2 mne

/-- **conjugation (α, β) ↦ (ᾱ, β̄) maps the class θᾱ to the class θ²ᾱ** (signs of ᾱ are (sg a₁ · sg a₂, sg a₂)). -/
theorem swapW (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : s * v = 1) (h2 : t * u = 1) : (s * t) * (u * v) = 1 ∧ t * ((u * v) * v) = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd h1 mne
    | exact absurd h2 mne

end Quat11X

#print axioms Quat11X.conj3
#print axioms Quat11X.tbl_cj
#print axioms Quat11X.w11_cj
#print axioms Quat11X.key
#print axioms Quat11X.cls1
#print axioms Quat11X.sg_two
#print axioms Quat11X.jm_phi
#print axioms Quat11X.keyW
#print axioms Quat11X.keyW2
#print axioms Quat11X.cover
#print axioms Quat11X.swapW
