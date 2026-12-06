/-
  lang/Quat11J — T51 / G4 (b2), step (E1a-2a): **multiplication by 1 + j in the quaternion lattice Λ = O + O j**,
  O = ℤ[θ], θ = (1 + √−11)/2, inside the quaternion algebra (−11, −1)_ℚ (j² = −1, j α = ᾱ j).
  An element α + β j is the pair (α, β); its norm is N α + N β (Euc11.en). Then
    (1 + j)(γ + δ j) = (γ − δ̄) + (δ + γ̄) j                                   (jm)
  doubles the norm and is a bijection from Λ onto Λ₁ = {(α, β) : α + β̄ ≡ 0 (mod 2)} (then also β − ᾱ ≡ 0):
    jm_norm   N(jm γ δ).1 + N(jm γ δ).2 = 2 (N γ + N δ)
    jm_fst    (jm γ δ).1 + conj (jm γ δ).2 = 2 γ
    jm_snd    (jm γ δ).2 − conj (jm γ δ).1 = 2 δ
    jm_inv    α + β̄ = 2γ, β − ᾱ = 2δ  ⇒  jm γ δ = (α, β)
    jm_inj    jm γ δ = jm γ' δ'  ⇒  γ = γ', δ = δ'
  Measured (data/t51/e1a_test.py): 4 a_η(n) = r_Λ(n) − r_(Λ_ω)(2n), η(z)²η(11z)² = Σ a_η(n) qⁿ; this file is the Λ₁ half.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Euc11
import W1.lib.IntRing

namespace Quat11J

open Euc11 (en cj)

/-- coordinatewise sum and difference in O = ℤ². -/
def pa (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def ps (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)
def tw (z : Int × Int) : Int × Int := (2 * z.1, 2 * z.2)

/-- (1 + j)(γ + δ j) = (γ − δ̄) + (δ + γ̄) j. -/
def jm (g d : Int × Int) : (Int × Int) × (Int × Int) := (ps g (cj d), pa d (cj g))

theorem two_cancel (x y : Int) (h : 2 * x = 2 * y) : x = y := by
  have h2 : 2 * (x + -y) = 0 := by
    calc 2 * (x + -y) = 2 * x + -(2 * y) := by lib_int
      _ = 2 * y + -(2 * y) := by rw [h]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ h2 with
  | inl e => exact absurd e (fun e' => Nat.noConfusion (Int.ofNat.inj e'))
  | inr e => calc x = (x + -y) + y := by lib_int
      _ = y := by rw [e]; exact LibInt.intR.zero_add y

theorem pair_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by rw [h1, h2]

/-- **the norm doubles.** -/
theorem jm_norm (g d : Int × Int) : en (jm g d).1 + en (jm g d).2 = 2 * (en g + en d) := by
  show (g.1 - (d.1 + d.2)) * (g.1 - (d.1 + d.2)) + (g.1 - (d.1 + d.2)) * (g.2 - -d.2) + 3 * ((g.2 - -d.2) * (g.2 - -d.2))
      + ((d.1 + (g.1 + g.2)) * (d.1 + (g.1 + g.2)) + (d.1 + (g.1 + g.2)) * (d.2 + -g.2) + 3 * ((d.2 + -g.2) * (d.2 + -g.2)))
      = 2 * ((g.1 * g.1 + g.1 * g.2 + 3 * (g.2 * g.2)) + (d.1 * d.1 + d.1 * d.2 + 3 * (d.2 * d.2)))
  lib_int

/-- **α + β̄ = 2γ** on the image. -/
theorem jm_fst (g d : Int × Int) : pa (jm g d).1 (cj (jm g d).2) = tw g := by
  show ((g.1 - (d.1 + d.2)) + ((d.1 + (g.1 + g.2)) + (d.2 + -g.2)), (g.2 - -d.2) + -(d.2 + -g.2)) = (2 * g.1, 2 * g.2)
  exact pair_eq (by lib_int) (by lib_int)

/-- **β − ᾱ = 2δ** on the image. -/
theorem jm_snd (g d : Int × Int) : ps (jm g d).2 (cj (jm g d).1) = tw d := by
  show ((d.1 + (g.1 + g.2)) - ((g.1 - (d.1 + d.2)) + (g.2 - -d.2)), (d.2 + -g.2) - -(g.2 - -d.2)) = (2 * d.1, 2 * d.2)
  exact pair_eq (by lib_int) (by lib_int)

/-- **inverse**: an element of Λ₁ is (1 + j) times the halves. -/
theorem jm_inv (a b g d : Int × Int) (h1 : pa a (cj b) = tw g) (h2 : ps b (cj a) = tw d) : jm g d = (a, b) := by
  have e1 : a.1 + (b.1 + b.2) = 2 * g.1 := congrArg Prod.fst h1
  have e2 : a.2 + -b.2 = 2 * g.2 := congrArg Prod.snd h1
  have e3 : b.1 - (a.1 + a.2) = 2 * d.1 := congrArg Prod.fst h2
  have e4 : b.2 - -a.2 = 2 * d.2 := congrArg Prod.snd h2
  show ((g.1 - (d.1 + d.2), g.2 - -d.2), (d.1 + (g.1 + g.2), d.2 + -g.2)) = (a, b)
  have f1 : g.1 - (d.1 + d.2) = a.1 := two_cancel _ _ (calc
    2 * (g.1 - (d.1 + d.2)) = 2 * g.1 - (2 * d.1 + 2 * d.2) := by lib_int
    _ = (a.1 + (b.1 + b.2)) - ((b.1 - (a.1 + a.2)) + (b.2 - -a.2)) := by rw [← e1, ← e3, ← e4]
    _ = 2 * a.1 := by lib_int)
  have f2 : g.2 - -d.2 = a.2 := two_cancel _ _ (calc
    2 * (g.2 - -d.2) = 2 * g.2 + 2 * d.2 := by lib_int
    _ = (a.2 + -b.2) + (b.2 - -a.2) := by rw [← e2, ← e4]
    _ = 2 * a.2 := by lib_int)
  have f3 : d.1 + (g.1 + g.2) = b.1 := two_cancel _ _ (calc
    2 * (d.1 + (g.1 + g.2)) = 2 * d.1 + (2 * g.1 + 2 * g.2) := by lib_int
    _ = (b.1 - (a.1 + a.2)) + ((a.1 + (b.1 + b.2)) + (a.2 + -b.2)) := by rw [← e1, ← e2, ← e3]
    _ = 2 * b.1 := by lib_int)
  have f4 : d.2 + -g.2 = b.2 := two_cancel _ _ (calc
    2 * (d.2 + -g.2) = 2 * d.2 + -(2 * g.2) := by lib_int
    _ = (b.2 - -a.2) + -(a.2 + -b.2) := by rw [← e2, ← e4]
    _ = 2 * b.2 := by lib_int)
  rw [f1, f2, f3, f4]

theorem tw_inj (g g' : Int × Int) (h : tw g = tw g') : g = g' := by
  have e1 : 2 * g.1 = 2 * g'.1 := congrArg Prod.fst h
  have e2 : 2 * g.2 = 2 * g'.2 := congrArg Prod.snd h
  show (g.1, g.2) = (g'.1, g'.2)
  rw [two_cancel _ _ e1, two_cancel _ _ e2]

/-- **injective.** -/
theorem jm_inj (g d g' d' : Int × Int) (h : jm g d = jm g' d') : g = g' ∧ d = d' := by
  have h1 : tw g = tw g' := by rw [← jm_fst g d, ← jm_fst g' d', h]
  have h2 : tw d = tw d' := by rw [← jm_snd g d, ← jm_snd g' d', h]
  exact ⟨tw_inj _ _ h1, tw_inj _ _ h2⟩

end Quat11J

#print axioms Quat11J.two_cancel
#print axioms Quat11J.pair_eq
#print axioms Quat11J.jm_norm
#print axioms Quat11J.jm_fst
#print axioms Quat11J.jm_snd
#print axioms Quat11J.jm_inv
#print axioms Quat11J.tw_inj
#print axioms Quat11J.jm_inj
