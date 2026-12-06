/-
  lang/Pairing — T43, cycle 55: the involution pairing lemma on 𝔽_p.

  σ an involution of ℤ/p (σ σ x = x), F : ℤ/p → ℤ with F(σ x) = F(x). Order the residues by their values. Then
    lt_split     1 = [σx = x] + [x < σx] + [σx < x]
    pairing      Σ_x F(x) = Σ_x [σx = x] F(x) + 2 Σ_x [x < σx] F(x)
  So Σ F ≡ Σ over the fixed points (mod 2) — the tool for the parity / mod-8 counts of points on curves (orbits of the
  automorphisms x ↦ −x, x ↦ x⁻¹ of y² = x³ − x), toward the sign a_p = ψ(π) + ψ(π̄).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.ConicSum

namespace Pairing

open FTAChain ZMod YMChain FiniteRecChain

variable (J : Nat)

abbrev Z := LibInt.intR

def ltI (x y : Zp (J + 1)) : Int := if x.val < y.val then 1 else 0
def eqI (x y : Zp (J + 1)) : Int := if x = y then 1 else 0

theorem lt_split (x y : Zp (J + 1)) : eqI J y x + ltI J x y + ltI J y x = 1 := by
  unfold eqI ltI
  by_cases h : y = x
  · rw [ite_pos' _ _ h, h, ite_neg' _ _ (Nat.lt_irrefl _)]; rfl
  · rw [ite_neg' _ _ h]
    cases Nat.lt_or_ge x.val y.val with
    | inl hl => rw [ite_pos' _ _ hl, ite_neg' _ _ (Nat.not_lt_of_le (Nat.le_of_lt hl))]; rfl
    | inr hg =>
      have hl : y.val < x.val := Nat.lt_of_le_of_ne hg (fun e => h (Subtype.ext e))
      rw [ite_neg' _ _ (Nat.not_lt_of_le hg), ite_pos' _ _ hl]; rfl

/-- **Pairing.** -/
theorem pairing (σ : Zp (J + 1) → Zp (J + 1)) (hσ : ∀ x, σ (σ x) = x) (F : Zp (J + 1) → Int)
    (hF : ∀ x, F (σ x) = F x) (l : List (Zp (J + 1))) (hl : Complete Z l) :
    sumK Z F l = sumK Z (fun x => eqI J (σ x) x * F x) l + 2 * sumK Z (fun x => ltI J x (σ x) * F x) l := by
  have pt : ∀ x, F x = Z.add (Z.add (eqI J (σ x) x * F x) (ltI J x (σ x) * F x)) (ltI J (σ x) x * F x) := fun x => by
    have := lt_split J x (σ x)
    show F x = eqI J (σ x) x * F x + ltI J x (σ x) * F x + ltI J (σ x) x * F x
    calc F x = (eqI J (σ x) x + ltI J x (σ x) + ltI J (σ x) x) * F x := by rw [this]; lib_int
      _ = _ := by lib_int
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add]
  -- Σ [σx < x] F(x) = Σ [x < σx] F(x) by reindexing with σ
  have hr := reindex Z l hl σ σ hσ hσ (fun x => ltI J x (σ x) * F x)
  have e : sumK Z (fun x => ltI J (σ x) x * F x) l = sumK Z (fun x => ltI J x (σ x) * F x) l := by
    rw [← hr]
    exact sumK_ext Z _ _ (fun x => by show _ = ltI J (σ x) (σ (σ x)) * F (σ x); rw [hσ, hF]) _
  rw [e]
  show sumK Z _ l + sumK Z _ l + sumK Z _ l = _
  lib_int

end Pairing

#print axioms Pairing.lt_split
#print axioms Pairing.pairing
