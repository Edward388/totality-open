/-
  lang/FinPairing — T43, cycle 73: the involution pairing lemma over any finite field, ordered by an injective key.

  key : R → ℕ injective (for 𝔽_{p²}: key(a, b) = a·p + b). Then for an involution σ and σ-invariant F:
    Σ_x F(x) = Σ_x [σx = x] F(x) + 2 Σ_x [key x < key σx] F(x).
  Port of lang/Pairing to FinField.FF.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.FinClass

namespace FinPairing

open YMChain FiniteRecChain FinField

abbrev Z := LibInt.intR

variable {R : Type} [DecidableEq R] (key : R → Nat)

def ltI (x y : R) : Int := if key x < key y then 1 else 0
def eqI (x y : R) : Int := if x = y then 1 else 0

theorem lt_split (hkey : ∀ x y, key x = key y → x = y) (x y : R) : eqI y x + ltI key x y + ltI key y x = 1 := by
  unfold eqI ltI
  by_cases h : y = x
  · rw [ite_pos' _ _ h, h, ite_neg' _ _ (Nat.lt_irrefl _)]; rfl
  · rw [ite_neg' _ _ h]
    cases Nat.lt_or_ge (key x) (key y) with
    | inl hl => rw [ite_pos' _ _ hl, ite_neg' _ _ (Nat.not_lt_of_le (Nat.le_of_lt hl))]; rfl
    | inr hg =>
      have hl : key y < key x := Nat.lt_of_le_of_ne hg (fun e => h (hkey _ _ e))
      rw [ite_neg' _ _ (Nat.not_lt_of_le hg), ite_pos' _ _ hl]; rfl

theorem pairing (hkey : ∀ x y, key x = key y → x = y) (σ : R → R) (hσ : ∀ x, σ (σ x) = x) (F : R → Int) (hF : ∀ x, F (σ x) = F x)
    (l : List R) (hl : Complete Z l) :
    sumK Z F l = sumK Z (fun x => eqI (σ x) x * F x) l + 2 * sumK Z (fun x => ltI key x (σ x) * F x) l := by
  have pt : ∀ x, F x = Z.add (Z.add (eqI (σ x) x * F x) (ltI key x (σ x) * F x)) (ltI key (σ x) x * F x) := fun x => by
    have := lt_split key hkey x (σ x)
    show F x = eqI (σ x) x * F x + ltI key x (σ x) * F x + ltI key (σ x) x * F x
    calc F x = (eqI (σ x) x + ltI key x (σ x) + ltI key (σ x) x) * F x := by rw [this]; lib_int
      _ = _ := by lib_int
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add]
  have hr := reindex Z l hl σ σ hσ hσ (fun x => ltI key x (σ x) * F x)
  have e : sumK Z (fun x => ltI key (σ x) x * F x) l = sumK Z (fun x => ltI key x (σ x) * F x) l := by
    rw [← hr]
    exact sumK_ext Z _ _ (fun x => by show _ = ltI key (σ x) (σ (σ x)) * F (σ x); rw [hσ, hF]) _
  rw [e]
  show sumK Z _ l + sumK Z _ l + sumK Z _ l = _
  lib_int

end FinPairing

#print axioms FinPairing.lt_split
#print axioms FinPairing.pairing
