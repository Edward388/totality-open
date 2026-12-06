/-
  lang/Inv11 — T51 (11a weight-one factor, counting tool): **a level-set sum over the box is invariant under any
  norm-preserving involution** of ℤ²:  E m z = [N z = m] (N = Euc11.en, a² + ab + 3b²), box M with M ≥ 12m
  (HeckeMult11.abs_le11), φ ∘ φ = id, N ∘ φ = N:
    Σ_(z ∈ box M) E m z · G(φ z) = Σ_(z ∈ box M) E m z · G z.
    E, E_pos, E_neg, zsum, delta_inv, inv_sum
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.HeckeMult11
import W1.lib.RingTac

namespace Inv11

open DetChain YMChain FiniteRecChain HeckeMult

abbrev Z := LibInt.intR

/-- the level-set indicator. -/
def E (m : Nat) (z : Int × Int) : Int := if Euc11.en z = Int.ofNat m then Z.one else Z.zero

theorem E_pos (m : Nat) (z : Int × Int) (h : Euc11.en z = Int.ofNat m) : E m z = Z.one := ite_pos' _ _ h
theorem E_neg (m : Nat) (z : Int × Int) (h : ¬ Euc11.en z = Int.ofNat m) : E m z = Z.zero := ite_neg' _ _ h

theorem zsum {A : Type} (f : A → Int) (h : ∀ a, f a = Z.zero) (l : List A) : sumK Z f l = Z.zero := by
  rw [sumK_ext Z _ (fun _ => Z.zero) h]
  exact HeckePrime.zsumR Z _

/-- δ(y, φ z) = δ(z, φ y) for an involution. -/
theorem delta_inv (φ : Int × Int → Int × Int) (hφ : ∀ z, φ (φ z) = z) (y z : Int × Int) :
    delta Z y (φ z) = delta Z z (φ y) := by
  unfold delta
  by_cases h : y = φ z
  · rw [ite_pos' _ _ h, ite_pos' _ _ (show z = φ y by rw [h, hφ z])]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [e, hφ y]))]

/-- **involution invariance of a level-set sum.** -/
theorem inv_sum (m M : Nat) (hM : 12 * m ≤ M) (φ : Int × Int → Int × Int) (hφ : ∀ z, φ (φ z) = z)
    (hen : ∀ z, Euc11.en (φ z) = Euc11.en z) (G : Int × Int → Int) :
    sumK Z (fun z => Z.mul (E m z) (G (φ z))) (box M) = sumK Z (fun z => Z.mul (E m z) (G z)) (box M) := by
  have step : ∀ z, Z.mul (E m z) (G (φ z)) =
      sumK Z (fun y => Z.mul (delta Z y (φ z)) (Z.mul (E m z) (Z.mul (E m y) (G y)))) (box M) := fun z => by
    by_cases h : Euc11.en z = Int.ofNat m
    · have h' : Euc11.en (φ z) = Int.ofNat m := (hen z).trans h
      obtain ⟨b1, b2⟩ := HeckeMult11.abs_le11 (φ z) m h'
      rw [pick_box Z (fun y => Z.mul (E m z) (Z.mul (E m y) (G y))) (φ z) M (Nat.le_trans b1 hM) (Nat.le_trans b2 hM)]
      show Z.mul (E m z) (G (φ z)) = Z.mul (E m z) (Z.mul (E m (φ z)) (G (φ z)))
      rw [E_pos m (φ z) h']
      lib_ring
    · rw [E_neg m z h]
      rw [zsum (fun y => Z.mul (delta Z y (φ z)) (Z.mul Z.zero (Z.mul (E m y) (G y)))) (fun y => by lib_ring)]
      lib_ring
  have hy : ∀ y, sumK Z (fun z => Z.mul (delta Z y (φ z)) (Z.mul (E m z) (Z.mul (E m y) (G y)))) (box M)
      = Z.mul (E m y) (G y) := fun y => by
    rw [sumK_ext Z _ (fun x => Z.mul (delta Z x (φ y)) (Z.mul (E m x) (Z.mul (E m y) (G y)))) (fun x => by rw [delta_inv φ hφ y x])]
    by_cases h : Euc11.en y = Int.ofNat m
    · have h' : Euc11.en (φ y) = Int.ofNat m := (hen y).trans h
      obtain ⟨b1, b2⟩ := HeckeMult11.abs_le11 (φ y) m h'
      rw [pick_box Z (fun x => Z.mul (E m x) (Z.mul (E m y) (G y))) (φ y) M (Nat.le_trans b1 hM) (Nat.le_trans b2 hM)]
      show Z.mul (E m (φ y)) (Z.mul (E m y) (G y)) = Z.mul (E m y) (G y)
      rw [E_pos m (φ y) h', E_pos m y h]
      lib_ring
    · rw [E_neg m y h]
      rw [zsum (fun x => Z.mul (delta Z x (φ y)) (Z.mul (E m x) (Z.mul Z.zero (G y)))) (fun x => by lib_ring)]
      lib_ring
  rw [sumK_ext Z _ _ step,
    sumK_swap Z (fun z y => Z.mul (delta Z y (φ z)) (Z.mul (E m z) (Z.mul (E m y) (G y)))) (box M) (box M)]
  exact sumK_ext Z _ _ hy (box M)

end Inv11

#print axioms Inv11.E
#print axioms Inv11.E_pos
#print axioms Inv11.E_neg
#print axioms Inv11.zsum
#print axioms Inv11.delta_inv
#print axioms Inv11.inv_sum
