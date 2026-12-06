/-
  lang/BoxExt11 — T51 / G4 (b2), counting tool: **a level-set sum does not depend on the box**:
  for 12m ≤ M and 12m ≤ M' (HeckeMult11.abs_le11: N z = m ⇒ |z₁|, |z₂| ≤ 12m),
    Σ_(z ∈ box M) E m z · G z = Σ_(z ∈ box M') E m z · G z,
  so the weight-one sums of Theta11A (box 12k) can be moved into one common box.
  Lean 4 core only, proofs by hand (lib_ring), no axioms (port of lang/Inv11.inv_sum with φ = id and two boxes).
-/
import W1.lang.Inv11
import W1.lib.RingTac

namespace BoxExt11

open DetChain YMChain FiniteRecChain HeckeMult Inv11

/-- **box independence of a level-set sum.** -/
theorem box_ext (m M M' : Nat) (hM : 12 * m ≤ M) (hM' : 12 * m ≤ M') (G : Int × Int → Int) :
    sumK Z (fun z => Z.mul (E m z) (G z)) (box M) = sumK Z (fun z => Z.mul (E m z) (G z)) (box M') := by
  have step : ∀ z, Z.mul (E m z) (G z) =
      sumK Z (fun y => Z.mul (delta Z y z) (Z.mul (E m z) (Z.mul (E m y) (G y)))) (box M') := fun z => by
    by_cases h : Euc11.en z = Int.ofNat m
    · obtain ⟨b1, b2⟩ := HeckeMult11.abs_le11 z m h
      rw [pick_box Z (fun y => Z.mul (E m z) (Z.mul (E m y) (G y))) z M' (Nat.le_trans b1 hM') (Nat.le_trans b2 hM')]
      show Z.mul (E m z) (G z) = Z.mul (E m z) (Z.mul (E m z) (G z))
      rw [E_pos m z h]
      lib_ring
    · rw [E_neg m z h]
      rw [zsum (fun y => Z.mul (delta Z y z) (Z.mul Z.zero (Z.mul (E m y) (G y)))) (fun y => by lib_ring)]
      lib_ring
  have hy : ∀ y, sumK Z (fun z => Z.mul (delta Z y z) (Z.mul (E m z) (Z.mul (E m y) (G y)))) (box M)
      = Z.mul (E m y) (G y) := fun y => by
    rw [sumK_ext Z _ (fun x => Z.mul (delta Z x y) (Z.mul (E m x) (Z.mul (E m y) (G y))))
      (fun x => by rw [show delta Z y x = delta Z x y from delta_inv id (fun _ => rfl) y x])]
    by_cases h : Euc11.en y = Int.ofNat m
    · obtain ⟨b1, b2⟩ := HeckeMult11.abs_le11 y m h
      rw [pick_box Z (fun x => Z.mul (E m x) (Z.mul (E m y) (G y))) y M (Nat.le_trans b1 hM) (Nat.le_trans b2 hM)]
      show Z.mul (E m y) (Z.mul (E m y) (G y)) = Z.mul (E m y) (G y)
      rw [E_pos m y h]
      lib_ring
    · rw [E_neg m y h]
      rw [zsum (fun x => Z.mul (delta Z x y) (Z.mul (E m x) (Z.mul Z.zero (G y)))) (fun x => by lib_ring)]
      lib_ring
  rw [sumK_ext Z _ _ step,
    sumK_swap Z (fun z y => Z.mul (delta Z y z) (Z.mul (E m z) (Z.mul (E m y) (G y)))) (box M') (box M)]
  exact sumK_ext Z _ _ hy (box M')

end BoxExt11

#print axioms BoxExt11.box_ext
