/-
  lang/Iso11E1d — T51 / G4 (b2), step (E1a): **the class difference is the weight-one square**:
    r₁(n) = r_A(n) + 4 (C ⋆ C)(2n),   C(k) = [q^k] η(2z)η(22z),
  with r₁(n) = #{v ∈ box4 (192n) : q⊕q (v) = n}, r_A(n) = #{v ∈ box4 (192n) : qA v = n} (every solution lies in the box:
  Iso11T2e, Iso11T2q). From Iso11E1a.e1a_box (Σ_(N x = 2n) re Φ = 2 r₁ − 2 r_A) and Iso11E1c.e1a_conv (= 8 (C ⋆ C)(2n)).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Iso11E1a
import W1.lang.Iso11E1c

namespace Iso11E1d

open YMChain (sumK)
open GLnLocal (conv)
open Inv11 (Z)

theorem box24 (n : Nat) : 12 * (2 * n) ≤ 24 * n := Nat.le_of_eq (by lib_nat)

/-- Σ_(N x = 2n) re Φ(x) = 8 (C ⋆ C)(2n) in the box of Iso11E1a. -/
theorem F_sum (n : Nat) : sumK Z (Iso11E1a.F n) (BijCount.box4 (24 * n)) = 8 * conv Z Iso11E1c.C Iso11E1c.C (2 * n) :=
  Iso11E1c.e1a_conv (2 * n) (24 * n) (box24 n)

/-- **E1a: r₁(n) = r_A(n) + 4 (C ⋆ C)(2n).** -/
theorem e1a (n : Nat) :
    sumK Z (Iso11E1a.R1 n) (BijCount.box4 (192 * n)) =
      sumK Z (Iso11E1a.RA n) (BijCount.box4 (192 * n)) + 4 * conv Z Iso11E1c.C Iso11E1c.C (2 * n) := by
  have b := Iso11E1a.e1a_box n
  rw [F_sum n] at b
  generalize sumK Z (Iso11E1a.R1 n) (BijCount.box4 (192 * n)) = r1 at b ⊢
  generalize sumK Z (Iso11E1a.RA n) (BijCount.box4 (192 * n)) = rA at b ⊢
  generalize conv Z Iso11E1c.C Iso11E1c.C (2 * n) = x at b ⊢
  have b' : 8 * x + 2 * rA = 2 * r1 := b
  apply Iso11E1c.sub0
  apply All27w.two_cancel
  calc 2 * (r1 - (rA + 4 * x)) = 2 * r1 - (8 * x + 2 * rA) := by lib_int
    _ = 2 * r1 - 2 * r1 := by rw [b']
    _ = 0 := by lib_int

end Iso11E1d

#print axioms Iso11E1d.box24
#print axioms Iso11E1d.F_sum
#print axioms Iso11E1d.e1a
