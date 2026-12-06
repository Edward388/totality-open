/-
  lang/Theta11A — T51 (11a weight-one factor): **the class-group character form**. Conjugation
  cj(a, b) = (a + b, −b) (α ↦ ᾱ) keeps N and swaps the classes [ω], [ω²] of (O/2)^×, so
    Σ_(N z = m) sg a·(1 − sg b) = 0,
  and with Sel11C.sel11:  8·c11 n (2(n + 1)) = Σ_(N z = n + 1) (2 sg b − sg a − sg a·sg b),
  where (2 sg b − sg a − sg a·sg b)/2 = 2 Re χ(α mod 2) ∈ {2, −1, −1, 0} (χ a cubic character of 𝔽₄^×).
    cj, cj_inv, cj_en, sg_sq, sg_add, odd_cj, odd_part, theta11
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.lang.Sel11C
import W1.lib.RingTac
import W1.lib.IntRing

namespace Theta11A

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg)
open Inv11 (E)

abbrev Z := LibInt.intR

def cj (z : Int × Int) : Int × Int := (z.1 + z.2, -z.2)

theorem cj_inv (z : Int × Int) : cj (cj z) = z :=
  Prod.ext (by show (z.1 + z.2) + -z.2 = z.1; lib_int) (by show -(-z.2) = z.2; lib_int)

theorem cj_en (z : Int × Int) : Euc11.en (cj z) = Euc11.en z := by
  unfold Euc11.en
  show (z.1 + z.2) * (z.1 + z.2) + (z.1 + z.2) * (-z.2) + 3 * ((-z.2) * (-z.2)) = z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2)
  lib_int

theorem sg_sq (x : Int) : sg x * sg x = 1 := All27w.sg_sq x

theorem sg_add (a b : Int) : sg (a + b) = sg a * sg b := by
  have h := All11w.sg_sub (-a) b
  rw [Sel11B.sg_neg, show b - -a = a + b by lib_int] at h
  exact h.symm

/-- the [ω] − [ω²] part, sg a·(1 − sg b), is odd under conjugation. -/
theorem odd_cj (z : Int × Int) : sg (cj z).1 * (1 - sg (cj z).2) = -(sg z.1 * (1 - sg z.2)) := by
  show sg (z.1 + z.2) * (1 - sg (-z.2)) = _
  calc sg (z.1 + z.2) * (1 - sg (-z.2)) = sg z.1 * sg z.2 * (1 - sg z.2) := by rw [sg_add, Sel11B.sg_neg]
    _ = sg z.1 * sg z.2 - sg z.1 * (sg z.2 * sg z.2) := by lib_int
    _ = -(sg z.1 * (1 - sg z.2)) := by rw [sg_sq]; lib_int

/-- **the [ω] and [ω²] counts agree**: Σ_(N z = m) sg a·(1 − sg b) = 0. -/
theorem odd_part (m M : Nat) (hM : 12 * m ≤ M) :
    sumK Z (fun z => Z.mul (E m z) (sg z.1 * (1 - sg z.2))) (box M) = Z.zero := by
  have hi := Inv11.inv_sum m M hM cj cj_inv cj_en (fun z => sg z.1 * (1 - sg z.2))
  rw [sumK_ext Z (fun z => Z.mul (E m z) (sg (cj z).1 * (1 - sg (cj z).2))) (fun z => Z.neg (Z.mul (E m z) (sg z.1 * (1 - sg z.2))))
    (fun z => by rw [odd_cj]; show E m z * -(sg z.1 * (1 - sg z.2)) = -(E m z * (sg z.1 * (1 - sg z.2))); lib_int),
    All27w.sumK_neg] at hi
  apply All27w.two_cancel
  calc 2 * sumK Z (fun z => Z.mul (E m z) (sg z.1 * (1 - sg z.2))) (box M)
      = sumK Z (fun z => Z.mul (E m z) (sg z.1 * (1 - sg z.2))) (box M) - Z.neg (sumK Z (fun z => Z.mul (E m z) (sg z.1 * (1 - sg z.2))) (box M)) := by
        show _ = _ - -_; lib_int
    _ = 0 := by
        rw [hi]
        show sumK Z (fun z => Z.mul (E m z) (sg z.1 * (1 - sg z.2))) (box M) - sumK Z (fun z => Z.mul (E m z) (sg z.1 * (1 - sg z.2))) (box M) = 0
        lib_int

/-- **11a weight one, character form**: 8·[q^(n+1)] η(2z)η(22z) = Σ_(N α = n + 1) (2 sg b − sg a − sg a·sg b). -/
theorem theta11 (n : Nat) :
    8 * All11w.c11 n (2 * (n + 1)) =
      sumK Z (fun z => Z.mul (E (n + 1) z) (2 * sg z.2 - sg z.1 - sg z.1 * sg z.2)) (box (12 * (n + 1))) := by
  rw [sumK_ext Z (fun z => Z.mul (E (n + 1) z) (2 * sg z.2 - sg z.1 - sg z.1 * sg z.2)) (fun z => Z.add (Z.mul 2 (Z.mul (E (n + 1) z) (Sel11B.D2 z))) (Z.mul (E (n + 1) z) (sg z.1 * (1 - sg z.2))))
      (fun z => by unfold Sel11B.D2; show E (n + 1) z * (2 * sg z.2 - sg z.1 - sg z.1 * sg z.2) = 2 * (E (n + 1) z * (sg z.2 - sg z.1)) + E (n + 1) z * (sg z.1 * (1 - sg z.2)); lib_int),
    sumK_add, ← mul_sumK Z 2 (fun z => Z.mul (E (n + 1) z) (Sel11B.D2 z)), ← Sel11C.sel11 n,
    odd_part (n + 1) (12 * (n + 1)) (Nat.le_refl _)]
  show (8 : Int) * All11w.c11 n (2 * (n + 1)) = 2 * (4 * All11w.c11 n (2 * (n + 1))) + 0
  lib_int

end Theta11A

#print axioms Theta11A.cj
#print axioms Theta11A.cj_inv
#print axioms Theta11A.cj_en
#print axioms Theta11A.sg_sq
#print axioms Theta11A.sg_add
#print axioms Theta11A.odd_cj
#print axioms Theta11A.odd_part
#print axioms Theta11A.theta11
