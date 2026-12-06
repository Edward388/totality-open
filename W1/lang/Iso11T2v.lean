/-
  lang/Iso11T2v — T51 / G4 (b2), step (E1b-T2): **the elements of 2Λ of norm 2n are 2y with 2 N y = n**:
    Σ_(x ∈ box4 (24n)) [N x = 2n][x ∈ 2Λ] G x = Σ_(y ∈ box4 (24n)) [2 N y = n] G (2y)
  (BijCount.bij_count with φ = doubling, ψ = Half.half on each coordinate; x ∈ 2Λ is "all four sg = 1", as in
  Iso11T2s). In particular the left side vanishes for odd n.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Iso11T2f

namespace Iso11T2v

open BijCount (P4 ZZ inB box4)
open FiniteRecChain (ite_pos' ite_neg')
open YMChain (sumK)
open All27w (sg)
open Euc11 (en)
open Iso11T2f (qn two_cancel coord_bound two_ofNat)

def dbl (y : P4) : P4 := ((2 * y.1.1, 2 * y.1.2), (2 * y.2.1, 2 * y.2.2))
def hlv (x : P4) : P4 := ((Half.half x.1.1, Half.half x.1.2), (Half.half x.2.1, Half.half x.2.2))

abbrev ev (x : P4) : Prop := sg x.1.1 = 1 ∧ sg x.1.2 = 1 ∧ sg x.2.1 = 1 ∧ sg x.2.2 = 1

def P (n : Nat) (G : P4 → Int) (x : P4) : Int := if qn x = Int.ofNat (2 * n) ∧ ev x then G x else ZZ.zero
def Q (n : Nat) (G : P4 → Int) (y : P4) : Int := if 2 * qn y = Int.ofNat n then G (dbl y) else ZZ.zero

theorem qn_dbl (y : P4) : qn (dbl y) = 2 * (2 * qn y) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := y
  show 2 * a1 * (2 * a1) + 2 * a1 * (2 * a2) + 3 * (2 * a2 * (2 * a2)) +
      (2 * b1 * (2 * b1) + 2 * b1 * (2 * b2) + 3 * (2 * b2 * (2 * b2))) =
    2 * (2 * (a1 * a1 + a1 * a2 + 3 * (a2 * a2) + (b1 * b1 + b1 * b2 + 3 * (b2 * b2))))
  lib_int

theorem hlv_dbl (y : P4) : hlv (dbl y) = y := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := y
  exact Prod.ext (Prod.ext (Half.half_dbl a1) (Half.half_dbl a2)) (Prod.ext (Half.half_dbl b1) (Half.half_dbl b2))

theorem sg_2 (y : Int) : sg (2 * y) = 1 := by
  rw [show 2 * y = 0 + 2 * y by lib_int]; exact Iso11T2b.sg_dbl y

theorem ev_dbl (y : P4) : ev (dbl y) := ⟨sg_2 _, sg_2 _, sg_2 _, sg_2 _⟩

/-- sg w = 1 ⇒ w = 2 · half w. -/
theorem even_of (w : Int) (h : sg w = 1) : w = 2 * Half.half w := by
  match Chi11.sg_val w with
  | Or.inl ⟨_, q, hq⟩ => rw [hq, Half.half_dbl]
  | Or.inr ⟨h', _⟩ => exact absurd (h'.symm.trans h) Chi11.mne

theorem dbl_hlv (x : P4) (h : ev x) : dbl (hlv x) = x := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Prod.ext (Prod.ext (even_of a1 h1).symm (even_of a2 h2).symm) (Prod.ext (even_of b1 h3).symm (even_of b2 h4).symm)

/-- **the even part of the norm-2n count is the norm-(n/2) count.** -/
theorem even_count (n : Nat) (G : P4 → Int) :
    sumK ZZ (P n G) (box4 (24 * n)) = sumK ZZ (Q n G) (box4 (24 * n)) := by
  refine BijCount.bij_count (24 * n) (24 * n) (P n G) (Q n G) hlv dbl ?_ ?_
  · intro x hp
    have hc : qn x = Int.ofNat (2 * n) ∧ ev x := by
      by_cases h : qn x = Int.ofNat (2 * n) ∧ ev x
      · exact h
      · exact (hp (ite_neg' _ _ h)).elim
    have hx : dbl (hlv x) = x := dbl_hlv x hc.2
    have e : 2 * (2 * qn (hlv x)) = 2 * Int.ofNat n :=
      (qn_dbl (hlv x)).symm.trans ((congrArg qn hx).trans (hc.1.trans (two_ofNat n).symm))
    have hq : 2 * qn (hlv x) = Int.ofNat n := two_cancel _ _ e
    obtain ⟨k1, k2, k3, k4⟩ := coord_bound n x hc.1
    refine ⟨⟨Nat.le_trans (Half.half_abs _) k1, Nat.le_trans (Half.half_abs _) k2,
      Nat.le_trans (Half.half_abs _) k3, Nat.le_trans (Half.half_abs _) k4⟩, hx, ?_⟩
    show (if 2 * qn (hlv x) = Int.ofNat n then G (dbl (hlv x)) else ZZ.zero) =
      (if qn x = Int.ofNat (2 * n) ∧ ev x then G x else ZZ.zero)
    rw [ite_pos' _ _ hq, ite_pos' _ _ hc, hx]
  · intro y hq'
    have hq : 2 * qn y = Int.ofNat n := by
      by_cases h : 2 * qn y = Int.ofNat n
      · exact h
      · exact (hq' (ite_neg' _ _ h)).elim
    have e : qn (dbl y) = Int.ofNat (2 * n) := (qn_dbl y).trans (by rw [hq] <;> rfl)
    obtain ⟨k1, k2, k3, k4⟩ := coord_bound n (dbl y) e
    refine ⟨⟨k1, k2, k3, k4⟩, hlv_dbl y, ?_⟩
    show (if qn (dbl y) = Int.ofNat (2 * n) ∧ ev (dbl y) then G (dbl y) else ZZ.zero) =
      (if 2 * qn y = Int.ofNat n then G (dbl y) else ZZ.zero)
    rw [ite_pos' _ _ (⟨e, ev_dbl y⟩ : qn (dbl y) = Int.ofNat (2 * n) ∧ ev (dbl y)), ite_pos' _ _ hq]

end Iso11T2v

#print axioms Iso11T2v.dbl
#print axioms Iso11T2v.hlv
#print axioms Iso11T2v.P
#print axioms Iso11T2v.Q
#print axioms Iso11T2v.qn_dbl
#print axioms Iso11T2v.hlv_dbl
#print axioms Iso11T2v.sg_2
#print axioms Iso11T2v.ev_dbl
#print axioms Iso11T2v.even_of
#print axioms Iso11T2v.dbl_hlv
#print axioms Iso11T2v.even_count
