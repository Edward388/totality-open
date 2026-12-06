/-
  lang/Iso11R2w — T51 / G4 (b2), step (E1b-T2, row 2): **the second row of the Brandt matrix B(2), weighted**.
  For every weight G on ℤ⁴ (as P4) and n ≥ 0, with the A-form qA (Iso11T2.qA),
    Σ_(qA x = 2n) G x + 2 Σ_(2 qA y = n) G (2y) = Σ_(k = 1, 2, 3) Σ_(q⊕q (v) = n) G (M_k v),
  sums over box4 (240n) and box4 (1920n) (Iso11T2q). With G = 1: r_A(2n) + 2 r_A(n/2) = 3 r₁(n).
    even_countA   the part in 2ℤ⁴ (as Iso11T2v.even_count, with qA)
    ptA           pointwise: [R1] + [R2] + [R3] (each with [qA = 2n]) = [qA = 2n] + 2 [qA = 2n][2 | x]  (Iso11R2s)
    t2_row2       the assembled identity (Iso11R2b.clsk_count)
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Iso11R2b
import W1.lang.Iso11R2s
import W1.lang.Iso11T2w

namespace Iso11R2w

open BijCount (P4 ZZ box4)
open FiniteRecChain (ite_pos' ite_neg')
open YMChain (sumK sumK_add mul_sumK sumK_ext)
open All27w (sg)
open Iso11T2f (qn two_cancel two_ofNat)
open Iso11T2h (qA4)
open Iso11T2v (dbl hlv ev hlv_dbl dbl_hlv ev_dbl)
open Iso11R2b (coord_boundA)

def PvA (n : Nat) (G : P4 → Int) (x : P4) : Int := if qA4 x = Int.ofNat (2 * n) ∧ ev x then G x else ZZ.zero
def QvA (n : Nat) (G : P4 → Int) (y : P4) : Int := if 2 * qA4 y = Int.ofNat n then G (dbl y) else ZZ.zero
def PallA (n : Nat) (G : P4 → Int) (x : P4) : Int := if qA4 x = Int.ofNat (2 * n) then G x else ZZ.zero

theorem qA_dbl (y : P4) : qA4 (dbl y) = 2 * (2 * qA4 y) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := y
  show Iso11T2.qA (2 * a1) (2 * a2) (2 * b1) (2 * b2) = 2 * (2 * Iso11T2.qA a1 a2 b1 b2)
  unfold Iso11T2.qA
  lib_int

/-- **the part of qA = 2n in 2ℤ⁴ is 2·(qA = n/2).** -/
theorem even_countA (n : Nat) (G : P4 → Int) :
    sumK ZZ (PvA n G) (box4 (240 * n)) = sumK ZZ (QvA n G) (box4 (240 * n)) := by
  refine BijCount.bij_count (240 * n) (240 * n) (PvA n G) (QvA n G) hlv dbl ?_ ?_
  · intro x hp
    have hc : qA4 x = Int.ofNat (2 * n) ∧ ev x := by
      by_cases h : qA4 x = Int.ofNat (2 * n) ∧ ev x
      · exact h
      · exact (hp (ite_neg' _ _ h)).elim
    have hx : dbl (hlv x) = x := dbl_hlv x hc.2
    have e : 2 * (2 * qA4 (hlv x)) = 2 * Int.ofNat n :=
      (qA_dbl (hlv x)).symm.trans ((congrArg qA4 hx).trans (hc.1.trans (two_ofNat n).symm))
    have hq : 2 * qA4 (hlv x) = Int.ofNat n := two_cancel _ _ e
    obtain ⟨k1, k2, k3, k4⟩ := coord_boundA n x hc.1
    refine ⟨⟨Nat.le_trans (Half.half_abs _) k1, Nat.le_trans (Half.half_abs _) k2,
      Nat.le_trans (Half.half_abs _) k3, Nat.le_trans (Half.half_abs _) k4⟩, hx, ?_⟩
    show (if 2 * qA4 (hlv x) = Int.ofNat n then G (dbl (hlv x)) else ZZ.zero) =
      (if qA4 x = Int.ofNat (2 * n) ∧ ev x then G x else ZZ.zero)
    rw [ite_pos' _ _ hq, ite_pos' _ _ hc, hx]
  · intro y hq'
    have hq : 2 * qA4 y = Int.ofNat n := by
      by_cases h : 2 * qA4 y = Int.ofNat n
      · exact h
      · exact (hq' (ite_neg' _ _ h)).elim
    have e : qA4 (dbl y) = Int.ofNat (2 * n) := (qA_dbl y).trans (by rw [hq] <;> rfl)
    obtain ⟨k1, k2, k3, k4⟩ := coord_boundA n (dbl y) e
    refine ⟨⟨k1, k2, k3, k4⟩, hlv_dbl y, ?_⟩
    show (if qA4 (dbl y) = Int.ofNat (2 * n) ∧ ev (dbl y) then G (dbl y) else ZZ.zero) =
      (if 2 * qA4 y = Int.ofNat n then G (dbl y) else ZZ.zero)
    rw [ite_pos' _ _ (⟨e, ev_dbl y⟩ : qA4 (dbl y) = Int.ofNat (2 * n) ∧ ev (dbl y)), ite_pos' _ _ hq]

/-- pointwise class bookkeeping for qA. -/
theorem ptA (n : Nat) (G : P4 → Int) (a1 a2 b1 b2 : Int) :
    Iso11R2b.P1 n G ((a1, a2), (b1, b2)) + Iso11R2b.P2 n G ((a1, a2), (b1, b2)) + Iso11R2b.P3 n G ((a1, a2), (b1, b2)) =
      PallA n G ((a1, a2), (b1, b2)) + 2 * PvA n G ((a1, a2), (b1, b2)) := by
  by_cases hN : qA4 ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)
  · have s := Iso11R2s.split3 a1 a2 b1 b2 (Int.ofNat n) (hN.trans (two_ofNat n).symm)
    have e1 : Iso11R2b.P1 n G ((a1, a2), (b1, b2)) =
        (if sg (a1 + a2) = 1 ∧ sg (b2) = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      Iso11T2w.and_ite (qA4 ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg (a1 + a2) = 1 ∧ sg (b2) = 1) hN _
    have e2 : Iso11R2b.P2 n G ((a1, a2), (b1, b2)) =
        (if sg (a2) = 1 ∧ sg (b1 + b2) = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      Iso11T2w.and_ite (qA4 ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg (a2) = 1 ∧ sg (b1 + b2) = 1) hN _
    have e3 : Iso11R2b.P3 n G ((a1, a2), (b1, b2)) =
        (if sg (a1) = 1 ∧ sg (b1) = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      Iso11T2w.and_ite (qA4 ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg (a1) = 1 ∧ sg (b1) = 1) hN _
    have ev' : PvA n G ((a1, a2), (b1, b2)) =
        (if sg a1 = 1 ∧ sg a2 = 1 ∧ sg b1 = 1 ∧ sg b2 = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      Iso11T2w.and_ite (qA4 ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg a1 = 1 ∧ sg a2 = 1 ∧ sg b1 = 1 ∧ sg b2 = 1) hN _
    have ea : PallA n G ((a1, a2), (b1, b2)) = G ((a1, a2), (b1, b2)) := by
      unfold PallA; exact ite_pos' _ _ hN
    rw [e1, e2, e3, ea, ev']
    exact Iso11T2w.comb _ _ _ _ _ s
  · have z1 : Iso11R2b.P1 n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11R2b.P1; exact ite_neg' _ _ (fun h => hN h.1)
    have z2 : Iso11R2b.P2 n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11R2b.P2; exact ite_neg' _ _ (fun h => hN h.1)
    have z3 : Iso11R2b.P3 n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11R2b.P3; exact ite_neg' _ _ (fun h => hN h.1)
    have zv : PvA n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold PvA; exact ite_neg' _ _ (fun h => hN h.1)
    have za : PallA n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold PallA; exact ite_neg' _ _ hN
    rw [z1, z2, z3, zv, za] <;> rfl

/-- **T₂, second row, weighted.** -/
theorem t2_row2 (n : Nat) (G : P4 → Int) :
    ZZ.add (sumK ZZ (PallA n G) (box4 (240 * n))) (ZZ.mul 2 (sumK ZZ (QvA n G) (box4 (240 * n)))) =
      ZZ.add (ZZ.add (sumK ZZ (Iso11R2b.Q1 n G) (box4 (1920 * n))) (sumK ZZ (Iso11R2b.Q2 n G) (box4 (1920 * n))))
        (sumK ZZ (Iso11R2b.Q3 n G) (box4 (1920 * n))) := by
  have e1 : sumK ZZ (fun x => ZZ.add (PallA n G x) (ZZ.mul 2 (PvA n G x))) (box4 (240 * n)) =
      ZZ.add (sumK ZZ (PallA n G) (box4 (240 * n))) (ZZ.mul 2 (sumK ZZ (PvA n G) (box4 (240 * n)))) := by
    rw [sumK_add, mul_sumK]
  have e2 : sumK ZZ (fun x => ZZ.add (PallA n G x) (ZZ.mul 2 (PvA n G x))) (box4 (240 * n)) =
      sumK ZZ (fun x => ZZ.add (ZZ.add (Iso11R2b.P1 n G x) (Iso11R2b.P2 n G x)) (Iso11R2b.P3 n G x)) (box4 (240 * n)) :=
    sumK_ext ZZ _ _ (fun x => by
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
      exact (ptA n G a1 a2 b1 b2).symm) _
  have e3 : sumK ZZ (fun x => ZZ.add (ZZ.add (Iso11R2b.P1 n G x) (Iso11R2b.P2 n G x)) (Iso11R2b.P3 n G x)) (box4 (240 * n)) =
      ZZ.add (ZZ.add (sumK ZZ (Iso11R2b.P1 n G) (box4 (240 * n))) (sumK ZZ (Iso11R2b.P2 n G) (box4 (240 * n))))
        (sumK ZZ (Iso11R2b.P3 n G) (box4 (240 * n))) := by
    rw [sumK_add, sumK_add]
  rw [← even_countA, ← e1, e2, e3, Iso11R2b.cls1_count, Iso11R2b.cls2_count, Iso11R2b.cls3_count]

end Iso11R2w

#print axioms Iso11R2w.PvA
#print axioms Iso11R2w.QvA
#print axioms Iso11R2w.PallA
#print axioms Iso11R2w.qA_dbl
#print axioms Iso11R2w.even_countA
#print axioms Iso11R2w.ptA
#print axioms Iso11R2w.t2_row2
