/-
  lang/Iso11T2w — T51 / G4 (b2), step (E1b-T2): **the first row of the Brandt matrix B(2), as weighted lattice counts**.
  For every weight G on Λ (coordinates (α, β), N = en α + en β) and n ≥ 0,
    Σ_(N x = 2n) G x + 2 Σ_(2 N y = n) G (2y) = Σ_(q⊕q (v) = n) G (M0 v) + Σ_(qA v = n) G (M1 v) + Σ_(qA v = n) G (M2 v),
  sums over the boxes box4 (24n), box4 (192n) (which contain every solution: Iso11T2e). With G = 1 this is
  r₁(2n) + 2 r₁(n/2) = r₁(n) + 2 r_A(n). Assembled from Iso11T2f/h (class counts), Iso11T2s (class multiplicities)
  and Iso11T2v (the part in 2Λ).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Iso11T2h
import W1.lang.Iso11T2s
import W1.lang.Iso11T2v

namespace Iso11T2w

open BijCount (P4 ZZ box4)
open FiniteRecChain (ite_pos' ite_neg')
open YMChain (sumK sumK_add mul_sumK sumK_ext)
open All27w (sg)
open Iso11T2f (qn two_ofNat)

def Pall (n : Nat) (G : P4 → Int) (x : P4) : Int := if qn x = Int.ofNat (2 * n) then G x else ZZ.zero

theorem and_ite (c d : Prop) [Decidable c] [Decidable d] (hc : c) (g : Int) :
    (if c ∧ d then g else ZZ.zero) = (if d then (1 : Int) else 0) * g := by
  by_cases hd : d
  · rw [ite_pos' _ _ (⟨hc, hd⟩ : c ∧ d), ite_pos' _ _ hd]
    lib_int
  · rw [ite_neg' _ _ (fun h : c ∧ d => hd h.2), ite_neg' _ _ hd]
    show (0 : Int) = 0 * g
    lib_int

theorem comb (I0 I1 I2 J g : Int) (s : I0 + I1 + I2 = 1 + 2 * J) :
    I0 * g + I1 * g + I2 * g = g + 2 * (J * g) :=
  calc I0 * g + I1 * g + I2 * g = (I0 + I1 + I2) * g := by lib_int
    _ = (1 + 2 * J) * g := by rw [s]
    _ = g + 2 * (J * g) := by lib_int

/-- pointwise: the three class indicators add up to the norm indicator plus twice the 2Λ indicator. -/
theorem pt (n : Nat) (G : P4 → Int) (a1 a2 b1 b2 : Int) :
    Iso11T2f.P n G ((a1, a2), (b1, b2)) + Iso11T2h.P1 n G ((a1, a2), (b1, b2)) + Iso11T2h.P2 n G ((a1, a2), (b1, b2)) =
      Pall n G ((a1, a2), (b1, b2)) + 2 * Iso11T2v.P n G ((a1, a2), (b1, b2)) := by
  by_cases hN : qn ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)
  · have s := Iso11T2s.split3 a1 a2 b1 b2 (Int.ofNat n) (hN.trans (two_ofNat n).symm)
    have e0 : Iso11T2f.P n G ((a1, a2), (b1, b2)) =
        (if sg (a1 + (b1 + b2)) = 1 ∧ sg (a2 + -b2) = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      and_ite (qn ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg (a1 + (b1 + b2)) = 1 ∧ sg (a2 + -b2) = 1) hN _
    have e1 : Iso11T2h.P1 n G ((a1, a2), (b1, b2)) =
        (if sg (b1 + a1) = 1 ∧ sg (b2 + (a1 + a2)) = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      and_ite (qn ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg (b1 + a1) = 1 ∧ sg (b2 + (a1 + a2)) = 1) hN _
    have e2 : Iso11T2h.P2 n G ((a1, a2), (b1, b2)) =
        (if sg (b2 + a1) = 1 ∧ sg (b1 + a2) = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      and_ite (qn ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg (b2 + a1) = 1 ∧ sg (b1 + a2) = 1) hN _
    have ev : Iso11T2v.P n G ((a1, a2), (b1, b2)) =
        (if sg a1 = 1 ∧ sg a2 = 1 ∧ sg b1 = 1 ∧ sg b2 = 1 then (1 : Int) else 0) * G ((a1, a2), (b1, b2)) :=
      and_ite (qn ((a1, a2), (b1, b2)) = Int.ofNat (2 * n)) (sg a1 = 1 ∧ sg a2 = 1 ∧ sg b1 = 1 ∧ sg b2 = 1) hN _
    have ea : Pall n G ((a1, a2), (b1, b2)) = G ((a1, a2), (b1, b2)) := by
      unfold Pall; exact ite_pos' _ _ hN
    rw [e0, e1, e2, ea, ev]
    exact comb _ _ _ _ _ s
  · have z0 : Iso11T2f.P n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11T2f.P; exact ite_neg' _ _ (fun h => hN h.1)
    have z1 : Iso11T2h.P1 n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11T2h.P1; exact ite_neg' _ _ (fun h => hN h.1)
    have z2 : Iso11T2h.P2 n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11T2h.P2; exact ite_neg' _ _ (fun h => hN h.1)
    have zv : Iso11T2v.P n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Iso11T2v.P; exact ite_neg' _ _ (fun h => hN h.1)
    have za : Pall n G ((a1, a2), (b1, b2)) = ZZ.zero := by
      unfold Pall; exact ite_neg' _ _ hN
    rw [z0, z1, z2, zv, za] <;> rfl

/-- **T₂, first row, weighted.** -/
theorem t2_row1 (n : Nat) (G : P4 → Int) :
    ZZ.add (sumK ZZ (Pall n G) (box4 (24 * n))) (ZZ.mul 2 (sumK ZZ (Iso11T2v.Q n G) (box4 (24 * n)))) =
      ZZ.add (ZZ.add (sumK ZZ (Iso11T2f.Q n G) (box4 (192 * n))) (sumK ZZ (Iso11T2h.Q1 n G) (box4 (192 * n))))
        (sumK ZZ (Iso11T2h.Q2 n G) (box4 (192 * n))) := by
  have e1 : sumK ZZ (fun x => ZZ.add (Pall n G x) (ZZ.mul 2 (Iso11T2v.P n G x))) (box4 (24 * n)) =
      ZZ.add (sumK ZZ (Pall n G) (box4 (24 * n))) (ZZ.mul 2 (sumK ZZ (Iso11T2v.P n G) (box4 (24 * n)))) := by
    rw [sumK_add, mul_sumK]
  have e2 : sumK ZZ (fun x => ZZ.add (Pall n G x) (ZZ.mul 2 (Iso11T2v.P n G x))) (box4 (24 * n)) =
      sumK ZZ (fun x => ZZ.add (ZZ.add (Iso11T2f.P n G x) (Iso11T2h.P1 n G x)) (Iso11T2h.P2 n G x)) (box4 (24 * n)) :=
    sumK_ext ZZ _ _ (fun x => by
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
      exact (pt n G a1 a2 b1 b2).symm) _
  have e3 : sumK ZZ (fun x => ZZ.add (ZZ.add (Iso11T2f.P n G x) (Iso11T2h.P1 n G x)) (Iso11T2h.P2 n G x)) (box4 (24 * n)) =
      ZZ.add (ZZ.add (sumK ZZ (Iso11T2f.P n G) (box4 (24 * n))) (sumK ZZ (Iso11T2h.P1 n G) (box4 (24 * n))))
        (sumK ZZ (Iso11T2h.P2 n G) (box4 (24 * n))) := by
    rw [sumK_add, sumK_add]
  rw [← Iso11T2v.even_count, ← e1, e2, e3, Iso11T2f.cls0_count, Iso11T2h.cls1_count, Iso11T2h.cls2_count]

end Iso11T2w

#print axioms Iso11T2w.Pall
#print axioms Iso11T2w.and_ite
#print axioms Iso11T2w.comb
#print axioms Iso11T2w.pt
#print axioms Iso11T2w.t2_row1
