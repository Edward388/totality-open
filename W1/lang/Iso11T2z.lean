/-
  lang/Iso11T2z — T51 / G4 (b2), step (E1b-T2 + E1a): **T₂ acts on η(z)²η(11z)² by −2**:
  with a(k) = [q^k] η(z)²η(11z)² (Iso11E1e.e1a_eta form),
    a(2n) = −2 a(n)               (n odd)
    a(4m) + 2 a(m) = −2 a(2m)     (all m)
  i.e. a(2n) + 2 a(n/2) = a₂ a(n) with a₂ = −2. Proof: the two rows of B(2) (Iso11T2w.t2_row1, Iso11R2w.t2_row2) with
  weight 1, subtracted, and r₁ − r_A = 4a (Iso11E1e.e1a_eta), after moving every count into one box (box4_ext).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Iso11T2w
import W1.lang.Iso11R2w
import W1.lang.Iso11E1e
import W1.lang.Iso11T2q
import W1.lang.Iso11T2e
import W1.lang.HeckePrime

namespace Iso11T2z

open BijCount (P4 ZZ inB box4)
open FiniteRecChain (ite_pos' ite_neg')
open YMChain (sumK sumK_ext)
open Iso11T2f (qn two_cancel)
open Iso11T2h (qA4)
open Iso11E1a (R1 RA one)

/-- a(k) = [q^k] η(z)²η(11z)². -/
def a (k : Nat) : Int := Trunc.nth Inv11.Z (k + 1) (EtaSq.fM Inv11.Z (k + 1) (2 * k + 1)) k

def S1 (k : Nat) : Int := sumK ZZ (R1 k) (box4 (192 * k))
def SA (k : Nat) : Int := sumK ZZ (RA k) (box4 (192 * k))

theorem e1a (k : Nat) : S1 k = SA k + 4 * a k := Iso11E1e.e1a_eta k

/-- **a sum over a box does not depend on the box once every nonzero term lies in both.** -/
theorem box4_ext (B B' : Nat) (P : P4 → Int) (h : ∀ x, P x ≠ ZZ.zero → inB B x ∧ inB B' x) :
    sumK ZZ P (box4 B) = sumK ZZ P (box4 B') :=
  BijCount.bij_count B B' P P (fun x => x) (fun x => x) (fun x hx => ⟨(h x hx).2, rfl, rfl⟩) (fun v hv => ⟨(h v hv).1, rfl, rfl⟩)

theorem inB_mono (a b : Nat) (x : P4) (h : inB a x) (hab : a ≤ b) : inB b x :=
  ⟨Nat.le_trans h.1 hab, Nat.le_trans h.2.1 hab, Nat.le_trans h.2.2.1 hab, Nat.le_trans h.2.2.2 hab⟩

theorem qn_inB (m : Nat) (x : P4) (h : qn x = Int.ofNat m) : inB (12 * m) x :=
  Iso11T2e.quat_bound x.1 x.2 m h

theorem qA_inB (m : Nat) (x : P4) (h : qA4 x = Int.ofNat m) : inB (120 * m) x :=
  Iso11T2q.qA_bound x.1.1 x.1.2 x.2.1 x.2.2 m h

theorem R1_ext (m B B' : Nat) (hB : 12 * m ≤ B) (hB' : 12 * m ≤ B') :
    sumK ZZ (R1 m) (box4 B) = sumK ZZ (R1 m) (box4 B') :=
  box4_ext B B' (R1 m) (fun x hx => by
    have e : qn x = Int.ofNat m := by
      by_cases h : qn x = Int.ofNat m
      · exact h
      · exact (hx (ite_neg' _ _ h)).elim
    exact ⟨inB_mono _ _ x (qn_inB m x e) hB, inB_mono _ _ x (qn_inB m x e) hB'⟩)

theorem RA_ext (m B B' : Nat) (hB : 120 * m ≤ B) (hB' : 120 * m ≤ B') :
    sumK ZZ (RA m) (box4 B) = sumK ZZ (RA m) (box4 B') :=
  box4_ext B B' (RA m) (fun x hx => by
    have e : qA4 x = Int.ofNat m := by
      by_cases h : qA4 x = Int.ofNat m
      · exact h
      · exact (hx (ite_neg' _ _ h)).elim
    exact ⟨inB_mono _ _ x (qA_inB m x e) hB, inB_mono _ _ x (qA_inB m x e) hB'⟩)

theorem le_mul (c d n : Nat) (h : c ≤ d) : c * n ≤ d * n := Nat.mul_le_mul_right n h
theorem cle (c d : Nat) (h : Nat.ble c d = true) : c ≤ d := Nat.le_of_ble_eq_true h

/-- row 1 with weight 1, as S-sums: S1(2n) + 2 Y1 = S1(n) + 2 SA(n). -/
theorem row1 (n : Nat) :
    S1 (2 * n) + 2 * sumK ZZ (Iso11T2v.Q n one) (box4 (24 * n)) = S1 n + 2 * SA n := by
  have r := Iso11T2w.t2_row1 n one
  have e0 : sumK ZZ (Iso11T2w.Pall n one) (box4 (24 * n)) = S1 (2 * n) :=
    R1_ext (2 * n) (24 * n) (192 * (2 * n)) (Nat.le_of_eq (by lib_nat)) (le_mul 12 192 (2 * n) (cle _ _ rfl))
  have e1 : sumK ZZ (Iso11T2f.Q n one) (box4 (192 * n)) = S1 n := rfl
  have e2 : sumK ZZ (Iso11T2h.Q1 n one) (box4 (192 * n)) = SA n := rfl
  have e3 : sumK ZZ (Iso11T2h.Q2 n one) (box4 (192 * n)) = SA n := rfl
  rw [e0, e1, e2, e3] at r
  generalize S1 (2 * n) = x at r ⊢
  generalize sumK ZZ (Iso11T2v.Q n one) (box4 (24 * n)) = y at r ⊢
  generalize S1 n = s at r ⊢
  generalize SA n = t at r ⊢
  have r' : x + 2 * y = s + t + t := r
  calc x + 2 * y = s + t + t := r'
    _ = s + 2 * t := by lib_int

/-- row 2 with weight 1: SA(2n) + 2 YA = 3 S1(n). -/
theorem row2 (n : Nat) :
    SA (2 * n) + 2 * sumK ZZ (Iso11R2w.QvA n one) (box4 (240 * n)) = 3 * S1 n := by
  have r := Iso11R2w.t2_row2 n one
  have e0 : sumK ZZ (Iso11R2w.PallA n one) (box4 (240 * n)) = SA (2 * n) :=
    RA_ext (2 * n) (240 * n) (192 * (2 * n)) (Nat.le_of_eq (by lib_nat)) (le_mul 120 192 (2 * n) (cle _ _ rfl))
  have ext : sumK ZZ (R1 n) (box4 (1920 * n)) = S1 n :=
    R1_ext n (1920 * n) (192 * n) (le_mul 12 1920 n (cle _ _ rfl)) (le_mul 12 192 n (cle _ _ rfl))
  have e1 : sumK ZZ (Iso11R2b.Q1 n one) (box4 (1920 * n)) = S1 n := ext
  have e2 : sumK ZZ (Iso11R2b.Q2 n one) (box4 (1920 * n)) = S1 n := ext
  have e3 : sumK ZZ (Iso11R2b.Q3 n one) (box4 (1920 * n)) = S1 n := ext
  rw [e0, e1, e2, e3] at r
  generalize SA (2 * n) = x at r ⊢
  generalize sumK ZZ (Iso11R2w.QvA n one) (box4 (240 * n)) = y at r ⊢
  generalize S1 n = s at r ⊢
  have r' : x + 2 * y = s + s + s := r
  calc x + 2 * y = s + s + s := r'
    _ = 3 * s := by lib_int

theorem odd_ne2 (u : Int) (m : Nat) (h : 2 * u = Int.ofNat (2 * m + 1)) : False :=
  Iso11T2s.odd_ne (Int.ofNat m) u (congrArg All27w.sg
    ((show 1 + 2 * Int.ofNat m = Int.ofNat (2 * m + 1) by
        show 1 + 2 * Int.ofNat m = 2 * Int.ofNat m + 1; lib_int).trans (h.symm.trans (by lib_int))))

/-- the halves vanish for odd index. -/
theorem Y1_odd (m : Nat) : sumK ZZ (Iso11T2v.Q (2 * m + 1) one) (box4 (24 * (2 * m + 1))) = 0 :=
  (sumK_ext ZZ _ (fun _ => ZZ.zero) (fun y => by
    unfold Iso11T2v.Q
    exact ite_neg' _ _ (fun h => odd_ne2 _ m h)) _).trans (HeckePrime.zsumR ZZ _)

theorem YA_odd (m : Nat) : sumK ZZ (Iso11R2w.QvA (2 * m + 1) one) (box4 (240 * (2 * m + 1))) = 0 :=
  (sumK_ext ZZ _ (fun _ => ZZ.zero) (fun y => by
    unfold Iso11R2w.QvA
    exact ite_neg' _ _ (fun h => odd_ne2 _ m h)) _).trans (HeckePrime.zsumR ZZ _)

theorem half_iff (u : Int) (m : Nat) : (2 * u = Int.ofNat (2 * m)) → u = Int.ofNat m := fun h => two_cancel u (Int.ofNat m) h

/-- the halves for even index: Y1(2m) = S1(m), YA(2m) = SA(m). -/
theorem Y1_even (m : Nat) : sumK ZZ (Iso11T2v.Q (2 * m) one) (box4 (24 * (2 * m))) = S1 m := by
  have p : sumK ZZ (Iso11T2v.Q (2 * m) one) (box4 (24 * (2 * m))) = sumK ZZ (R1 m) (box4 (24 * (2 * m))) :=
    sumK_ext ZZ _ _ (fun y => by
      unfold Iso11T2v.Q R1
      by_cases h : qn y = Int.ofNat m
      · rw [ite_pos' _ _ h, ite_pos' _ _ (show 2 * qn y = Int.ofNat (2 * m) by rw [h] <;> rfl)] <;> rfl
      · rw [ite_neg' _ _ h, ite_neg' _ _ (fun h' => h (half_iff _ m h'))]) _
  rw [p]
  exact R1_ext m _ _ (Nat.le_trans (le_mul 12 48 m (cle _ _ rfl)) (Nat.le_of_eq (by lib_nat))) (le_mul 12 192 m (cle _ _ rfl))

set_option maxHeartbeats 0 in
theorem YA_even (m : Nat) : sumK ZZ (Iso11R2w.QvA (2 * m) one) (box4 (240 * (2 * m))) = SA m := by
  have p : sumK ZZ (Iso11R2w.QvA (2 * m) one) (box4 (240 * (2 * m))) = sumK ZZ (RA m) (box4 (240 * (2 * m))) :=
    sumK_ext ZZ _ _ (fun y => by
      unfold Iso11R2w.QvA RA
      by_cases h : qA4 y = Int.ofNat m
      · rw [ite_pos' _ _ h, ite_pos' _ _ (show 2 * qA4 y = Int.ofNat (2 * m) by rw [h] <;> rfl)] <;> rfl
      · rw [ite_neg' _ _ h, ite_neg' _ _ (fun h' => h (half_iff _ m h'))]) _
  rw [p]
  exact RA_ext m _ _ (Nat.le_trans (le_mul 120 480 m (cle _ _ rfl)) (Nat.le_of_eq (by lib_nat))) (le_mul 120 192 m (cle _ _ rfl))

theorem four_cancel (x y : Int) (h : 4 * x = 4 * y) : x = y :=
  two_cancel _ _ (two_cancel _ _ (by
    calc 2 * (2 * x) = 4 * x := by lib_int
      _ = 4 * y := h
      _ = 2 * (2 * y) := by lib_int))

/-- the combined relation: a(2n) + 2 (Y1 − YA)/4 = −2 a(n), before the parity split. -/
theorem comb (n : Nat) :
    4 * a (2 * n) + 2 * (sumK ZZ (Iso11T2v.Q n one) (box4 (24 * n)) - sumK ZZ (Iso11R2w.QvA n one) (box4 (240 * n))) =
      4 * (-2 * a n) := by
  have r1 := row1 n
  have r2 := row2 n
  have f2 := e1a (2 * n)
  have f1 := e1a n
  generalize sumK ZZ (Iso11T2v.Q n one) (box4 (24 * n)) = y1 at r1 ⊢
  generalize sumK ZZ (Iso11R2w.QvA n one) (box4 (240 * n)) = ya at r2 ⊢
  rw [f2] at r1
  rw [f1] at r1 r2
  generalize SA (2 * n) = u at r1 r2
  generalize SA n = t at r1 r2
  generalize a (2 * n) = x at r1 ⊢
  generalize a n = z at r1 r2 ⊢
  calc 4 * x + 2 * (y1 - ya) = (u + 4 * x + 2 * y1) - (u + 2 * ya) := by lib_int
    _ = (t + 4 * z + 2 * t) - 3 * (t + 4 * z) := by rw [r1, r2]
    _ = 4 * (-2 * z) := by lib_int

/-- **T₂, odd n: a(2n) = −2 a(n).** -/
theorem t2_odd (m : Nat) : a (2 * (2 * m + 1)) = -2 * a (2 * m + 1) := by
  have c := comb (2 * m + 1)
  rw [Y1_odd m, YA_odd m] at c
  apply four_cancel
  calc 4 * a (2 * (2 * m + 1)) = 4 * a (2 * (2 * m + 1)) + 2 * (0 - 0) := by lib_int
    _ = 4 * (-2 * a (2 * m + 1)) := c

/-- **T₂, even n = 2m: a(4m) + 2 a(m) = −2 a(2m).** -/
theorem t2_even (m : Nat) : a (2 * (2 * m)) + 2 * a m = -2 * a (2 * m) := by
  have c := comb (2 * m)
  rw [Y1_even m, YA_even m, e1a m] at c
  apply four_cancel
  calc 4 * (a (2 * (2 * m)) + 2 * a m) = 4 * a (2 * (2 * m)) + 2 * (SA m + 4 * a m - SA m) := by lib_int
    _ = 4 * (-2 * a (2 * m)) := c

end Iso11T2z

#print axioms Iso11T2z.a
#print axioms Iso11T2z.S1
#print axioms Iso11T2z.SA
#print axioms Iso11T2z.e1a
#print axioms Iso11T2z.box4_ext
#print axioms Iso11T2z.inB_mono
#print axioms Iso11T2z.qn_inB
#print axioms Iso11T2z.qA_inB
#print axioms Iso11T2z.R1_ext
#print axioms Iso11T2z.RA_ext
#print axioms Iso11T2z.le_mul
#print axioms Iso11T2z.cle
#print axioms Iso11T2z.row1
#print axioms Iso11T2z.row2
#print axioms Iso11T2z.odd_ne2
#print axioms Iso11T2z.Y1_odd
#print axioms Iso11T2z.YA_odd
#print axioms Iso11T2z.half_iff
#print axioms Iso11T2z.Y1_even
#print axioms Iso11T2z.YA_even
#print axioms Iso11T2z.four_cancel
#print axioms Iso11T2z.comb
#print axioms Iso11T2z.t2_odd
#print axioms Iso11T2z.t2_even
