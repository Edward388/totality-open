/-
  lang/Iso11E1c — T51 / G4 (b2), step (E1a-1b): **the character sum over N x = m is 8 · (C ⋆ C)(m)**, where
  C(k) = [q^k] η(2z)η(22z) (C 0 = 0, C (n + 1) = All11w.c11 n (2(n + 1))):
    Σ_(x ∈ box4 B, N x = m) re Φ(x) = 8 conv C C m      (12m ≤ B).
    lvl0           level 0 only sees z = 0, where χ = 0
    lre, l1        Σ_(N z = k) re χ(z) = 4 C(k), Σ_(N z = k) χ(z)₁ = 2 C(k)   (Theta11A.theta11, Mult11.w_sg,
                   Iso11E1b.L2_zero, BoxExt11.box_ext)
    conv_congr_le  conv only reads indices ≤ k
    e1a_conv       Iso11E1b.pair_sum with the two level sums replaced
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Iso11E1b
import W1.lang.BoxExt11
import W1.lang.HeckePrime
import W1.lib.IntRing

namespace Iso11E1c

open DetChain YMChain GLnLocal
open Inv11 (E Z)
open Euc11 (en)
open Chi11 (w11)
open FiniteRecChain (ite_pos' ite_neg')
open Iso11E1b (f1 g1 g2)

def C : Nat → Int
  | 0 => 0
  | n + 1 => All11w.c11 n (2 * (n + 1))

theorem abs0 (z : Int) (h : Int.natAbs z ≤ 12 * 0) : z = 0 := by
  cases z with
  | ofNat k =>
    have hk : k ≤ 0 := h
    exact congrArg Int.ofNat (Nat.eq_zero_of_le_zero hk)
  | negSucc k =>
    have hk : k + 1 ≤ 0 := h
    exact (Nat.not_succ_le_zero k hk).elim

/-- level 0: only z = 0 has norm 0, and every f with f 0 = 0 sums to 0. -/
theorem lvl0 (f : Int × Int → Int) (hf : f (0, 0) = 0) (M : Nat) :
    sumK Z (fun z => Z.mul (E 0 z) (f z)) (HeckeMult.box M) = 0 := by
  rw [sumK_ext Z (fun z => Z.mul (E 0 z) (f z)) (fun _ => Z.zero) (fun z => by
    by_cases h : Euc11.en z = Int.ofNat 0
    · obtain ⟨b1, b2⟩ := HeckeMult11.abs_le11 z 0 h
      have e : z = (0, 0) := Prod.ext (abs0 z.1 b1) (abs0 z.2 b2)
      rw [e, hf]
      show E 0 (0, 0) * 0 = 0
      lib_int
    · rw [Inv11.E_neg 0 z h]
      show 0 * f z = 0
      lib_int)]
  exact HeckePrime.zsumR Z _

theorem f1_zero : f1 (0, 0) = 0 := rfl
theorem g1_zero : g1 (0, 0) = 0 := rfl

theorem sub0 {a b : Int} (h : a - b = 0) : a = b :=
  calc a = (a - b) + b := by lib_int
    _ = 0 + b := by rw [h]
    _ = b := by lib_int

/-- **Σ_(N z = n + 1) re χ(z) = 4 C(n + 1).** -/
theorem lre (n B : Nat) (hB : 12 * (n + 1) ≤ B) :
    sumK Z (fun z => Z.mul (E (n + 1) z) (f1 z)) (HeckeMult.box B) = 4 * C (n + 1) := by
  have t := Theta11A.theta11 n
  rw [sumK_ext Z (fun z => Z.mul (E (n + 1) z) (2 * All27w.sg z.2 - All27w.sg z.1 - All27w.sg z.1 * All27w.sg z.2))
      (fun z => Z.mul 2 (Z.mul (E (n + 1) z) (f1 z)))
      (fun z => by
        rw [Mult11.w_sg]
        show E (n + 1) z * (2 * (2 * (w11 z).1 - (w11 z).2)) = 2 * (E (n + 1) z * (2 * (w11 z).1 - (w11 z).2))
        lib_int),
    ← mul_sumK Z 2 (fun z => Z.mul (E (n + 1) z) (f1 z)),
    BoxExt11.box_ext (n + 1) (12 * (n + 1)) B (Nat.le_refl _) hB f1] at t
  generalize sumK Z (fun z => Z.mul (E (n + 1) z) (f1 z)) (HeckeMult.box B) = S at t ⊢
  have t' : 8 * C (n + 1) = 2 * S := t
  apply sub0
  apply All27w.two_cancel
  calc 2 * (S - 4 * C (n + 1)) = 2 * S - 8 * C (n + 1) := by lib_int
    _ = 8 * C (n + 1) - 8 * C (n + 1) := by rw [t']
    _ = 0 := by lib_int

/-- **Σ_(N z = n + 1) χ(z)₁ = 2 C(n + 1).** -/
theorem l1 (n B : Nat) (hB : 12 * (n + 1) ≤ B) :
    sumK Z (fun z => Z.mul (E (n + 1) z) (g1 z)) (HeckeMult.box B) = 2 * C (n + 1) := by
  have h2 := Iso11E1b.L2_zero (n + 1) B hB
  have hr := lre n B hB
  have split : sumK Z (fun z => Z.mul (E (n + 1) z) (f1 z)) (HeckeMult.box B) =
      Z.add (Z.mul 2 (sumK Z (fun z => Z.mul (E (n + 1) z) (g1 z)) (HeckeMult.box B)))
        (Z.neg (sumK Z (fun z => Z.mul (E (n + 1) z) (w11 z).2) (HeckeMult.box B))) := by
    rw [mul_sumK Z 2, ← All27w.sumK_neg, ← sumK_add]
    exact sumK_ext Z _ _ (fun z => by
      show E (n + 1) z * (2 * (w11 z).1 - (w11 z).2) = 2 * (E (n + 1) z * (w11 z).1) + -(E (n + 1) z * (w11 z).2)
      lib_int) _
  rw [hr, h2] at split
  generalize sumK Z (fun z => Z.mul (E (n + 1) z) (g1 z)) (HeckeMult.box B) = S at split ⊢
  have s' : 4 * C (n + 1) = 2 * S + -0 := split
  apply sub0
  apply All27w.two_cancel
  calc 2 * (S - 2 * C (n + 1)) = (2 * S + -0) - 4 * C (n + 1) := by lib_int
    _ = 4 * C (n + 1) - 4 * C (n + 1) := by rw [s']
    _ = 0 := by lib_int

/-- conv only reads the indices up to k. -/
theorem conv_congr_le (h h' : Nat → Int) : ∀ (k : Nat) (c c' : Nat → Int), (∀ i, i ≤ k → c i = c' i) →
    (∀ i, i ≤ k → h i = h' i) → conv Z c h k = conv Z c' h' k
  | 0, c, c', hc, hh => by
    show c 0 * h 0 = c' 0 * h' 0
    rw [hc 0 (Nat.le_refl 0), hh 0 (Nat.le_refl 0)]
  | k + 1, c, c', hc, hh => by
    show c 0 * h (k + 1) + conv Z (fun i => c (i + 1)) h k = c' 0 * h' (k + 1) + conv Z (fun i => c' (i + 1)) h' k
    rw [hc 0 (Nat.zero_le _), hh (k + 1) (Nat.le_refl _),
      conv_congr_le h h' k (fun i => c (i + 1)) (fun i => c' (i + 1))
        (fun i hi => hc (i + 1) (Nat.succ_le_succ hi)) (fun i hi => hh i (Nat.le_trans hi (Nat.le_succ k)))]

theorem lre_all (B i : Nat) (hB : 12 * i ≤ B) :
    sumK Z (fun z => Z.mul (E i z) (f1 z)) (HeckeMult.box B) = Z.mul 4 (C i) := by
  cases i with
  | zero => rw [lvl0 f1 f1_zero B]; rfl
  | succ n => exact lre n B hB

theorem l1_all (B i : Nat) (hB : 12 * i ≤ B) :
    sumK Z (fun z => Z.mul (E i z) (g1 z)) (HeckeMult.box B) = Z.mul 2 (C i) := by
  cases i with
  | zero => rw [lvl0 g1 g1_zero B]; rfl
  | succ n => exact l1 n B hB

/-- **E1a-1b: Σ_(N x = m) re Φ(x) = 8 (C ⋆ C)(m).** -/
theorem e1a_conv (m B : Nat) (hB : 12 * m ≤ B) :
    sumK Z (fun x : BijCount.P4 => if en x.1 + en x.2 = Int.ofNat m then Iso11E1b.rePhi2 x.1 x.2 else Z.zero)
      (BijCount.box4 B) = 8 * conv Z C C m := by
  rw [Iso11E1b.pair_sum m B hB,
    conv_congr_le _ (fun j => Z.mul 2 (C j)) m _ (fun i => Z.mul 4 (C i))
      (fun i hi => lre_all B i (Nat.le_trans (Nat.mul_le_mul_left 12 hi) hB))
      (fun i hi => l1_all B i (Nat.le_trans (Nat.mul_le_mul_left 12 hi) hB)),
    conv_smul_left Z C _ 4 m, conv_smul Z C C 2 m]
  generalize conv Z C C m = x
  show 4 * (2 * x) = 8 * x
  lib_int

end Iso11E1c

#print axioms Iso11E1c.C
#print axioms Iso11E1c.abs0
#print axioms Iso11E1c.lvl0
#print axioms Iso11E1c.f1_zero
#print axioms Iso11E1c.g1_zero
#print axioms Iso11E1c.sub0
#print axioms Iso11E1c.lre
#print axioms Iso11E1c.l1
#print axioms Iso11E1c.conv_congr_le
#print axioms Iso11E1c.lre_all
#print axioms Iso11E1c.l1_all
#print axioms Iso11E1c.e1a_conv
