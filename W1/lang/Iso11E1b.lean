/-
  lang/Iso11E1b — T51 / G4 (b2), step (E1a-1): **the character sum over N x = m is a Cauchy product of weight-one sums**.
  With Φ(α + βj) = χ(α)χ(β) (χ = Chi11.w11 ∈ ℤ[ζ₃]), re = 2 Re (Quat11R.re) and level sums over box B ⊇ all z with
  N z ≤ m (12m ≤ B):
    Σ_(x ∈ box4 B, N x = m) re Φ(x) = conv (k ↦ Σ_(N z = k) re χ(z)) (k ↦ Σ_(N y = k) χ(y)₁) m.
    conv_zero_le   conv c h k = 0 if h vanishes on [0, k]
    L2_zero        Σ_(N z = k) χ(z)₂ = 0 (conjugation z ↦ z̄ negates the ζ-coordinate, Mult11.w2_cj)
    re_split       re(χ(z)χ(y)) = re χ(z)·χ(y)₁ − (χ(z)₁ + χ(z)₂)·χ(y)₂
    pt, pair_sum   pointwise and summed (BijCount.sumK_pairsG, Conv11.conv_level)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.Mult11
import W1.lang.Conv11
import W1.lang.BijCount
import W1.lang.Quat11R
import W1.lib.IntRing

namespace Iso11E1b

open DetChain YMChain GLnLocal
open Inv11 (E Z)
open Euc11 (en nrm nrm_cast)
open Chi11 (w11)
open FiniteRecChain (ite_pos' ite_neg')

/-- a convolution vanishes when its second factor vanishes up to k. -/
theorem conv_zero_le (h : Nat → Int) : ∀ (k : Nat) (c : Nat → Int), (∀ i, i ≤ k → h i = 0) → conv Z c h k = 0
  | 0, c, hh => by
    show c 0 * h 0 = 0
    rw [hh 0 (Nat.le_refl 0)]
    lib_int
  | k + 1, c, hh => by
    show c 0 * h (k + 1) + conv Z (fun i => c (i + 1)) h k = 0
    rw [hh (k + 1) (Nat.le_refl _), conv_zero_le h k (fun i => c (i + 1)) (fun i hi => hh i (Nat.le_trans hi (Nat.le_succ k)))]
    lib_int

/-- **the ζ-coordinate of χ sums to zero on every norm level.** -/
theorem L2_zero (k M : Nat) (hM : 12 * k ≤ M) : sumK Z (fun z => Z.mul (E k z) (w11 z).2) (HeckeMult.box M) = 0 := by
  have hi := Inv11.inv_sum k M hM Euc11.cj (fun z => Theta11A.cj_inv z) (fun z => Theta11A.cj_en z) (fun z => (w11 z).2)
  rw [sumK_ext Z (fun z => Z.mul (E k z) (w11 (Euc11.cj z)).2) (fun z => Z.neg (Z.mul (E k z) (w11 z).2))
    (fun z => by rw [Mult11.w2_cj]; show E k z * -(w11 z).2 = -(E k z * (w11 z).2); lib_int),
    All27w.sumK_neg] at hi
  apply All27w.two_cancel
  calc 2 * sumK Z (fun z => Z.mul (E k z) (w11 z).2) (HeckeMult.box M)
      = sumK Z (fun z => Z.mul (E k z) (w11 z).2) (HeckeMult.box M) - Z.neg (sumK Z (fun z => Z.mul (E k z) (w11 z).2) (HeckeMult.box M)) := by
        show _ = _ - -_; lib_int
    _ = 0 := by
        rw [hi]
        show sumK Z (fun z => Z.mul (E k z) (w11 z).2) (HeckeMult.box M) - sumK Z (fun z => Z.mul (E k z) (w11 z).2) (HeckeMult.box M) = 0
        lib_int

/-- re Φ on a pair. -/
def rePhi2 (z y : Int × Int) : Int := Quat11R.re ((Cyclo3.cyc3 LibInt.intR).mul (w11 z) (w11 y))

abbrev f1 (z : Int × Int) : Int := Quat11R.re (w11 z)
abbrev g1 (y : Int × Int) : Int := (w11 y).1
abbrev f2 (z : Int × Int) : Int := -((w11 z).1 + (w11 z).2)
abbrev g2 (y : Int × Int) : Int := (w11 y).2

abbrev T1 (m : Nat) (z y : Int × Int) : Int := Z.mul (Z.mul (f1 z) (g1 y)) (Trunc.shn Z (nrm y + nrm z) (delta Z) m)
abbrev T2 (m : Nat) (z y : Int × Int) : Int := Z.mul (Z.mul (f2 z) (g2 y)) (Trunc.shn Z (nrm y + nrm z) (delta Z) m)

theorem re_split (z y : Int × Int) : rePhi2 z y = f1 z * g1 y + f2 z * g2 y := by
  show 2 * ((w11 z).1 * (w11 y).1 + -((w11 z).2 * (w11 y).2)) -
      ((w11 z).1 * (w11 y).2 + (w11 z).2 * (w11 y).1 + -((w11 z).2 * (w11 y).2)) =
    (2 * (w11 z).1 - (w11 z).2) * (w11 y).1 + -((w11 z).1 + (w11 z).2) * (w11 y).2
  lib_int

/-- pointwise: the norm-m indicator times re Φ, as two separable terms. -/
theorem pt (m : Nat) (z y : Int × Int) :
    (if en z + en y = Int.ofNat m then rePhi2 z y else Z.zero) = Z.add (T1 m z y) (T2 m z y) := by
  have c : Int.ofNat (nrm y + nrm z) = en z + en y :=
    calc Int.ofNat (nrm y + nrm z) = Int.ofNat (nrm y) + Int.ofNat (nrm z) := rfl
      _ = en y + en z := by rw [nrm_cast, nrm_cast]
      _ = en z + en y := by lib_int
  by_cases h : en z + en y = Int.ofNat m
  · have e : nrm y + nrm z = m := Int.ofNat.inj (c.trans h)
    rw [ite_pos' _ _ h, re_split]
    show f1 z * g1 y + f2 z * g2 y =
      f1 z * g1 y * Trunc.shn Z (nrm y + nrm z) (delta Z) m + f2 z * g2 y * Trunc.shn Z (nrm y + nrm z) (delta Z) m
    rw [e, Conv11.shn_delta_eq Z m]
    show f1 z * g1 y + f2 z * g2 y = f1 z * g1 y * 1 + f2 z * g2 y * 1
    lib_int
  · have ne : m ≠ nrm y + nrm z := fun e => h (by rw [← c, e])
    rw [ite_neg' _ _ h]
    show (0 : Int) = f1 z * g1 y * Trunc.shn Z (nrm y + nrm z) (delta Z) m + f2 z * g2 y * Trunc.shn Z (nrm y + nrm z) (delta Z) m
    rw [Conv11.shn_delta_ne Z (nrm y + nrm z) m ne]
    show (0 : Int) = f1 z * g1 y * 0 + f2 z * g2 y * 0
    lib_int

/-- **Σ_(N x = m) re Φ(x) as a Cauchy product of level sums.** -/
theorem pair_sum (m B : Nat) (hB : 12 * m ≤ B) :
    sumK Z (fun x : BijCount.P4 => if en x.1 + en x.2 = Int.ofNat m then rePhi2 x.1 x.2 else Z.zero) (BijCount.box4 B) =
      conv Z (fun i => sumK Z (fun z => Z.mul (E i z) (f1 z)) (HeckeMult.box B))
        (fun j => sumK Z (fun y => Z.mul (E j y) (g1 y)) (HeckeMult.box B)) m := by
  have z2 : conv Z (fun i => sumK Z (fun z => Z.mul (E i z) (f2 z)) (HeckeMult.box B))
      (fun j => sumK Z (fun y => Z.mul (E j y) (g2 y)) (HeckeMult.box B)) m = 0 :=
    conv_zero_le _ m _ (fun i hi => L2_zero i B (Nat.le_trans (Nat.mul_le_mul_left 12 hi) hB))
  calc sumK Z (fun x : BijCount.P4 => if en x.1 + en x.2 = Int.ofNat m then rePhi2 x.1 x.2 else Z.zero) (BijCount.box4 B)
      = sumK Z (fun z => sumK Z (fun y => if en z + en y = Int.ofNat m then rePhi2 z y else Z.zero)
          (HeckeMult.box B)) (HeckeMult.box B) := BijCount.sumK_pairsG _ _ _
    _ = sumK Z (fun z => sumK Z (fun y => Z.add (T1 m z y) (T2 m z y)) (HeckeMult.box B)) (HeckeMult.box B) :=
        sumK_ext Z _ _ (fun z => sumK_ext Z _ _ (fun y => pt m z y) _) _
    _ = sumK Z (fun z => Z.add (sumK Z (fun y => T1 m z y) (HeckeMult.box B)) (sumK Z (fun y => T2 m z y) (HeckeMult.box B)))
          (HeckeMult.box B) :=
        sumK_ext Z _ _ (fun z => sumK_add Z (fun y => T1 m z y) (fun y => T2 m z y) _) _
    _ = Z.add (sumK Z (fun z => sumK Z (fun y => T1 m z y) (HeckeMult.box B)) (HeckeMult.box B))
          (sumK Z (fun z => sumK Z (fun y => T2 m z y) (HeckeMult.box B)) (HeckeMult.box B)) :=
        sumK_add Z _ _ _
    _ = Z.add (conv Z (fun i => sumK Z (fun z => Z.mul (E i z) (f1 z)) (HeckeMult.box B))
            (fun j => sumK Z (fun y => Z.mul (E j y) (g1 y)) (HeckeMult.box B)) m)
          (conv Z (fun i => sumK Z (fun z => Z.mul (E i z) (f2 z)) (HeckeMult.box B))
            (fun j => sumK Z (fun y => Z.mul (E j y) (g2 y)) (HeckeMult.box B)) m) := by
        rw [Conv11.conv_level f1 g1 (HeckeMult.box B) m, Conv11.conv_level f2 g2 (HeckeMult.box B) m]
    _ = conv Z (fun i => sumK Z (fun z => Z.mul (E i z) (f1 z)) (HeckeMult.box B))
          (fun j => sumK Z (fun y => Z.mul (E j y) (g1 y)) (HeckeMult.box B)) m := by
        rw [z2]
        exact DetChain.add_zero' Z _

end Iso11E1b

#print axioms Iso11E1b.conv_zero_le
#print axioms Iso11E1b.L2_zero
#print axioms Iso11E1b.rePhi2
#print axioms Iso11E1b.re_split
#print axioms Iso11E1b.pt
#print axioms Iso11E1b.pair_sum
