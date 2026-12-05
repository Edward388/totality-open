/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 123. found/Owf123 -- the block length and the part density.  With the guess width
  lgC k = clog (k + 2) (so k + 1 < 2^(lgC k) and lgC k <= k + k + 2), the block input length
  bN k = Nl kI k + lgC k decodes to k (nOf (Nl kI) (bN k) = k), and the isolated right guesses
  have density at least 1 / Dl with Dl = 2 * 2^(lgC k) <= 4 (k + 2):
      2^(bN k) <= #sgI(bN k) * (2 * 2^(lgC k)).
    * lgC, lgC_big, lgC_le, dl_le: the guess width;
    * Nl_mono, bN, nOf_bN: the block length;
    * dens: the part density.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf122

namespace Found.Owf123

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf48 (nOf nOf_ge nOf_le)
open Found.Owf58 (Nl)
open Found.Owf73 (clog clog_up clog_dn le_pow2)
open Found.Owf77 (clog_le)
open Found.Owf81 (kI)
open Found.Owf93 (sgI)
open Found.Owf110 (kfG sgI_count)

def lgC (k : Nat) : Nat := clog (k + 2)

theorem lgC_big (k : Nat) : k + 1 < pow2 (lgC k) := clog_up (k + 2)

theorem lgC_le (k : Nat) : lgC k <= k + k + 2 := by
  refine clog_le _ _ (Nat.le_trans (le_pow2 (k + 2)) (Found.Owf95.pow2_le _ _ ?_))
  exact Nat.add_le_add_right (Nat.le_add_left k k) 2

theorem dl_le (k : Nat) : 2 * pow2 (lgC k) <= 4 * (k + 2) := by
  have h := clog_dn (k + 2) (Nat.le_add_left 1 (k + 1))
  have e : 4 * (k + 2) = 2 * (k + 2 + (k + 2)) := by lib_nat
  rw [e]
  exact Nat.mul_le_mul_left 2 h

theorem Nl_mono (a b : Nat) (h : a <= b) : Nl kI a <= Nl kI b :=
  Nat.add_le_add h (Nat.mul_le_mul (Nat.add_le_add_right h 1) h)

def bN (k : Nat) : Nat := Nl kI k + lgC k

theorem nOf_bN (k : Nat) : nOf (Nl kI) (bN k) = k := by
  have hk : k <= nOf (Nl kI) (bN k) :=
    nOf_ge (Nl kI) (bN k) k (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right k _) (Nat.le_add_right _ _))
  have hlt : bN k < Nl kI (k + 1) := by
    have e : Nl kI (k + 1) = k + (k + 1) * k + (k + k + 2) + 1 := by
      show (k + 1) + (k + 1 + 1) * (k + 1) = _
      lib_nat
    rw [e]
    exact Nat.lt_succ_of_le (Nat.add_le_add_left (lgC_le k) _)
  cases Nat.lt_or_ge (nOf (Nl kI) (bN k)) (k + 1) with
  | inl h => exact Nat.le_antisymm (Nat.le_of_lt_succ h) hk
  | inr h =>
    exfalso
    have h1 := Nat.le_trans (Nl_mono _ _ h) (nOf_le (Nl kI) (bN k) (Nat.zero_le _))
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h1)

theorem dens (f : List Bool -> List Bool) (k : Nat) :
    pow2 (bN k) <= count (sgI f (kfG lgC) (bN k)) (allBits (bN k)) * (2 * pow2 (lgC k)) := by
  have h := sgI_count f lgC lgC_big k 0 (bN k) (by
    show Nl kI k + lgC k = k + ((k + 1) * k + (lgC k + 0))
    show k + (k + 1) * k + lgC k = _
    generalize lgC k = x
    lib_nat) (nOf_bN k)
  rw [Found.Owf10.mul_assoc'] at h
  exact h

end Found.Owf123

#print axioms Found.Owf123.lgC_big
#print axioms Found.Owf123.lgC_le
#print axioms Found.Owf123.dl_le
#print axioms Found.Owf123.Nl_mono
#print axioms Found.Owf123.nOf_bN
#print axioms Found.Owf123.dens
