/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 295. found/Owf295 -- binary lengths: summing over strings of length B by their
  little-endian value (T332L, Liu--Pass backward, 4).

    * val: little-endian value (first bit least significant);
    * sumI_dbl: sum_{l < m + m} H l = sum_{l < m} H (l + l) + sum_{l < m} H (l + l + 1);
    * sum_val: sum over q in {0,1}^B of H (val q) = sum_{l < 2^B} H l;
    * sumI_mono, sumI_ext: monotone in the bound, equal for functions equal below it;
    * val_cover: when N + 1 <= 2^B, sum_{l <= N} F l <= sum over q in {0,1}^B of
      (F (val q) if val q <= N, else 0).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf294

namespace Found.Owf295

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf6 (sumI)
open Found.Owf8 (sumL sumL_app sumL_mapC)
open Found.Owf292 (ltB ltB_of_lt)

def val : List Bool -> Nat
  | [] => 0
  | false :: q => val q + val q
  | true :: q => val q + val q + 1

theorem dbl_succ (m : Nat) : (m + 1) + (m + 1) = (m + m) + 1 + 1 := by
  lib_nat

theorem add4' (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  lib_nat

theorem sumI_dbl (H : Nat -> Nat) : forall m,
    sumI H (m + m) = sumI (fun l => H (l + l)) m + sumI (fun l => H (l + l + 1)) m
  | 0 => rfl
  | m + 1 => by
    rw [dbl_succ]
    show sumI H (m + m) + H (m + m) + H (m + m + 1) =
      (sumI (fun l => H (l + l)) m + H (m + m)) + (sumI (fun l => H (l + l + 1)) m + H (m + m + 1))
    rw [sumI_dbl H m]
    exact (Nat.add_assoc _ _ _).trans (add4' _ _ _ _)

theorem sum_val : forall (B : Nat) (H : Nat -> Nat), sumL (fun q => H (val q)) (allBits B) = sumI H (pow2 B)
  | 0, _ => rfl
  | B + 1, H => by
    show sumL (fun q => H (val q)) (Found.Pnp8.mapC false (allBits B) ++ Found.Pnp8.mapC true (allBits B)) =
      sumI H (pow2 B + pow2 B)
    rw [sumL_app, sumL_mapC, sumL_mapC, sumI_dbl]
    show sumL (fun q => H (val q + val q)) (allBits B) + sumL (fun q => H (val q + val q + 1)) (allBits B) = _
    rw [sum_val B (fun l => H (l + l)), sum_val B (fun l => H (l + l + 1))]

theorem sumI_mono (H : Nat -> Nat) (k : Nat) : forall r, sumI H k <= sumI H (k + r)
  | 0 => Nat.le_refl _
  | r + 1 => Nat.le_trans (sumI_mono H k r) (Nat.le_add_right _ _)

theorem sumI_ext (H F : Nat -> Nat) : forall k, (forall l, l + 1 <= k -> H l = F l) -> sumI H k = sumI F k
  | 0, _ => rfl
  | k + 1, h => by
    show sumI H k + H k = sumI F k + F k
    rw [sumI_ext H F k (fun l hl => h l (Nat.le_trans hl (Nat.le_succ k))), h k (Nat.le_refl _)]

def cut (N : Nat) (F : Nat -> Nat) (l : Nat) : Nat :=
  match ltB l (N + 1) with
  | true => F l
  | false => 0

theorem val_cover (N B : Nat) (F : Nat -> Nat) (hB : N + 1 <= pow2 B) :
    sumI F (N + 1) <= sumL (fun q => cut N F (val q)) (allBits B) := by
  rw [sum_val B (cut N F)]
  have e : sumI F (N + 1) = sumI (cut N F) (N + 1) :=
    (sumI_ext (cut N F) F (N + 1) (fun l hl => by
      show (match ltB l (N + 1) with | true => F l | false => 0) = F l
      rw [ltB_of_lt l (N + 1) hl])).symm
  rw [e]
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hB
  rw [<- hr]
  exact sumI_mono _ _ r

end Found.Owf295

#print axioms Found.Owf295.val
#print axioms Found.Owf295.dbl_succ
#print axioms Found.Owf295.add4'
#print axioms Found.Owf295.sumI_dbl
#print axioms Found.Owf295.sum_val
#print axioms Found.Owf295.sumI_mono
#print axioms Found.Owf295.sumI_ext
#print axioms Found.Owf295.val_cover
