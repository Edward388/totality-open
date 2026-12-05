/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 386. found/Owf386 -- the advice sum of one step
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 7).

  Step j < G of the hybrids uses the tail tk (G - (j+1)) U of the common advice U (G bits).
  Summed over U, the block sums of the step become 2^(j+1) times the hybrids of Owf375:
    * add_sub_l, sub_split, sub_succ: (j + e) - j = e, G = (G - (j+1)) + (j+1), G - j = (G - (j+1)) + 1;
    * sN_mulL, sN_congr;
    * blkU1: sum_U sum_s2 (sum_z H1u (Tz s2 z) x (m+j) i (tk i U)) C = 2^(j+1) (sum_s2 sum_z HY (m+j+1) i) C;
    * blkU0: the same with H0u and HY (m+j) (G - j).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf385

namespace Found.Owf386

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk)
open Found.Owf372 (sN)
open Found.Owf375 (HY)
open Found.Owf382 (H1u H0u HY_one_u HY_zero_u)
open Found.Owf385 (tk_sum)

theorem add_sub_l : forall j e : Nat, (j + e) - j = e
  | 0, e => by rw [Nat.zero_add]; rfl
  | j + 1, e => by
    rw [Nat.succ_add]
    exact (Found.Owf379.ss (j + e) j).trans (add_sub_l j e)

theorem sub_split (G j : Nat) (h : j + 1 <= G) : G = (G - (j + 1)) + (j + 1) :=
  ((Found.Owf379.sub_ok (j + 1) G h).symm).trans (Nat.add_comm _ _)

theorem sub_succ (G j : Nat) (h : j + 1 <= G) : G - j = (G - (j + 1)) + 1 := by
  have e := sub_split G j h
  generalize G - (j + 1) = d at e
  rw [e, <- Nat.add_assoc, Nat.add_comm d j, Nat.add_assoc, add_sub_l]

theorem sN_mulL (c : Nat) (f : Nat -> Nat) : forall g, sN (fun j => c * f j) g = c * sN f g
  | 0 => (Nat.mul_zero c).symm
  | g + 1 => by
    show sN (fun j => c * f j) g + pow2 g * (c * f g) = c * (sN f g + pow2 g * f g)
    rw [sN_mulL c f g, Nat.mul_add]
    refine congrArg (fun q => c * sN f g + q) ?_
    rw [<- Found.Owf10.mul_assoc', Found.Owf10.mul_comm' (pow2 g) c, Found.Owf10.mul_assoc']

theorem sN_congr (f f' : Nat -> Nat) : forall g, (forall j, j < g -> f j = f' j) -> sN f g = sN f' g
  | 0, _ => rfl
  | g + 1, h => by
    show sN f g + pow2 g * f g = sN f' g + pow2 g * f' g
    rw [sN_congr f f' g (fun j hj => h j (Nat.le_trans hj (Nat.le_succ g))), h g (Nat.lt_succ_self g)]

/-- The advice sum of a block sum over s2 and z, for a summand of the tail. -/
theorem adv_blk (F : List Bool -> List Bool -> List Bool -> Nat) (A2 Az : List (List Bool)) (i t C : Nat) :
    sumL (fun U => sumL (fun s2 => sumL (fun z => F s2 z (tk i U)) Az * C) A2) (allBits (i + t)) =
      pow2 t * sumL (fun s2 => sumL (fun z => sumL (fun u => F s2 z u) (allBits i)) Az * C) A2 := by
  rw [sumL_swap (fun U s2 => sumL (fun z => F s2 z (tk i U)) Az * C) A2 (allBits (i + t)), <- sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun s2 _ => ?_)
  rw [sumL_mulR, sumL_swap (fun U z => F s2 z (tk i U)) Az (allBits (i + t)),
    sumL_congr_mem _ (fun z => pow2 t * sumL (fun u => F s2 z u) (allBits i)) _
      (fun z _ => tk_sum (fun u => F s2 z u) i t), sumL_mulL]
  exact Found.Owf10.mul_assoc' _ _ _

theorem blkU1 (Tz : List Bool -> List Bool -> List Bool -> List Bool -> Bool) (x : List Bool) (m j G C : Nat)
    (A2 Az : List (List Bool)) (h : j + 1 <= G) :
    sumL (fun U => sumL (fun s2 => sumL (fun z =>
        H1u (Tz s2 z) x (m + j) (G - (j + 1)) (tk (G - (j + 1)) U)) Az * C) A2) (allBits G) =
      pow2 (j + 1) * sumL (fun s2 => sumL (fun z => HY (Tz s2 z) x (m + j + 1) (G - (j + 1))) Az * C) A2 := by
  have e := sub_split G j h
  generalize G - (j + 1) = d at e
  rw [e, adv_blk (fun s2 z u => H1u (Tz s2 z) x (m + j) d u) A2 Az d (j + 1) C]
  refine congrArg (fun q => pow2 (j + 1) * q) (sumL_congr_mem _ _ _ (fun s2 _ => ?_))
  refine congrArg (fun q => q * C) (sumL_congr_mem _ _ _ (fun z _ => ?_))
  exact (HY_one_u (Tz s2 z) x (m + j) d).symm

theorem blkU0 (Tz : List Bool -> List Bool -> List Bool -> List Bool -> Bool) (x : List Bool) (m j G C : Nat)
    (A2 Az : List (List Bool)) (h : j + 1 <= G) :
    sumL (fun U => sumL (fun s2 => sumL (fun z =>
        H0u (Tz s2 z) x (m + j) (G - (j + 1)) (tk (G - (j + 1)) U)) Az * C) A2) (allBits G) =
      pow2 (j + 1) * sumL (fun s2 => sumL (fun z => HY (Tz s2 z) x (m + j) (G - j)) Az * C) A2 := by
  have e := sub_split G j h
  rw [sub_succ G j h]
  generalize G - (j + 1) = d at e
  rw [e, adv_blk (fun s2 z u => H0u (Tz s2 z) x (m + j) d u) A2 Az d (j + 1) C]
  refine congrArg (fun q => pow2 (j + 1) * q) (sumL_congr_mem _ _ _ (fun s2 _ => ?_))
  refine congrArg (fun q => q * C) (sumL_congr_mem _ _ _ (fun z _ => ?_))
  exact (HY_zero_u (Tz s2 z) x (m + j) d).symm

end Found.Owf386

#print axioms Found.Owf386.add_sub_l
#print axioms Found.Owf386.sub_split
#print axioms Found.Owf386.sub_succ
#print axioms Found.Owf386.sN_mulL
#print axioms Found.Owf386.sN_congr
#print axioms Found.Owf386.adv_blk
#print axioms Found.Owf386.blkU1
#print axioms Found.Owf386.blkU0
