/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 71. found/Owf71 -- the layers of a general function: Lay f n c is the list of n-bit
  strings with exactly c preimages under f. Each layer has no repetitions, its elements have
  length n, and inside the layer every element has exactly c preimages (RegS of piece 69), so the
  layered bounds of pieces 68--70 apply to it.

    * beq_true: Nat.beq a b = true gives a = b;
    * pc, Lay, len_Lay, flat_Lay, reg_Lay: the layers and their properties.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf70

namespace Found.Owf71

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count beqL)
open Found.Owf35 (Flat)
open Found.Owf55 (filt count_filt InL_filt)
open Found.Owf68 (InL_filt_p flat_filt)
open Found.Owf69 (RegS)

theorem beq_true : forall (a b : Nat), Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true a b h)

/-- The preimage count of x among the n-bit strings. -/
def pc (f : List Bool -> List Bool) (n : Nat) (x : List Bool) : Nat :=
  count (fun x' => beqL (f x') (f x)) (allBits n)

def Lay (f : List Bool -> List Bool) (n c : Nat) : List (List Bool) :=
  filt (fun x => Nat.beq (pc f n x) c) (allBits n)

theorem len_Lay (f : List Bool -> List Bool) (n c : Nat) : forall x, InL x (Lay f n c) -> x.length = n :=
  fun x hx => allBits_len n x (InL_filt _ x _ hx)

theorem flat_Lay (f : List Bool -> List Bool) (n c : Nat) : Flat (Lay f n c) := flat_filt _ n

theorem reg_Lay (f : List Bool -> List Bool) (n c : Nat) : RegS f (Lay f n c) c := by
  intro x hx
  have hp : Nat.beq (pc f n x) c = true := InL_filt_p _ x _ hx
  have hpc : pc f n x = c := beq_true _ _ hp
  show count (fun x' => beqL (f x') (f x)) (filt (fun x => Nat.beq (pc f n x) c) (allBits n)) = c
  rw [count_filt]
  rw [Found.Owf3.count_ext _ (fun x' => beqL (f x') (f x)) (fun x' => by
    cases e : beqL (f x') (f x) with
    | false => cases Nat.beq (pc f n x') c with
      | false => rfl
      | true => rfl
    | true =>
      have hq : pc f n x' = pc f n x := by
        show count (fun x'' => beqL (f x'') (f x')) (allBits n) = count (fun x'' => beqL (f x'') (f x)) (allBits n)
        rw [Found.Owf2.beqL_eq _ _ e]
      rw [hq, hp]
      rfl)]
  exact hpc

end Found.Owf71

#print axioms Found.Owf71.beq_true
#print axioms Found.Owf71.len_Lay
#print axioms Found.Owf71.flat_Lay
#print axioms Found.Owf71.reg_Lay
