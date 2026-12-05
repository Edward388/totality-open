/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 146. found/Owf146 -- the subset-sum hash as a left-to-right fold (T332L, the hash
  law, 1).

  The hash rT m w s (Owf20) XORs, from the right, the m-bit blocks of s chosen by w. A register
  machine reads w and s from the left, so the hash is rewritten as a fold with an accumulator:
    * xorL_assoc, xorL_nil_r, len_xorL_le, len_rT_le, xorL_zs: the truncating XOR of lists;
    * hF m A w s: the accumulator A is XORed with the next block of s when the next bit of w is
      set; the block is dropped in either case;
    * hF_xor: hF m A w s = xorL A (rT m w s) whenever |A| <= m;
    * hF_rT: hF m (zs m) w s = rT m w s, for all m, w, s (no length conditions);
    * len_hF: the accumulator never gets longer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf20

namespace Found.Owf146

open Found.Owf7 (xb)
open Found.Owf19 (xorL xb_assoc)
open Found.Owf20 (zs rT)

theorem xorL_nil_r : forall a : List Bool, xorL a [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem xorL_assoc : forall (a b c : List Bool), xorL (xorL a b) c = xorL a (xorL b c)
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, [] => rfl
  | [], _ :: _, _ :: _ => rfl
  | _ :: _, [], [] => rfl
  | _ :: _, [], _ :: _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, z :: c => by
    show xb (xb x y) z :: xorL (xorL a b) c = xb x (xb y z) :: xorL a (xorL b c)
    rw [xb_assoc, xorL_assoc a b c]

theorem len_xorL_le : forall (a b : List Bool), (xorL a b).length <= a.length
  | [], [] => Nat.le_refl 0
  | [], _ :: _ => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | _ :: a, _ :: b => Nat.succ_le_succ (len_xorL_le a b)

theorem len_xorL_le_r : forall (a b : List Bool), (xorL a b).length <= b.length
  | [], [] => Nat.le_refl 0
  | [], _ :: _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl 0
  | _ :: a, _ :: b => Nat.succ_le_succ (len_xorL_le_r a b)

theorem len_zs : forall m : Nat, (zs m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_zs m)

theorem len_rT_le (m : Nat) : forall (w s : List Bool), (rT m w s).length <= m
  | [], _ => Nat.le_of_eq (len_zs m)
  | true :: w, s => Nat.le_trans (len_xorL_le_r _ _) (len_rT_le m w (List.drop m s))
  | false :: w, s => len_rT_le m w (List.drop m s)

theorem xb_false_l (a : Bool) : xb false a = a := by
  cases a with
  | false => rfl
  | true => rfl

theorem xb_false_r (a : Bool) : xb a false = a := by
  cases a with
  | false => rfl
  | true => rfl

/-- XOR with zeros on the right, for an accumulator no longer than the zeros. -/
theorem xorL_zs_r : forall (m : Nat) (a : List Bool), a.length <= m -> xorL a (zs m) = a
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _ => rfl
  | m + 1, x :: a, h => by
    show xb x false :: xorL a (zs m) = x :: a
    rw [xb_false_r, xorL_zs_r m a (Nat.le_of_succ_le_succ h)]

theorem xorL_zs_l : forall (m : Nat) (a : List Bool), a.length <= m -> xorL (zs m) a = a
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _ => rfl
  | m + 1, x :: a, h => by
    show xb false x :: xorL (zs m) a = x :: a
    rw [xb_false_l, xorL_zs_l m a (Nat.le_of_succ_le_succ h)]

/-- The left-to-right fold. -/
def hF (m : Nat) : List Bool -> List Bool -> List Bool -> List Bool
  | A, [], _ => A
  | A, true :: w, s => hF m (xorL A (List.take m s)) w (List.drop m s)
  | A, false :: w, s => hF m A w (List.drop m s)

theorem hF_xor (m : Nat) : forall (w A s : List Bool), A.length <= m -> hF m A w s = xorL A (rT m w s)
  | [], A, _, h => (xorL_zs_r m A h).symm
  | true :: w, A, s, h => by
    show hF m (xorL A (List.take m s)) w (List.drop m s) = xorL A (xorL (List.take m s) (rT m w (List.drop m s)))
    rw [hF_xor m w _ _ (Nat.le_trans (len_xorL_le _ _) h), xorL_assoc]
  | false :: w, A, s, h => hF_xor m w A (List.drop m s) h

theorem hF_rT (m : Nat) (w s : List Bool) : hF m (zs m) w s = rT m w s := by
  rw [hF_xor m w (zs m) s (Nat.le_of_eq (len_zs m))]
  exact xorL_zs_l m _ (len_rT_le m w s)

theorem len_hF (m : Nat) : forall (w A s : List Bool), (hF m A w s).length <= A.length
  | [], _, _ => Nat.le_refl _
  | true :: w, _, _ => Nat.le_trans (len_hF m w _ _) (len_xorL_le _ _)
  | false :: w, A, s => len_hF m w A (List.drop m s)

end Found.Owf146

#print axioms Found.Owf146.xorL_nil_r
#print axioms Found.Owf146.xorL_assoc
#print axioms Found.Owf146.len_xorL_le
#print axioms Found.Owf146.len_xorL_le_r
#print axioms Found.Owf146.len_zs
#print axioms Found.Owf146.len_rT_le
#print axioms Found.Owf146.xb_false_l
#print axioms Found.Owf146.xb_false_r
#print axioms Found.Owf146.xorL_zs_r
#print axioms Found.Owf146.xorL_zs_l
#print axioms Found.Owf146.hF_xor
#print axioms Found.Owf146.hF_rT
#print axioms Found.Owf146.len_hF
