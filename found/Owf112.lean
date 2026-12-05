/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 112. found/Owf112 -- block sums over groups: t = L * G blocks read as G groups of L
  blocks give the same block sum, and bl K (L * G) = bl (bl K L) G.  (So the grouped Chernoff
  bound, stated over groups, applies to the flat windows of pieces 101-103.)
    * succ_add', tk_tk, dp_tk, dp_dp, dp_zero: prefix/suffix algebra;
    * bsum_split: a block sum over a + b blocks splits at the first a blocks;
    * bl_add, bl_grp: lengths; bsum_grp: the grouped sum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf111

namespace Found.Owf112

open Found.Owf37 (tk dp)
open Found.Owf83 (bl bsum)

theorem succ_add' (a : Nat) : forall b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add' a b)

theorem tk_zero : forall w : List Bool, tk 0 w = []
  | [] => rfl
  | _ :: _ => rfl

theorem tk_tk : forall (N X : Nat) (w : List Bool), tk N (tk (N + X) w) = tk N w
  | 0, _, w => by rw [tk_zero, tk_zero]
  | N + 1, X, [] => by
    rw [succ_add']
    rfl
  | N + 1, X, b :: l => by
    rw [succ_add']
    show b :: tk N (tk (N + X) l) = b :: tk N l
    rw [tk_tk N X l]

theorem dp_zero : forall w : List Bool, dp 0 w = w
  | [] => rfl
  | _ :: _ => rfl

theorem dp_tk : forall (N X : Nat) (w : List Bool), dp N (tk (N + X) w) = tk X (dp N w)
  | 0, X, w => by rw [dp_zero, dp_zero, Nat.zero_add]
  | N + 1, X, [] => by
    rw [succ_add']
    show dp (N + 1) [] = tk X []
    cases X <;> rfl
  | N + 1, X, b :: l => by
    rw [succ_add']
    show dp N (tk (N + X) l) = tk X (dp N l)
    exact dp_tk N X l

theorem dp_dp : forall (N X : Nat) (w : List Bool), dp (N + X) w = dp X (dp N w)
  | 0, X, w => by rw [dp_zero, Nat.zero_add]
  | N + 1, X, [] => by
    rw [succ_add']
    show (dp (N + X + 1) [] : List Bool) = dp X []
    cases X <;> rfl
  | N + 1, X, b :: l => by
    rw [succ_add']
    show dp (N + X) l = dp X (dp N l)
    exact dp_dp N X l

theorem bsum_split (K : Nat) (g : List Bool -> Nat) : forall (a b : Nat) (w : List Bool),
    bsum K g (a + b) w = bsum K g a (tk (bl K a) w) + bsum K g b (dp (bl K a) w)
  | 0, b, w => by
    rw [Nat.zero_add]
    show bsum K g b w = 0 + bsum K g b (dp 0 w)
    rw [dp_zero, Nat.zero_add]
  | a + 1, b, w => by
    rw [succ_add']
    show g (tk K w) + bsum K g (a + b) (dp K w) =
      bsum K g (a + 1) (tk (K + bl K a) w) + bsum K g b (dp (K + bl K a) w)
    rw [bsum_split K g a b (dp K w)]
    show g (tk K w) + (bsum K g a (tk (bl K a) (dp K w)) + bsum K g b (dp (bl K a) (dp K w))) =
      (g (tk K (tk (K + bl K a) w)) + bsum K g a (dp K (tk (K + bl K a) w))) + bsum K g b (dp (K + bl K a) w)
    rw [tk_tk, dp_tk, dp_dp, Nat.add_assoc]

theorem bl_add (K a : Nat) : forall b, bl K (a + b) = bl K a + bl K b
  | 0 => rfl
  | b + 1 => by
    show K + bl K (a + b) = bl K a + (K + bl K b)
    rw [bl_add K a b]
    generalize bl K a = x
    generalize bl K b = y
    lib_nat

theorem bl_grp (K L : Nat) : forall G, bl K (L * G) = bl (bl K L) G
  | 0 => rfl
  | G + 1 => by
    show bl K (L * G + L) = bl K L + bl (bl K L) G
    rw [bl_add, bl_grp K L G, Nat.add_comm]

theorem bsum_grp (K L : Nat) (g : List Bool -> Nat) : forall (G : Nat) (w : List Bool),
    bsum K g (L * G) w = bsum (bl K L) (fun v => bsum K g L v) G w
  | 0, _ => rfl
  | G + 1, w => by
    show bsum K g (L * G + L) w = bsum K g L (tk (bl K L) w) + bsum (bl K L) (fun v => bsum K g L v) G (dp (bl K L) w)
    rw [Nat.add_comm (L * G) L, bsum_split K g L (L * G) w, bsum_grp K L g G (dp (bl K L) w)]

end Found.Owf112

#print axioms Found.Owf112.succ_add'
#print axioms Found.Owf112.tk_zero
#print axioms Found.Owf112.tk_tk
#print axioms Found.Owf112.dp_zero
#print axioms Found.Owf112.dp_tk
#print axioms Found.Owf112.dp_dp
#print axioms Found.Owf112.bsum_split
#print axioms Found.Owf112.bl_add
#print axioms Found.Owf112.bl_grp
#print axioms Found.Owf112.bsum_grp
