/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 106. found/Pnp106 -- a checker for rearranged sums (tool for the cutting planes
  interpolant; proof complexity ladder, step 2).

  The arithmetic of the interpolant adds several inequalities and rearranges sums of up to a
  dozen atoms. sL env [i1, ..., ik] is env i1 + (env i2 + ... + env ik), definitionally the
  right-nested sum, so a hypothesis written right-nested is already of this form. Two index
  lists with the same count of every index have equal sums; the counts are compared by a Bool
  function evaluated by rfl on concrete lists. Proved:
    * sL_cons, sL_app: the sum of a cons and of an append;
    * sumI_point: a bounded sum of an indicator picks one value;
    * sL_counts: a sum is the bounded sum of counts times values;
    * sL_perm: lists with the same counts (checked by sameC) have the same sum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp105

namespace Found.Pnp106

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp97 (sumI_add sumI_ext sumI_zero zero_mul')
open Found.Pnp98 (add_mul')
open Found.Pnp90 (allI allI_true)

def sL (env : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | [i] => env i
  | i :: j :: l => env i + sL env (j :: l)

def cnt (k : Nat) : List Nat -> Nat
  | [] => 0
  | i :: l => bv (Nat.beq i k) + cnt k l

def allLtB (K : Nat) : List Nat -> Bool
  | [] => true
  | i :: l => Nat.blt i K && allLtB K l

def sameC (K : Nat) (l1 l2 : List Nat) : Bool := allI (fun k => Nat.beq (cnt k l1) (cnt k l2)) K

theorem sL_cons (env : Nat -> Nat) (i : Nat) : forall l, sL env (i :: l) = env i + sL env l
  | [] => rfl
  | _ :: _ => rfl

theorem sL_app (env : Nat -> Nat) (l2 : List Nat) : forall l1, sL env (l1 ++ l2) = sL env l1 + sL env l2
  | [] => (Nat.zero_add _).symm
  | i :: l1 => by
    show sL env (i :: (l1 ++ l2)) = sL env (i :: l1) + sL env l2
    rw [sL_cons, sL_cons, sL_app env l2 l1, Nat.add_assoc]

theorem sumI_point (f : Nat -> Nat) (i : Nat) : forall K, i < K -> sumI (fun k => bv (Nat.beq i k) * f k) K = f i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | K + 1, h => by
    show sumI (fun k => bv (Nat.beq i k) * f k) K + bv (Nat.beq i K) * f K = f i
    cases Nat.lt_or_ge i K with
    | inl l =>
      rw [sumI_point f i K l, Found.Pnp2.beq_false_of_ne i K (fun e => by rw [e] at l; exact Nat.lt_irrefl K l)]
      show f i + 0 * f K = f i
      rw [zero_mul']
      rfl
    | inr r =>
      have e : i = K := Nat.le_antisymm (Nat.le_of_lt_succ h) r
      rw [e, Found.Pnp62.beq_refl]
      have z : sumI (fun k => bv (Nat.beq K k) * f k) K = 0 := by
        have t : forall k', k' <= K -> sumI (fun k => bv (Nat.beq K k) * f k) k' = 0 := by
          intro k'
          induction k' with
          | zero => intro _; rfl
          | succ k' ih =>
            intro hk
            show sumI _ k' + bv (Nat.beq K k') * f k' = 0
            rw [ih (Nat.le_of_succ_le hk), Found.Pnp2.beq_false_of_ne K k' (fun x => by rw [x] at hk; exact Nat.lt_irrefl k' hk)]
            show 0 + 0 * f k' = 0
            rw [zero_mul']
        exact t K (Nat.le_refl K)
      rw [z]
      show 0 + 1 * f K = f K
      rw [Nat.one_mul, Nat.zero_add]

theorem allLt_head {K i : Nat} {l : List Nat} (h : allLtB K (i :: l) = true) : i < K :=
  Found.Pnp90.blt_lt i K (Found.Pnp62.and_l h)

theorem allLt_tail {K i : Nat} {l : List Nat} (h : allLtB K (i :: l) = true) : allLtB K l = true :=
  Found.Pnp62.and_r h

theorem sL_counts (env : Nat -> Nat) (K : Nat) : forall l, allLtB K l = true -> sL env l = sumI (fun k => cnt k l * env k) K
  | [], _ => by
    show 0 = sumI (fun k => 0 * env k) K
    rw [sumI_ext _ (fun _ => 0) (fun k => zero_mul' _) K, sumI_zero]
  | i :: l, h => by
    rw [sL_cons, sL_counts env K l (allLt_tail h)]
    show env i + sumI (fun k => cnt k l * env k) K = sumI (fun k => (bv (Nat.beq i k) + cnt k l) * env k) K
    rw [sumI_ext _ (fun k => bv (Nat.beq i k) * env k + cnt k l * env k) (fun k => add_mul' _ _ _) K, sumI_add,
      sumI_point env i K (allLt_head h)]

theorem sumI_ext_lt (f g : Nat -> Nat) : forall K, (forall k, k < K -> f k = g k) -> sumI f K = sumI g K
  | 0, _ => rfl
  | K + 1, h => by
    show sumI f K + f K = sumI g K + g K
    rw [sumI_ext_lt f g K (fun k hk => h k (Nat.lt_succ_of_lt hk)), h K (Nat.lt_succ_self K)]

theorem sL_perm (env : Nat -> Nat) (K : Nat) (l1 l2 : List Nat) (h1 : allLtB K l1 = true) (h2 : allLtB K l2 = true)
    (hc : sameC K l1 l2 = true) : sL env l1 = sL env l2 := by
  rw [sL_counts env K l1 h1, sL_counts env K l2 h2]
  refine sumI_ext_lt _ _ K ?_
  intro k hk
  show cnt k l1 * env k = cnt k l2 * env k
  rw [Found.Pnp2.beq_eq _ _ (allI_true _ K hc k hk)]

/-- A test: x + (y + z) + (u + v) = v + (z + (x + (u + y))). -/
theorem sL_test (x y z u v : Nat) : (x + (y + z)) + (u + v) = v + (z + (x + (u + y))) := by
  have e := sL_perm (Found.Pnp102.nth0 [x, y, z, u, v]) 5 ([0, 1, 2] ++ [3, 4]) [4, 2, 0, 3, 1] rfl rfl rfl
  rw [sL_app] at e
  exact e

end Found.Pnp106

#print axioms Found.Pnp106.sL_cons
#print axioms Found.Pnp106.sL_app
#print axioms Found.Pnp106.sumI_point
#print axioms Found.Pnp106.allLt_head
#print axioms Found.Pnp106.allLt_tail
#print axioms Found.Pnp106.sL_counts
#print axioms Found.Pnp106.sumI_ext_lt
#print axioms Found.Pnp106.sL_perm
#print axioms Found.Pnp106.sL_test
