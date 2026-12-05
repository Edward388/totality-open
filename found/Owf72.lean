/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 72. found/Owf72 -- the layer decomposition: every sum over the n-bit strings is the
  sum of its restrictions to the layers Lay f n c, c = 0, ..., 2^n.

    * sumN: sums over 0..C;
    * beq_self, beq_lt, beq_gt: Nat.beq on equal and different numbers;
    * pick_N: summing the indicator [a = c] G over c <= C gives G when a <= C;
    * count_le_all, pc_le: a count is at most the length; the preimage count is at most 2^n;
    * sumN_swap, layer_sum: the decomposition.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf71

namespace Found.Owf72

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf55 (sumL_filt)
open Found.Owf71 (pc Lay)

def sumN (F : Nat -> Nat) : Nat -> Nat
  | 0 => F 0
  | C + 1 => sumN F C + F (C + 1)

theorem beq_self : forall a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_lt : forall (a b : Nat), a < b -> Nat.beq a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => beq_lt a b (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : forall (a b : Nat), b < a -> Nat.beq a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => beq_gt a b (Nat.lt_of_succ_lt_succ h)

theorem sumN_zero (a G : Nat) : forall C, C < a -> sumN (fun c => bv (Nat.beq a c) * G) C = 0
  | 0, h => by
    show bv (Nat.beq a 0) * G = 0
    rw [beq_gt a 0 h]
    exact Nat.zero_mul G
  | C + 1, h => by
    show sumN (fun c => bv (Nat.beq a c) * G) C + bv (Nat.beq a (C + 1)) * G = 0
    rw [sumN_zero a G C (Nat.lt_trans (Nat.lt_succ_self C) h), beq_gt a (C + 1) h]
    show 0 + 0 * G = 0
    rw [Nat.zero_mul]

theorem pick_N (a G : Nat) : forall C, a <= C -> sumN (fun c => bv (Nat.beq a c) * G) C = G
  | 0, h => by
    cases h
    show bv (Nat.beq 0 0) * G = G
    exact Nat.one_mul G
  | C + 1, h => by
    show sumN (fun c => bv (Nat.beq a c) * G) C + bv (Nat.beq a (C + 1)) * G = G
    cases Nat.lt_or_ge C a with
    | inl hlt =>
      have ha : a = C + 1 := Nat.le_antisymm h hlt
      rw [sumN_zero a G C hlt, ha, beq_self]
      show 0 + 1 * G = G
      rw [Nat.zero_add, Nat.one_mul]
    | inr hge =>
      rw [pick_N a G C hge, beq_lt a (C + 1) (Nat.lt_succ_of_le hge)]
      show G + 0 * G = G
      rw [Nat.zero_mul]
      rfl

theorem count_le_all (g : List Bool -> Bool) (A : List (List Bool)) : count g A <= count (fun _ => true) A := by
  rw [← sumL_bv, ← sumL_bv]
  refine sumL_mono _ _ _ (fun x _ => ?_)
  cases g x with
  | false => exact Nat.zero_le _
  | true => exact Nat.le_refl _

theorem pc_le (f : List Bool -> List Bool) (n : Nat) (x : List Bool) : pc f n x <= pow2 n := by
  have h := count_le_all (fun x' => beqL (f x') (f x)) (allBits n)
  rw [Found.Owf6.count_const] at h
  exact Nat.le_trans h (Nat.le_of_eq (Nat.one_mul _))

theorem sumN_swap (F : Nat -> List Bool -> Nat) (A : List (List Bool)) : forall C,
    sumN (fun c => sumL (fun x => F c x) A) C = sumL (fun x => sumN (fun c => F c x) C) A
  | 0 => rfl
  | C + 1 => by
    show sumN (fun c => sumL (fun x => F c x) A) C + sumL (fun x => F (C + 1) x) A =
      sumL (fun x => sumN (fun c => F c x) C + F (C + 1) x) A
    rw [sumN_swap F A C, sumL_add]

/-- The layer decomposition of a sum over all n-bit strings. -/
theorem layer_sum (f : List Bool -> List Bool) (n : Nat) (g : List Bool -> Nat) :
    sumN (fun c => sumL g (Lay f n c)) (pow2 n) = sumL g (allBits n) := by
  have e1 : forall c, sumL g (Lay f n c) = sumL (fun x => bv (Nat.beq (pc f n x) c) * g x) (allBits n) :=
    fun c => sumL_filt _ g _
  have e2 : sumN (fun c => sumL g (Lay f n c)) (pow2 n) =
      sumN (fun c => sumL (fun x => bv (Nat.beq (pc f n x) c) * g x) (allBits n)) (pow2 n) := by
    have h : forall C, sumN (fun c => sumL g (Lay f n c)) C =
        sumN (fun c => sumL (fun x => bv (Nat.beq (pc f n x) c) * g x) (allBits n)) C := by
      intro C
      induction C with
      | zero => exact e1 0
      | succ C ih =>
        show sumN (fun c => sumL g (Lay f n c)) C + sumL g (Lay f n (C + 1)) =
          sumN (fun c => sumL (fun x => bv (Nat.beq (pc f n x) c) * g x) (allBits n)) C +
            sumL (fun x => bv (Nat.beq (pc f n x) (C + 1)) * g x) (allBits n)
        rw [ih, e1]
    exact h _
  rw [e2, sumN_swap (fun c x => bv (Nat.beq (pc f n x) c) * g x)]
  exact sumL_congr _ _ (fun x => pick_N (pc f n x) (g x) (pow2 n) (pc_le f n x)) _

end Found.Owf72

#print axioms Found.Owf72.beq_self
#print axioms Found.Owf72.beq_lt
#print axioms Found.Owf72.beq_gt
#print axioms Found.Owf72.sumN_zero
#print axioms Found.Owf72.pick_N
#print axioms Found.Owf72.count_le_all
#print axioms Found.Owf72.pc_le
#print axioms Found.Owf72.sumN_swap
#print axioms Found.Owf72.layer_sum
