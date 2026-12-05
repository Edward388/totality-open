/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 13. found/Owf13 -- block strings for Yao's amplification: an m-tuple of n-bit
  strings is a string of length n m, the direct product applies f block by block.

    * len_app', take_app_le, drop_app_le, len_drop: lists (hand proofs);
    * Fimg n f m s: f applied to the m blocks of length n of s, concatenated;
    * Fimg_app: for r of length n i, Fimg (i + j) (r ++ w) = Fimg i r ++ Fimg j w;
    * allB n g m s: every block of s passes g;
    * count_blocks: the strings of length n m all of whose blocks pass g number
      (count of g on n-bit strings)^m;
    * count3: counting over strings r ++ (x ++ w) with |r| = n i, |x| = n, |w| = n j is a double
      sum over r and x of a count over w.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf12

namespace Found.Owf13

open Found.Pnp8 (allBits)
open Found.Owf1 (count count_all)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_congr mul_comm')

theorem len_app' : forall (r s : List Bool), (r ++ s).length = r.length + s.length
  | [], s => (Nat.zero_add _).symm
  | _ :: r, s => by
    show (r ++ s).length + 1 = r.length + 1 + s.length
    rw [len_app' r s, Nat.add_right_comm]

theorem take_app_le : forall (k : Nat) (r s : List Bool), k <= r.length -> List.take k (r ++ s) = List.take k r
  | 0, _, _, _ => rfl
  | k + 1, [], _, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, x :: r, s, h => congrArg (x :: ·) (take_app_le k r s (Nat.le_of_succ_le_succ h))

theorem drop_app_le : forall (k : Nat) (r s : List Bool), k <= r.length -> List.drop k (r ++ s) = List.drop k r ++ s
  | 0, _, _, _ => rfl
  | k + 1, [], _, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, _ :: r, s, h => drop_app_le k r s (Nat.le_of_succ_le_succ h)

theorem len_drop : forall (k : Nat) (r : List Bool) (l : Nat), r.length = k + l -> (List.drop k r).length = l
  | 0, r, l, h => by rw [Nat.zero_add] at h; exact h
  | k + 1, [], l, h => by
    rw [Nat.add_right_comm] at h
    exact absurd h (fun e => Nat.noConfusion e)
  | k + 1, _ :: r, l, h => by
    have h' : r.length + 1 = k + l + 1 := by rw [Nat.add_right_comm] at h; exact h
    exact len_drop k r l (Nat.succ.inj h')

def Fimg (n : Nat) (f : List Bool -> List Bool) : Nat -> List Bool -> List Bool
  | 0, _ => []
  | m + 1, s => f (List.take n s) ++ Fimg n f m (List.drop n s)

theorem app_assoc' : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

theorem Fimg_app (n : Nat) (f : List Bool -> List Bool) (j : Nat) (w : List Bool) : forall (i : Nat) (r : List Bool),
    r.length = n * i -> Fimg n f (i + j) (r ++ w) = Fimg n f i r ++ Fimg n f j w
  | 0, r, h => by
    cases r with
    | nil => rw [Nat.zero_add]; rfl
    | cons x r => exact absurd h (fun e => Nat.noConfusion e)
  | i + 1, r, h => by
    have hl : n <= r.length := by rw [h]; exact Nat.le_add_left n (n * i)
    have hd : (List.drop n r).length = n * i := len_drop n r (n * i) (Eq.trans h (Nat.add_comm (n * i) n))
    rw [Nat.succ_add]
    show f (List.take n (r ++ w)) ++ Fimg n f (i + j) (List.drop n (r ++ w)) =
      (f (List.take n r) ++ Fimg n f i (List.drop n r)) ++ Fimg n f j w
    rw [take_app_le n r w hl, drop_app_le n r w hl, Fimg_app n f j w i _ hd, app_assoc']

def allB (n : Nat) (g : List Bool -> Bool) : Nat -> List Bool -> Bool
  | 0, _ => true
  | m + 1, s => g (List.take n s) && allB n g m (List.drop n s)

theorem and_true_r' (a : Bool) : (a && true) = a := Found.Owf3.and_true' a

theorem count_blocks (n : Nat) (g : List Bool -> Bool) : forall m,
    count (allB n g m) (allBits (n * m)) = count g (allBits n) ^ m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show count (allB n g (m + 1)) (allBits (n * m + n)) = count g (allBits n) ^ m * count g (allBits n)
    rw [Nat.add_comm (n * m) n, count_split (n * m) n]
    have e : forall x : List Bool, x.length = n -> count (fun s => allB n g (m + 1) (x ++ s)) (allBits (n * m)) =
        count g (allBits n) ^ m * Found.Owf2.bv (g x) := by
      intro x hx
      cases eg : g x with
      | false =>
        rw [Found.Owf2.count_zero _ (fun s => by
          show (g (List.take n (x ++ s)) && allB n g m (List.drop n (x ++ s))) = false
          rw [take_app_le n x s (Nat.le_of_eq hx.symm)]
          have tx : List.take n x = x := by
            rw [← hx]; exact take_all x
          rw [tx, eg]; rfl)]
        exact (Nat.mul_zero _).symm
      | true =>
        rw [Found.Owf3.count_ext _ (allB n g m) (fun s => by
          show (g (List.take n (x ++ s)) && allB n g m (List.drop n (x ++ s))) = allB n g m s
          rw [take_app_le n x s (Nat.le_of_eq hx.symm), drop_app_le n x s (Nat.le_of_eq hx.symm)]
          have tx : List.take n x = x := by
            rw [← hx]; exact take_all x
          have dx : List.drop n x = [] := by
            rw [← hx]; exact drop_all x
          rw [tx, dx, eg]; rfl), ih]
        exact (Nat.mul_one _).symm
    refine Eq.trans (sumL_congr_mem _ _ (allBits n) (fun x hx => e x (Found.Pnp8.allBits_len n x hx))) ?_
    rw [sumL_mulL, Found.Owf10.sumL_bv, mul_comm']
where
  take_all : forall x : List Bool, List.take x.length x = x
    | [] => rfl
    | b :: x => congrArg (b :: ·) (take_all x)
  drop_all : forall x : List Bool, List.drop x.length x = []
    | [] => rfl
    | _ :: x => drop_all x
  sumL_congr_mem (f g : List Bool -> Nat) : forall A : List (List Bool),
      (forall x, Found.Pnp8.InL x A -> f x = g x) -> sumL f A = sumL g A
    | [], _ => rfl
    | x :: A, h => by
      show sumL f A + f x = sumL g A + g x
      rw [sumL_congr_mem f g A (fun y hy => h y (Or.inr hy)), h x (Or.inl rfl)]
  sumL_mulL (c : Nat) (f : List Bool -> Nat) : forall A : List (List Bool),
      sumL (fun r => c * f r) A = c * sumL f A
    | [] => rfl
    | x :: A => by
      show sumL (fun r => c * f r) A + c * f x = c * (sumL f A + f x)
      rw [sumL_mulL c f A, Nat.mul_add]

/-- Counting over r ++ (x ++ w): a double sum over r and x of a count over w. -/
theorem count3 (a b c : Nat) (h : List Bool -> Bool) :
    count h (allBits (a + (b + c))) =
      sumL (fun r => sumL (fun x => count (fun w => h (r ++ (x ++ w))) (allBits c)) (allBits b)) (allBits a) := by
  rw [count_split]
  exact sumL_congr _ _ (fun r => count_split c b (fun s => h (r ++ s))) (allBits a)

end Found.Owf13

#print axioms Found.Owf13.len_app'
#print axioms Found.Owf13.take_app_le
#print axioms Found.Owf13.drop_app_le
#print axioms Found.Owf13.len_drop
#print axioms Found.Owf13.app_assoc'
#print axioms Found.Owf13.Fimg_app
#print axioms Found.Owf13.and_true_r'
#print axioms Found.Owf13.count_blocks
#print axioms Found.Owf13.count_blocks.take_all
#print axioms Found.Owf13.count_blocks.drop_all
#print axioms Found.Owf13.count_blocks.sumL_congr_mem
#print axioms Found.Owf13.count_blocks.sumL_mulL
#print axioms Found.Owf13.count3
