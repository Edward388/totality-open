/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 6. found/Owf6 -- the counting core of the Liu--Pass converse (average-case
  hardness of time-bounded description complexity gives a weak one-way function).

  The candidate function reads a level k and a string d and outputs (k, out (take k d)), where
  out d is what the decoder prints from the description d. An inverter at level k only sees the
  output, so whether it succeeds on d depends on out (take k d) alone: a test g on outputs.
  If a string x of length n is "bad at level k" (g x = true) and has a description p of length
  k (out p = x), then every input p ++ q fails. Counting with multiplicity:
    * count_take: count (h o take k) over strings of length k + j = count h (length k) * 2^j;
    * level_bound: #{x of length n : g x} * 2^j <= #{d of length k + j : g (out (take k d))}
      when every counted x has a description of length k (Owf2.image_count);
    * any_count: a string bad at some level below K is counted at most once per level
      (union bound);
    * bad_bound: #{x of length n bad at some level below K} * 2^J is at most the sum over the
      levels k < K of the failing inputs of length k + J.
  So an inverter failing on few inputs leaves few strings whose description threshold the
  natural decider (try every level, check the answer) gets wrong.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf5

namespace Found.Owf6

open Found.Pnp8 (mapC allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_app count_mapC count_all)
open Found.Owf2 (bv count_zero count_le_add bv_or count_le_one image_count)
open Found.Owf3 (add_mul')

/-- Sum of h i for i < k. -/
def sumI (h : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumI h k + h k

theorem count_const (b : Bool) : forall j, count (fun _ => b) (allBits j) = bv b * pow2 j := by
  intro j
  cases b with
  | true =>
    rw [count_all j (fun _ => true) (fun _ _ => rfl)]
    exact (Nat.one_mul _).symm
  | false =>
    rw [count_zero (fun _ => false) (fun _ => rfl)]
    exact (Nat.zero_mul _).symm

theorem count_take (j : Nat) : forall (k : Nat) (h : List Bool -> Bool),
    count (fun d => h (List.take k d)) (allBits (k + j)) = count h (allBits k) * pow2 j := by
  intro k
  induction k with
  | zero =>
    intro h
    rw [Nat.zero_add]
    show count (fun _ => h []) (allBits j) = (0 + bv (h [])) * pow2 j
    rw [count_const, Nat.zero_add]
  | succ k ih =>
    intro h
    rw [Nat.succ_add]
    show count (fun d => h (List.take (k + 1) d)) (mapC false (allBits (k + j)) ++ mapC true (allBits (k + j))) =
      count h (mapC false (allBits k) ++ mapC true (allBits k)) * pow2 j
    rw [count_app, count_app, count_mapC, count_mapC, count_mapC, count_mapC, add_mul']
    exact Eq.trans (congrArg (· + count (fun x => h (List.take (k + 1) (true :: x))) (allBits (k + j)))
      (ih (fun p => h (false :: p)))) (congrArg (count (fun x => h (false :: x)) (allBits k) * pow2 j + ·)
      (ih (fun p => h (true :: p))))

/-- Bad strings with descriptions of length k give failing inputs of length k + j. -/
theorem level_bound (out : List Bool -> List Bool) (g : List Bool -> Bool) (n k j : Nat)
    (hpre : forall x, g x = true -> Exists fun p => p.length = k /\ out p = x) :
    count g (allBits n) * pow2 j <= count (fun d => g (out (List.take k d))) (allBits (k + j)) := by
  rw [count_take j k (fun p => g (out p))]
  exact Nat.mul_le_mul_right _ (image_count out g k (allBits n) (count_le_one n) hpre)

/-- Bad at some level below K. -/
def anyK (gs : Nat -> List Bool -> Bool) (x : List Bool) : Nat -> Bool
  | 0 => false
  | k + 1 => anyK gs x k || gs k x

theorem any_count (gs : Nat -> List Bool -> Bool) (A : List (List Bool)) : forall K,
    count (fun x => anyK gs x K) A <= sumI (fun k => count (gs k) A) K
  | 0 => Nat.le_of_eq (count_zero _ (fun _ => rfl) A)
  | K + 1 => by
    refine Nat.le_trans (count_le_add _ (fun x => anyK gs x K) (gs K) (fun u => bv_or _ _) A) ?_
    exact Nat.add_le_add_right (any_count gs A K) _

theorem bad_bound (out : List Bool -> List Bool) (gs : Nat -> List Bool -> Bool) (n J : Nat)
    (hpre : forall k x, gs k x = true -> Exists fun p => p.length = k /\ out p = x) : forall K,
    count (fun x => anyK gs x K) (allBits n) * pow2 J <=
      sumI (fun k => count (fun d => gs k (out (List.take k d))) (allBits (k + J))) K := by
  intro K
  refine Nat.le_trans (Nat.mul_le_mul_right _ (any_count gs (allBits n) K)) ?_
  induction K with
  | zero => exact Nat.le_of_eq (Nat.zero_mul _)
  | succ K ih =>
    show (sumI (fun k => count (gs k) (allBits n)) K + count (gs K) (allBits n)) * pow2 J <= _
    rw [add_mul']
    exact Nat.add_le_add ih (level_bound out (gs K) n K J (hpre K))

end Found.Owf6

#print axioms Found.Owf6.count_const
#print axioms Found.Owf6.count_take
#print axioms Found.Owf6.level_bound
#print axioms Found.Owf6.any_count
#print axioms Found.Owf6.bad_bound
