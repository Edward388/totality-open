/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 8. found/Owf8 -- counting tools for the hybrid argument: counts over concatenated
  strings, the telescoping sum, and a largest term at least the average.

    * sumL f A: the sum of f over a list of strings (same shape as Owf1.count);
    * count_split: counting h over strings of length a + b is summing, over prefixes r of
      length a, the counts of h (r ++ s) over suffixes s of length b;
    * tele: sum_{i<k} H i + H k = H 0 + sum_{i<k} H (i + 1);
    * argmaxI, sumI_le_max: some i < k has sum_{j<k} f j <= k * f i (k >= 1);
    * argmaxL, sumL_le_max: some r in a nonempty list A has sumL f A <= |A| * f r, with
      |allBits a| = 2^a (len_allBits).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf7

namespace Found.Owf8

open Found.Pnp8 (mapC allBits InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_app count_mapC count_all)
open Found.Owf3 (add_mul')
open Found.Owf6 (sumI)

def sumL (f : List Bool -> Nat) : List (List Bool) -> Nat
  | [] => 0
  | x :: A => sumL f A + f x

theorem sumL_app (f : List Bool -> Nat) (B : List (List Bool)) : forall A, sumL f (A ++ B) = sumL f A + sumL f B
  | [] => (Nat.zero_add _).symm
  | x :: A => by
    show sumL f (A ++ B) + f x = sumL f A + f x + sumL f B
    rw [sumL_app f B A, Nat.add_right_comm]

theorem sumL_mapC (f : List Bool -> Nat) (b : Bool) : forall A, sumL f (mapC b A) = sumL (fun x => f (b :: x)) A
  | [] => rfl
  | x :: A => by
    show sumL f (mapC b A) + f (b :: x) = sumL (fun x => f (b :: x)) A + f (b :: x)
    rw [sumL_mapC f b A]

theorem count_split (b : Nat) : forall (a : Nat) (h : List Bool -> Bool),
    count h (allBits (a + b)) = sumL (fun r => count (fun s => h (r ++ s)) (allBits b)) (allBits a) := by
  intro a
  induction a with
  | zero =>
    intro h
    rw [Nat.zero_add]
    exact (Nat.zero_add _).symm
  | succ a ih =>
    intro h
    rw [Nat.succ_add]
    show count h (mapC false (allBits (a + b)) ++ mapC true (allBits (a + b))) =
      sumL (fun r => count (fun s => h (r ++ s)) (allBits b)) (mapC false (allBits a) ++ mapC true (allBits a))
    rw [count_app, count_mapC, count_mapC, sumL_app, sumL_mapC, sumL_mapC,
      ih (fun x => h (false :: x)), ih (fun x => h (true :: x))]
    rfl

theorem tele (H : Nat -> Nat) : forall k, sumI H k + H k = H 0 + sumI (fun i => H (i + 1)) k
  | 0 => Nat.zero_add _
  | k + 1 => by
    show sumI H k + H k + H (k + 1) = H 0 + (sumI (fun i => H (i + 1)) k + H (k + 1))
    rw [tele H k, Nat.add_assoc]

theorem argmaxI (f : Nat -> Nat) (k : Nat) : Exists fun i => i <= k /\ forall j, j <= k -> f j <= f i := by
  induction k with
  | zero =>
    refine Exists.intro 0 (And.intro (Nat.le_refl 0) (fun j hj => ?_))
    rw [Nat.le_antisymm hj (Nat.zero_le j)]
    exact Nat.le_refl _
  | succ k ih =>
    cases ih with
    | intro i hi =>
      cases Nat.lt_or_ge (f i) (f (k + 1)) with
      | inl hl =>
        refine Exists.intro (k + 1) (And.intro (Nat.le_refl _) (fun j hj => ?_))
        cases Nat.lt_or_ge j (k + 1) with
        | inl hj' => exact Nat.le_trans (hi.2 j (Nat.le_of_lt_succ hj')) (Nat.le_of_lt hl)
        | inr hj' =>
          rw [Nat.le_antisymm hj hj']
          exact Nat.le_refl _
      | inr hr =>
        refine Exists.intro i (And.intro (Nat.le_trans hi.1 (Nat.le_succ k)) (fun j hj => ?_))
        cases Nat.lt_or_ge j (k + 1) with
        | inl hj' => exact hi.2 j (Nat.le_of_lt_succ hj')
        | inr hj' =>
          rw [Nat.le_antisymm hj hj']
          exact hr

theorem sumI_le_const (f : Nat -> Nat) (c : Nat) : forall k, (forall j, j < k -> f j <= c) -> sumI f k <= k * c
  | 0, _ => Nat.le_of_eq (Nat.zero_mul c).symm
  | k + 1, h => by
    show sumI f k + f k <= (k + 1) * c
    rw [add_mul', Nat.one_mul]
    exact Nat.add_le_add (sumI_le_const f c k (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))))
      (h k (Nat.lt_succ_self k))

theorem sumI_le_max (f : Nat -> Nat) (k : Nat) (hk : 1 <= k) :
    Exists fun i => i < k /\ sumI f k <= k * f i := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k =>
    cases argmaxI f k with
    | intro i hi =>
      exact Exists.intro i (And.intro (Nat.lt_succ_of_le hi.1)
        (sumI_le_const f (f i) (k + 1) (fun j hj => hi.2 j (Nat.le_of_lt_succ hj))))

theorem argmaxL (f : List Bool -> Nat) : forall (x : List Bool) (A : List (List Bool)),
    Exists fun r => InL r (x :: A) /\ forall r', InL r' (x :: A) -> f r' <= f r
  | x, [] => Exists.intro x (And.intro (Or.inl rfl) (fun r' h => by
      cases h with
      | inl e => rw [e]; exact Nat.le_refl _
      | inr h' => exact absurd h' id))
  | x, y :: A => by
    cases argmaxL f y A with
    | intro r hr =>
      cases Nat.lt_or_ge (f r) (f x) with
      | inl hl =>
        refine Exists.intro x (And.intro (Or.inl rfl) (fun r' h => ?_))
        cases h with
        | inl e => rw [e]; exact Nat.le_refl _
        | inr h' => exact Nat.le_trans (hr.2 r' h') (Nat.le_of_lt hl)
      | inr hg =>
        refine Exists.intro r (And.intro (Or.inr hr.1) (fun r' h => ?_))
        cases h with
        | inl e => rw [e]; exact hg
        | inr h' => exact hr.2 r' h'

theorem sumL_le_const (f : List Bool -> Nat) (c : Nat) : forall A : List (List Bool),
    (forall r, InL r A -> f r <= c) -> sumL f A <= count (fun _ => true) A * c
  | [], _ => Nat.le_of_eq (Nat.zero_mul c).symm
  | x :: A, h => by
    show sumL f A + f x <= (count (fun _ => true) A + 1) * c
    rw [add_mul', Nat.one_mul]
    exact Nat.add_le_add (sumL_le_const f c A (fun r hr => h r (Or.inr hr))) (h x (Or.inl rfl))

theorem len_allBits (a : Nat) : count (fun _ => true) (allBits a) = pow2 a :=
  count_all a (fun _ => true) (fun _ _ => rfl)

theorem allBits_cons : forall a, Exists fun x => Exists fun A => allBits a = x :: A
  | 0 => Exists.intro [] (Exists.intro [] rfl)
  | a + 1 => by
    cases allBits_cons a with
    | intro x hx =>
      cases hx with
      | intro A hA =>
        refine Exists.intro (false :: x) (Exists.intro (mapC false A ++ mapC true (allBits a)) ?_)
        show mapC false (allBits a) ++ mapC true (allBits a) = _
        rw [hA]
        rfl

theorem sumL_le_max (f : List Bool -> Nat) (a : Nat) :
    Exists fun r => InL r (allBits a) /\ sumL f (allBits a) <= pow2 a * f r := by
  cases allBits_cons a with
  | intro x hx =>
    cases hx with
    | intro A hA =>
      cases argmaxL f x A with
      | intro r hr =>
        rw [← hA] at hr
        refine Exists.intro r (And.intro hr.1 ?_)
        rw [← len_allBits a]
        exact sumL_le_const f (f r) (allBits a) hr.2

end Found.Owf8

#print axioms Found.Owf8.sumL_app
#print axioms Found.Owf8.sumL_mapC
#print axioms Found.Owf8.count_split
#print axioms Found.Owf8.tele
#print axioms Found.Owf8.argmaxI
#print axioms Found.Owf8.sumI_le_const
#print axioms Found.Owf8.sumI_le_max
#print axioms Found.Owf8.argmaxL
#print axioms Found.Owf8.sumL_le_const
#print axioms Found.Owf8.len_allBits
#print axioms Found.Owf8.allBits_cons
#print axioms Found.Owf8.sumL_le_max
