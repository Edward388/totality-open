/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 16. found/Owf16 -- the advice of Yao's amplification exists: a list of
  T = (a + 1)(n + 1) trials that hits the hit set of every good point.

  Trials are blocks of length L; a list of T trials is a string of length L T. A point x is good
  when its hit set H x covers at least a 1/(a + 1) fraction of the trials. Then:
    * count_not: count (not g) + count g = number of strings;
    * miss_le: the trial lists missing H x number c^T with c (a + 1) <= 2^L a, so
      c^T 2^(n + 1) <= (2^L)^T (Owf12.miss_pow);
    * union_le: the trial lists missing some good x of length n are at most the sum over x;
    * exists_false: fewer than all strings counted gives an uncounted string;
    * advice_exists: some trial list hits H x for every good x of length n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf15

namespace Found.Owf16

open Found.Pnp8 (allBits InL allBits_len allBits_complete)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_all)
open Found.Owf2 (bv count_mono)
open Found.Owf3 (add_mul' add_cancel_le)
open Found.Owf5 (pow2_add)
open Found.Owf7 (anyL anyL_of)
open Found.Owf8 (sumL sumL_le_const len_allBits)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (mul_comm' mul_assoc' mul_cancel_le)
open Found.Owf12 (mul_pow' pow_le_base miss_pow)
open Found.Owf13 (allB count_blocks)

theorem count_not (g : List Bool -> Bool) : forall A : List (List Bool),
    count (fun u => !(g u)) A + count g A = count (fun _ => true) A
  | [] => rfl
  | x :: A => by
    show count (fun u => !(g u)) A + bv (!(g x)) + (count g A + bv (g x)) = count (fun _ => true) A + 1
    rw [← count_not g A]
    cases g x with
    | true => exact (Nat.add_assoc (count (fun u => !(g u)) A) (count g A) 1).symm
    | false => exact Nat.add_right_comm (count (fun u => !(g u)) A) 1 (count g A)

theorem pow2_mulT (L : Nat) : forall T, pow2 (L * T) = pow2 L ^ T
  | 0 => rfl
  | T + 1 => by
    show pow2 (L * T + L) = pow2 L ^ T * pow2 L
    rw [pow2_add, pow2_mulT L T]

theorem frac_le (N c h a : Nat) (hs : c + h = N) (hh : N <= (a + 1) * h) : c * (a + 1) <= N * a := by
  have t : c * (a + 1) + h * (a + 1) <= N * a + h * (a + 1) := by
    rw [← add_mul', hs, Nat.mul_add, Nat.mul_one, mul_comm' h (a + 1)]
    exact Nat.add_le_add_left hh _
  exact add_cancel_le' _ _ _ t
where
  add_cancel_le' (x y z : Nat) (h : x + z <= y + z) : x <= y := by
    rw [Nat.add_comm x z, Nat.add_comm y z] at h
    exact add_cancel_le z x y h

/-- Trial lists missing the hit set h. -/
def miss (L T : Nat) (h : List Bool -> Bool) (adv : List Bool) : Bool := allB L (fun u => !(h u)) T adv

theorem miss_le (L a n : Nat) (h : List Bool -> Bool) (hh : pow2 L <= (a + 1) * count h (allBits L)) :
    count (miss L ((a + 1) * (n + 1)) h) (allBits (L * ((a + 1) * (n + 1)))) * pow2 (n + 1) <=
      pow2 L ^ ((a + 1) * (n + 1)) := by
  let T := (a + 1) * (n + 1)
  rw [show miss L ((a + 1) * (n + 1)) h = allB L (fun u => !(h u)) T from rfl, count_blocks]
  let c := count (fun u => !(h u)) (allBits L)
  have hc : c * (a + 1) <= pow2 L * a := by
    refine frac_le (pow2 L) c (count h (allBits L)) a ?_ hh
    rw [count_not, len_allBits]
  have h1 : c ^ T * (a + 1) ^ T <= pow2 L ^ T * a ^ T := by
    rw [← mul_pow', ← mul_pow']
    exact pow_le_base hc T
  have h2 : a ^ T * pow2 (n + 1) <= (a + 1) ^ T := by
    have t := miss_pow a (n + 1)
    rw [two_pow] at t
    exact t
  have h3 : (a + 1) ^ T * (c ^ T * pow2 (n + 1)) <= (a + 1) ^ T * pow2 L ^ T :=
    calc (a + 1) ^ T * (c ^ T * pow2 (n + 1)) = (c ^ T * (a + 1) ^ T) * pow2 (n + 1) := by
          rw [← mul_assoc', mul_comm' ((a + 1) ^ T) (c ^ T)]
      _ <= (pow2 L ^ T * a ^ T) * pow2 (n + 1) := Nat.mul_le_mul_right _ h1
      _ = pow2 L ^ T * (a ^ T * pow2 (n + 1)) := mul_assoc' _ _ _
      _ <= pow2 L ^ T * (a + 1) ^ T := Nat.mul_le_mul_left _ h2
      _ = (a + 1) ^ T * pow2 L ^ T := mul_comm' _ _
  exact mul_cancel_le _ _ _ (one_le_pow a T) h3
where
  two_pow : forall k, 2 ^ k = pow2 k
    | 0 => rfl
    | k + 1 => by
      show 2 ^ k * 2 = pow2 k + pow2 k
      rw [two_pow k, Found.Owf5.mul_two']
  one_le_pow (a : Nat) : forall T, 1 <= (a + 1) ^ T
    | 0 => Nat.le_refl 1
    | T + 1 => Nat.le_trans (one_le_pow a T) (Nat.le_mul_of_pos_right _ (Nat.succ_pos a))

theorem union_le (G : List Bool -> List Bool -> Bool) (X : List (List Bool)) : forall A : List (List Bool),
    count (fun adv => anyL (fun x => G x adv) X) A <= sumL (fun x => count (G x) A) X := by
  intro A
  induction X with
  | nil => exact Nat.le_of_eq (Found.Owf2.count_zero _ (fun _ => rfl) A)
  | cons x X ih =>
    show count (fun adv => G x adv || anyL (fun x => G x adv) X) A <= sumL (fun x => count (G x) A) X + count (G x) A
    refine Nat.le_trans (Found.Owf2.count_le_add _ (G x) _ (fun u => Found.Owf2.bv_or _ _) A) ?_
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add_right ih _)

theorem exists_false (g : List Bool -> Bool) : forall A : List (List Bool),
    count g A < count (fun _ => true) A -> Exists fun s => InL s A /\ g s = false
  | [], h => absurd h (Nat.lt_irrefl 0)
  | x :: A, h => by
    cases e : g x with
    | false => exact Exists.intro x (And.intro (Or.inl rfl) e)
    | true =>
      have h' : count g A + 1 < count (fun _ => true) A + 1 := by
        have t : count g A + bv (g x) < count (fun _ => true) A + 1 := h
        rw [e] at t
        exact t
      cases exists_false g A (Nat.lt_of_succ_lt_succ h') with
      | intro s hs => exact Exists.intro s (And.intro (Or.inr hs.1) hs.2)

theorem anyL_false (f : List Bool -> Bool) (x : List Bool) : forall A, anyL f A = false -> InL x A -> f x = false
  | [], _, h => absurd h id
  | y :: A, h, hx => by
    cases hx with
    | inl e => rw [e]; exact Found.Owf7.or_false_l h
    | inr h' => exact anyL_false f x A (Found.Owf7.or_false_r h) h'

theorem pos_pow (b : Nat) : forall T, 1 <= b -> 1 <= b ^ T
  | 0, _ => Nat.le_refl 1
  | T + 1, h => Nat.le_trans (pos_pow b T h) (Nat.le_mul_of_pos_right _ h)

/-- Some trial list hits the hit set of every good point of length n. -/
theorem advice_exists (L a n : Nat) (H : List Bool -> List Bool -> Bool) (good : List Bool -> Bool)
    (hgood : forall x, good x = true -> pow2 L <= (a + 1) * count (H x) (allBits L)) :
    Exists fun adv => adv.length = L * ((a + 1) * (n + 1)) /\
      forall x, x.length = n -> good x = true -> miss L ((a + 1) * (n + 1)) (H x) adv = false := by
  let T := (a + 1) * (n + 1)
  let Gm : List Bool -> List Bool -> Bool := fun x adv => good x && miss L T (H x) adv
  have hu := union_le Gm (allBits n) (allBits (L * T))
  have hterm : forall x, count (Gm x) (allBits (L * T)) * pow2 (n + 1) <= pow2 L ^ T := by
    intro x
    cases eg : good x with
    | false =>
      rw [Found.Owf2.count_zero _ (fun adv => by show (good x && _) = false; rw [eg]; rfl), Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      rw [Found.Owf3.count_ext (Gm x) (miss L T (H x)) (fun adv => by show (good x && _) = _; rw [eg]; rfl)]
      exact miss_le L a n (H x) (hgood x eg)
  have hs : sumL (fun x => count (Gm x) (allBits (L * T))) (allBits n) * pow2 (n + 1) <= pow2 n * pow2 L ^ T := by
    rw [← Found.Owf9.sumL_mulR]
    have t := sumL_le_const (fun x => count (Gm x) (allBits (L * T)) * pow2 (n + 1)) (pow2 L ^ T) (allBits n)
      (fun x _ => hterm x)
    rw [len_allBits] at t
    exact t
  have hlt : count (fun adv => anyL (fun x => Gm x adv) (allBits n)) (allBits (L * T)) <
      count (fun _ => true) (allBits (L * T)) := by
    rw [len_allBits, pow2_mulT]
    have h1 := Nat.mul_le_mul_right (pow2 (n + 1)) hu
    have h2 := Nat.le_trans h1 hs
    -- c * 2^(n+1) <= 2^n * P, so 2c <= P and c < P (P >= 1)
    have hP : 1 <= pow2 L ^ T := pos_pow _ T (Found.Owf1.pow2_pos L)
    let c := count (fun adv => anyL (fun x => Gm x adv) (allBits n)) (allBits (L * T))
    have e : c * 2 * pow2 n = c * pow2 (n + 1) := by
      rw [mul_assoc', mul_comm' 2, Found.Owf5.mul_two']
      rfl
    have h3 : c * 2 * pow2 n <= pow2 L ^ T * pow2 n := by
      rw [e, mul_comm' (pow2 L ^ T)]
      exact h2
    have h4 := mul_cancel_le (pow2 n) (c * 2) (pow2 L ^ T) (Found.Owf1.pow2_pos n)
      (by rw [mul_comm' (pow2 n) (c * 2), mul_comm' (pow2 n) (pow2 L ^ T)]; exact h3)
    rw [Found.Owf5.mul_two'] at h4
    exact lt_double _ _ hP h4
  cases exists_false _ _ hlt with
  | intro adv hadv =>
    refine Exists.intro adv (And.intro (allBits_len _ adv hadv.1) (fun x hx hg => ?_))
    have t := anyL_false (fun x => Gm x adv) x (allBits n) hadv.2 (by rw [← hx]; exact allBits_complete x)
    have t' : (good x && miss L T (H x) adv) = false := t
    rw [hg] at t'
    exact t'
where
  lt_double (c P : Nat) (hP : 1 <= P) (h : c + c <= P) : c < P := by
    cases Nat.lt_or_ge c P with
    | inl hl => exact hl
    | inr hge =>
      exfalso
      have t : P + c <= P + 0 := Nat.le_trans (Nat.add_le_add_right hge c) (Nat.le_trans h (Nat.le_of_eq (Nat.add_zero P).symm))
      have c0 : c <= 0 := add_cancel_le P c 0 t
      have : P <= 0 := Nat.le_trans hge c0
      exact absurd (Nat.le_trans hP this) (Nat.not_succ_le_zero 0)

end Found.Owf16

#print axioms Found.Owf16.count_not
#print axioms Found.Owf16.pow2_mulT
#print axioms Found.Owf16.frac_le
#print axioms Found.Owf16.miss_le
#print axioms Found.Owf16.union_le
#print axioms Found.Owf16.exists_false
#print axioms Found.Owf16.anyL_false
#print axioms Found.Owf16.pos_pow
#print axioms Found.Owf16.advice_exists
