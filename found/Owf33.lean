/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 33. found/Owf33 -- the collision sum of a hashed source (towards the leftover hash
  lemma of HILL).

  For a source S (a list of n-bit strings, repetitions allowed) and the linear hash
  h_s(x) = rT m x s of Owf32, N s y counts the x in S with h_s(x) = y.
    * row_sum: for each seed, the counts N s y over all y add up to |S|;
    * sq_sum: for each seed, sum_y (N s y)^2 counts the pairs (x, x') of S with h_s x = h_s x';
    * coll_bound: summed over all seeds,
        (sum_s sum_y (N s y)^2) * 2^m <= C * (2^(mn) * 2^m) + |S| * (|S| * 2^(mn)),
      where C = sum_x #{x' in S : x' = x} is the collision count of the source.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf32

namespace Found.Owf33

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT sumL_const_eq)
open Found.Owf32 (collide collide_self)

def N (m : Nat) (S : List (List Bool)) (s y : List Bool) : Nat := count (fun x => beqL (rT m x s) y) S

theorem bv_mul (a b : Bool) : bv a * bv b = bv (a && b) := by
  cases a <;> cases b <;> rfl

theorem sumL_mulL (f : List Bool -> Nat) (c : Nat) (A : List (List Bool)) :
    sumL (fun r => c * f r) A = c * sumL f A := by
  rw [sumL_congr (fun r => c * f r) (fun r => f r * c) (fun r => Nat.mul_comm _ _) A, sumL_mulR, Nat.mul_comm]

theorem sum_prod (f g : List Bool -> Nat) (A B : List (List Bool)) :
    sumL f A * sumL g B = sumL (fun x => sumL (fun x' => f x * g x') B) A := by
  rw [← sumL_mulR f (sumL g B) A]
  exact sumL_congr _ _ (fun x => (sumL_mulL g (f x) B).symm) A

/-- Two strings of length m agree with a common y in exactly [u = v] ways. -/
theorem meet (m : Nat) (u v : List Bool) (hu : u.length = m) :
    sumL (fun y => bv (beqL u y) * bv (beqL v y)) (allBits m) = bv (beqL u v) := by
  rw [sumL_congr _ _ (fun y => bv_mul (beqL u y) (beqL v y)), sumL_bv]
  cases e : beqL u v with
  | true =>
    have uv : u = v := Found.Owf2.beqL_eq u v e
    rw [← uv]
    have e2 : count (fun y => beqL u y && beqL u y) (allBits m) = count (fun y => beqL y u) (allBits m) :=
      Found.Owf3.count_ext _ _ (fun y => by
        rw [Found.Pnp211.beqL_symm u y]
        cases beqL y u <;> rfl) _
    rw [e2, Found.Owf2.count_one m u hu]
    rfl
  | false =>
    apply Found.Owf2.count_zero
    intro y
    cases e1 : beqL u y with
    | false => rfl
    | true =>
      cases e2 : beqL v y with
      | false => rfl
      | true =>
        have a1 := Found.Owf2.beqL_eq u y e1
        have a2 := Found.Owf2.beqL_eq v y e2
        rw [a1, ← a2, Found.Owf2.beqL_refl] at e
        exact Bool.noConfusion e

/-- Each element of the source lands on exactly one output. -/
theorem row_sum (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (s : List Bool)
    (hs : s.length = m * n) :
    sumL (fun y => N m S s y) (allBits m) = count (fun _ => true) S := by
  have e1 : sumL (fun y => N m S s y) (allBits m) =
      sumL (fun y => sumL (fun x => bv (beqL (rT m x s) y)) S) (allBits m) :=
    sumL_congr _ _ (fun y => (sumL_bv _ S).symm) _
  have ec : count (fun _ => true) S = sumL (fun _ => 1) S := ((sumL_const_eq 1 S).trans (Nat.mul_one _)).symm
  rw [e1, sumL_swap (fun y x => bv (beqL (rT m x s) y)) S (allBits m), ec]
  apply sumL_congr_mem
  intro x hx
  rw [sumL_bv]
  have hl : (rT m x s).length = m := len_rT m x s (by rw [hs, hS x hx])
  rw [Found.Owf3.count_ext _ (fun y => beqL y (rT m x s)) (fun y => Found.Pnp211.beqL_symm _ _),
    Found.Owf2.count_one m _ hl]

/-- The squared counts of a seed count colliding pairs. -/
theorem sq_sum (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (s : List Bool)
    (hs : s.length = m * n) :
    sumL (fun y => N m S s y * N m S s y) (allBits m) =
      sumL (fun x => sumL (fun x' => bv (beqL (rT m x s) (rT m x' s))) S) S := by
  have e1 : sumL (fun y => N m S s y * N m S s y) (allBits m) =
      sumL (fun y => sumL (fun x => sumL (fun x' => bv (beqL (rT m x s) y) * bv (beqL (rT m x' s) y)) S) S) (allBits m) :=
    sumL_congr _ _ (fun y => by
      show count _ S * count _ S = _
      rw [← sumL_bv _ S]
      exact sum_prod _ _ S S) _
  rw [e1, sumL_swap _ S (allBits m)]
  apply sumL_congr_mem
  intro x hx
  rw [sumL_swap _ S (allBits m)]
  apply sumL_congr_mem
  intro x' _
  exact meet m _ _ (len_rT m x s (by rw [hs, hS x hx]))

theorem pair_bound (m n : Nat) (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n)) * pow2 m <=
      bv (beqL x' x) * (pow2 (m * n) * pow2 m) + pow2 (m * n) := by
  cases e : beqL x' x with
  | true =>
    have xx : x' = x := Found.Owf2.beqL_eq x' x e
    rw [xx]
    have t := collide_self m x
    rw [hx] at t
    rw [t]
    show _ <= 1 * _ + _
    rw [Nat.one_mul]
    exact Nat.le_add_right _ _
  | false =>
    have t := collide m x x' (hx.trans hx'.symm) e
    rw [hx] at t
    rw [t]
    show _ <= 0 * _ + _
    rw [Nat.zero_mul, Nat.zero_add]
    exact Nat.le_refl _

/-- The collision bound summed over seeds. -/
theorem coll_bound (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) :
    sumL (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m)) (allBits (m * n)) * pow2 m <=
      sumL (fun x => count (fun x' => beqL x' x) S) S * (pow2 (m * n) * pow2 m) +
        count (fun _ => true) S * (count (fun _ => true) S * pow2 (m * n)) := by
  have e1 : sumL (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m)) (allBits (m * n)) =
      sumL (fun s => sumL (fun x => sumL (fun x' => bv (beqL (rT m x s) (rT m x' s))) S) S) (allBits (m * n)) :=
    sumL_congr_mem _ _ _ (fun s hs => sq_sum m n S hS s (allBits_len _ s hs))
  rw [e1, sumL_swap _ S (allBits (m * n))]
  have e2 : sumL (fun x => sumL (fun s => sumL (fun x' => bv (beqL (rT m x s) (rT m x' s))) S) (allBits (m * n))) S =
      sumL (fun x => sumL (fun x' => count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n))) S) S :=
    sumL_congr _ _ (fun x => by
      rw [sumL_swap _ S (allBits (m * n))]
      exact sumL_congr _ _ (fun x' => sumL_bv _ _) S) S
  rw [e2]
  have e3 : forall x, InL x S ->
      sumL (fun x' => count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n))) S * pow2 m <=
        count (fun x' => beqL x' x) S * (pow2 (m * n) * pow2 m) + count (fun _ => true) S * pow2 (m * n) := by
    intro x hx
    rw [← sumL_mulR, ← sumL_bv, ← sumL_mulR, ← sumL_const_eq, ← sumL_add]
    exact sumL_mono _ _ S (fun x' hx' => pair_bound m n x x' (hS x hx) (hS x' hx'))
  refine Nat.le_trans (Nat.le_of_eq (sumL_mulR _ _ S).symm) (Nat.le_trans (sumL_mono _ _ S e3) (Nat.le_of_eq ?_))
  rw [sumL_add, sumL_mulR, sumL_const_eq]

end Found.Owf33

#print axioms Found.Owf33.bv_mul
#print axioms Found.Owf33.sum_prod
#print axioms Found.Owf33.meet
#print axioms Found.Owf33.row_sum
#print axioms Found.Owf33.sq_sum
#print axioms Found.Owf33.pair_bound
#print axioms Found.Owf33.coll_bound
