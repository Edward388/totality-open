/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 55. found/Owf55 -- the regular-OWF reduction in counting form.

  For a k-regular f on n bits, the hash h_s(x) = rT k' x s and any test ok(s, y, v) (an inverter
  for F(s, x) = (s, f x, h_s x) succeeding on (s, y, v)), with
      R = #{(s, x) : ok(s, f x, h_s x)}      (success on real inputs of F),
      U = #{(s, x, v) : ok(s, f x, v)}        (success with a uniform v: an inverter for f),
  we get
      2^k * R^2 <= U * sum_s coll(x |-> f x h_s x).
    * filt, sumL_filt, count_filt, InL_filt: filtering a list;
    * cls: the class of x (all x' with f x' = f x);
    * sumR_cls, sumC_cls: the class sums are 2^k times the plain sums;
    * per_seed: 2^k R_s^2 <= U_s coll_s for one seed;
    * reg_red: the bound summed over seeds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf54

namespace Found.Owf55

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf41 (beqL_app)
open Found.Owf52 (coll Reg)
open Found.Owf53 (gH coll_gH)
open Found.Owf54 (agg succ_sq)

def filt (p : List Bool -> Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: P =>
    match p x with
    | true => x :: filt p P
    | false => filt p P

theorem sumL_filt (p : List Bool -> Bool) (g : List Bool -> Nat) : forall P : List (List Bool),
    sumL g (filt p P) = sumL (fun x => bv (p x) * g x) P
  | [] => rfl
  | x :: P => by
    show sumL g (match p x with | true => x :: filt p P | false => filt p P) =
      sumL (fun x => bv (p x) * g x) P + bv (p x) * g x
    cases e : p x with
    | true =>
      show sumL g (filt p P) + g x = _ + 1 * g x
      rw [sumL_filt p g P, Nat.one_mul]
    | false =>
      show sumL g (filt p P) = _ + 0 * g x
      rw [sumL_filt p g P, Nat.zero_mul, Nat.add_zero]

theorem count_filt (p g : List Bool -> Bool) (P : List (List Bool)) :
    count g (filt p P) = count (fun x => p x && g x) P := by
  rw [← sumL_bv, sumL_filt, ← sumL_bv]
  exact sumL_congr _ _ (fun x => bv_mul _ _) P

theorem InL_filt (p : List Bool -> Bool) (y : List Bool) : forall P : List (List Bool), InL y (filt p P) -> InL y P
  | [], h => h
  | x :: P, h => by
    have h' : InL y (match p x with | true => x :: filt p P | false => filt p P) := h
    cases e : p x with
    | true =>
      rw [e] at h'
      cases h' with
      | inl q => exact Or.inl q
      | inr q => exact Or.inr (InL_filt p y P q)
    | false =>
      rw [e] at h'
      exact Or.inr (InL_filt p y P h')

def cls (f : List Bool -> List Bool) (n : Nat) (x : List Bool) : List (List Bool) :=
  filt (fun x' => beqL (f x') (f x)) (allBits n)

theorem beqL_trans_eq (u v w : List Bool) (h : beqL u v = true) : beqL u w = beqL v w := by
  rw [Found.Owf2.beqL_eq u v h]

/-- The class sum of real successes is 2^k times the plain sum. -/
theorem sumR_cls (f : List Bool -> List Bool) (n k : Nat) (hr : Reg f n k) (g : List Bool -> List Bool -> Bool) :
    sumL (fun x => count (fun x' => g (f x) x') (cls f n x)) (allBits n) =
      pow2 k * sumL (fun x' => bv (g (f x') x')) (allBits n) := by
  have e1 : forall x, count (fun x' => g (f x) x') (cls f n x) =
      sumL (fun x' => bv (beqL (f x') (f x)) * bv (g (f x') x')) (allBits n) := by
    intro x
    rw [cls, count_filt, ← sumL_bv]
    refine sumL_congr _ _ (fun x' => ?_) _
    rw [bv_mul]
    cases e : beqL (f x') (f x) with
    | false => rfl
    | true =>
      show bv (g (f x) x') = bv (g (f x') x')
      rw [Found.Owf2.beqL_eq _ _ e]
  rw [sumL_congr _ _ e1, sumL_swap (fun x x' => bv (beqL (f x') (f x)) * bv (g (f x') x')) (allBits n) (allBits n)]
  rw [← sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun x' hx' => ?_)
  rw [sumL_mulR (fun x => bv (beqL (f x') (f x))), sumL_bv, Nat.mul_comm]
  rw [Found.Owf3.count_ext _ (fun x => beqL (f x) (f x')) (fun x => Found.Pnp211.beqL_symm _ _), hr x' hx']
  exact Nat.mul_comm _ _

/-- The class sum of hash collisions is 2^k times the collision count of F_s. -/
theorem sumC_cls (f : List Bool -> List Bool) (n k k' L : Nat) (hr : Reg f n k)
    (hlf : forall x, x.length = n -> (f x).length = L) (s : List Bool) :
    sumL (fun x => sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (cls f n x)) (cls f n x)) (allBits n) =
      pow2 k * coll (Found.Owf36.img (gH f k' s) (allBits n)) := by
  rw [coll_gH]
  have e1 : forall x, sumL (fun x1 => count (fun x2 => beqL (rT k' x2 s) (rT k' x1 s)) (cls f n x)) (cls f n x) =
      sumL (fun x1 => bv (beqL (f x1) (f x)) *
        sumL (fun x2 => bv (beqL (gH f k' s x2) (gH f k' s x1))) (allBits n)) (allBits n) := by
    intro x
    rw [cls, sumL_filt]
    refine sumL_congr_mem _ _ _ (fun x1 hx1 => ?_)
    rw [count_filt, ← sumL_bv]
    cases e : beqL (f x1) (f x) with
    | false =>
      show 0 * _ = 0 * _
      rw [Nat.zero_mul, Nat.zero_mul]
    | true =>
      show 1 * _ = 1 * _
      rw [Nat.one_mul, Nat.one_mul]
      refine sumL_congr_mem _ _ _ (fun x2 hx2 => ?_)
      have h12 := beqL_app (f x2) (f x1) (rT k' x2 s) (rT k' x1 s)
        (by rw [hlf x2 (allBits_len n x2 hx2), hlf x1 (allBits_len n x1 hx1)])
      show bv (beqL (f x2) (f x) && beqL (rT k' x2 s) (rT k' x1 s)) = bv (beqL (f x2 ++ rT k' x2 s) (f x1 ++ rT k' x1 s))
      rw [h12, Found.Owf2.beqL_eq _ _ e]
  rw [sumL_congr _ _ e1, sumL_swap (fun x x1 => bv (beqL (f x1) (f x)) *
    sumL (fun x2 => bv (beqL (gH f k' s x2) (gH f k' s x1))) (allBits n)) (allBits n) (allBits n), ← sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun x1 hx1 => ?_)
  rw [sumL_mulR (fun x => bv (beqL (f x1) (f x))), sumL_bv, Nat.mul_comm]
  rw [Found.Owf3.count_ext _ (fun x => beqL (f x) (f x1)) (fun x => Found.Pnp211.beqL_symm _ _), hr x1 hx1]
  exact Nat.mul_comm _ _

/-- One seed: 2^k R_s^2 <= U_s coll_s. -/
theorem per_seed (f : List Bool -> List Bool) (n k k' L : Nat) (hr : Reg f n k)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool)
    (s : List Bool) (hs : s.length = k' * n) :
    (pow2 k * sumL (fun x => bv (ok s (f x) (rT k' x s))) (allBits n)) *
        (pow2 k * sumL (fun x => bv (ok s (f x) (rT k' x s))) (allBits n)) <=
      sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) (allBits n) *
        (pow2 k * coll (Found.Owf36.img (gH f k' s) (allBits n))) := by
  rw [← sumR_cls f n k hr (fun y x' => ok s y (rT k' x' s)), ← sumC_cls f n k k' L hr hlf s]
  apply agg
  intro x _
  exact succ_sq k' (cls f n x) (fun x' => rT k' x' s)
    (fun x' hx' => len_rT k' x' s (by rw [hs, allBits_len n x' (InL_filt _ x' _ hx'), Nat.mul_comm])) (ok s (f x))

/-- The reduction bound summed over seeds. -/
theorem reg_red (f : List Bool -> List Bool) (n k k' L : Nat) (hr : Reg f n k)
    (hlf : forall x, x.length = n -> (f x).length = L) (ok : List Bool -> List Bool -> List Bool -> Bool) :
    pow2 k * (sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) (allBits n)) (allBits (k' * n)) *
        sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) (allBits n)) (allBits (k' * n))) <=
      sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) (allBits n)) (allBits (k' * n)) *
        sumL (fun s => coll (Found.Owf36.img (gH f k' s) (allBits n))) (allBits (k' * n)) := by
  have h := agg (fun s => pow2 k * sumL (fun x => bv (ok s (f x) (rT k' x s))) (allBits n))
    (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) (allBits n))
    (fun s => pow2 k * coll (Found.Owf36.img (gH f k' s) (allBits n))) (allBits (k' * n))
    (fun s hs => per_seed f n k k' L hr hlf ok s (allBits_len _ s hs))
  rw [sumL_mulL, sumL_mulL] at h
  generalize sumL (fun s => sumL (fun x => bv (ok s (f x) (rT k' x s))) (allBits n)) (allBits (k' * n)) = R at h ⊢
  generalize sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k')) (allBits n)) (allBits (k' * n)) = U at h ⊢
  generalize sumL (fun s => coll (Found.Owf36.img (gH f k' s) (allBits n))) (allBits (k' * n)) = C at h ⊢
  apply Found.Owf10.mul_cancel_le (pow2 k) _ _ (Found.Owf1.pow2_pos k)
  have e1 : pow2 k * R * (pow2 k * R) = pow2 k * (pow2 k * (R * R)) := by lib_nat
  have e2 : U * (pow2 k * C) = pow2 k * (U * C) := by lib_nat
  rw [e1, e2] at h
  exact h

end Found.Owf55

#print axioms Found.Owf55.sumL_filt
#print axioms Found.Owf55.count_filt
#print axioms Found.Owf55.InL_filt
#print axioms Found.Owf55.beqL_trans_eq
#print axioms Found.Owf55.sumR_cls
#print axioms Found.Owf55.sumC_cls
#print axioms Found.Owf55.per_seed
#print axioms Found.Owf55.reg_red
