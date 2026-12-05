/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 21. found/Owf21 -- sums over shifted and subset-summed seeds, and linearity of
  subset sums (Goldreich--Levin).

    * sumL_split: a sum over (a + b)-bit strings is a double sum;
    * sumL_shift: shifting by s does not change a sum over the n-bit strings;
    * sumL_unif: for t selecting some block, sum over seeds of F (rT n t s) times 2^n is
      2^(n |t|) times the sum of F over the n-bit strings;
    * xorL_assoc, xorL_zs: exclusive or of lists;
    * rT_xor: rT n t s + rT n t' s = rT n (t + t') s.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf20

namespace Found.Owf21

open Found.Pnp8 (allBits mapC InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf5 (pow2_add)
open Found.Owf7 (xb)
open Found.Owf8 (sumL sumL_app sumL_mapC len_allBits)
open Found.Owf10 (sumL_congr mul_comm' mul_assoc')
open Found.Owf13 (len_drop)
open Found.Owf14 (sumL_swap)
open Found.Owf15 (len_take_le)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL len_xorL xb_assoc)
open Found.Owf20 (zs rT anyB xorL_comm len_rT len_zs sumL_const_eq take_mem drop_mem)

theorem sumL_split (b : Nat) : forall (a : Nat) (F : List Bool -> Nat),
    sumL F (allBits (a + b)) = sumL (fun r => sumL (fun s => F (r ++ s)) (allBits b)) (allBits a) := by
  intro a
  induction a with
  | zero =>
    intro F
    rw [Nat.zero_add]
    exact (Nat.zero_add _).symm
  | succ a ih =>
    intro F
    rw [Nat.succ_add]
    show sumL F (mapC false (allBits (a + b)) ++ mapC true (allBits (a + b))) =
      sumL (fun r => sumL (fun s => F (r ++ s)) (allBits b)) (mapC false (allBits a) ++ mapC true (allBits a))
    rw [sumL_app, sumL_mapC, sumL_mapC, sumL_app, sumL_mapC, sumL_mapC,
      ih (fun x => F (false :: x)), ih (fun x => F (true :: x))]
    rfl

theorem sumL_shift : forall (n : Nat) (s : List Bool) (F : List Bool -> Nat), s.length = n ->
    sumL (fun r => F (xorL s r)) (allBits n) = sumL F (allBits n)
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, b :: s, F, h => by
    have hs : s.length = n := Nat.succ.inj h
    show sumL (fun r => F (xorL (b :: s) r)) (mapC false (allBits n) ++ mapC true (allBits n)) =
      sumL F (mapC false (allBits n) ++ mapC true (allBits n))
    rw [sumL_app, sumL_app, sumL_mapC, sumL_mapC, sumL_mapC, sumL_mapC]
    have e : forall c : Bool, sumL (fun x => F (xorL (b :: s) (c :: x))) (allBits n) =
        sumL (fun x => F (xb b c :: x)) (allBits n) :=
      fun c => sumL_shift n s (fun x => F (xb b c :: x)) hs
    rw [e false, e true]
    cases b with
    | false => rfl
    | true => exact Nat.add_comm _ _

/-- A nonempty subset sum of the seed blocks is uniform (sum form). -/
theorem sumL_unif (n : Nat) (F : List Bool -> Nat) : forall t : List Bool, anyB t = true ->
    sumL (fun s => F (rT n t s)) (allBits (n * t.length)) * pow2 n = pow2 (n * t.length) * sumL F (allBits n)
  | [], h => Bool.noConfusion h
  | true :: t, _ => by
    show sumL (fun s => F (rT n (true :: t) s)) (allBits (n * t.length + n)) * pow2 n =
      pow2 (n * t.length + n) * sumL F (allBits n)
    rw [Nat.add_comm (n * t.length) n, sumL_split (n * t.length) n]
    have e1 : forall u, InL u (allBits n) ->
        sumL (fun s => F (rT n (true :: t) (u ++ s))) (allBits (n * t.length)) =
          sumL (fun s => F (xorL u (rT n t s))) (allBits (n * t.length)) := by
      intro u hu
      have hl := allBits_len n u hu
      refine sumL_congr _ _ (fun s => ?_) _
      show F (xorL (List.take n (u ++ s)) (rT n t (List.drop n (u ++ s)))) = F (xorL u (rT n t s))
      rw [take_mem n u s hl, drop_mem n u s hl]
    have e2 : forall s, InL s (allBits (n * t.length)) ->
        sumL (fun u => F (xorL u (rT n t s))) (allBits n) = sumL F (allBits n) := by
      intro s hs
      rw [sumL_congr _ (fun u => F (xorL (rT n t s) u)) (fun u => by rw [xorL_comm])]
      exact sumL_shift n (rT n t s) F (len_rT n t s (allBits_len _ s hs))
    rw [sumL_congr_mem _ _ (allBits n) e1, sumL_swap (fun u s => F (xorL u (rT n t s))),
      sumL_congr_mem _ _ (allBits (n * t.length)) e2, sumL_const_eq, len_allBits, pow2_add,
      mul_comm' (pow2 n) (pow2 (n * t.length)), mul_assoc', mul_assoc', mul_comm' (sumL F (allBits n))]
  | false :: t, h => by
    have ih := sumL_unif n F t h
    show sumL (fun s => F (rT n (false :: t) s)) (allBits (n * t.length + n)) * pow2 n =
      pow2 (n * t.length + n) * sumL F (allBits n)
    rw [Nat.add_comm (n * t.length) n, sumL_split (n * t.length) n]
    have e1 : forall u, InL u (allBits n) ->
        sumL (fun s => F (rT n (false :: t) (u ++ s))) (allBits (n * t.length)) =
          sumL (fun s => F (rT n t s)) (allBits (n * t.length)) := by
      intro u hu
      have hl := allBits_len n u hu
      refine sumL_congr _ _ (fun s => ?_) _
      show F (rT n t (List.drop n (u ++ s))) = F (rT n t s)
      rw [drop_mem n u s hl]
    rw [sumL_congr_mem _ _ (allBits n) e1, sumL_const_eq, len_allBits, mul_assoc', ih, pow2_add, mul_assoc']

theorem xorL_assoc : forall (a b c : List Bool), a.length = b.length -> b.length = c.length ->
    xorL (xorL a b) c = xorL a (xorL b c)
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | [], _ :: _, _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | x :: a, y :: b, z :: c, h1, h2 => by
    show xb (xb x y) z :: xorL (xorL a b) c = xb x (xb y z) :: xorL a (xorL b c)
    rw [xb_assoc, xorL_assoc a b c (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem xorL_zs : forall n, xorL (zs n) (zs n) = zs n
  | 0 => rfl
  | n + 1 => congrArg (false :: ·) (xorL_zs n)

theorem bit_cancel (x a b : Bool) : xb (xb x a) (xb x b) = xb a b := by
  cases x with
  | false => cases a with
    | false => cases b with
      | false => rfl
      | true => rfl
    | true => cases b with
      | false => rfl
      | true => rfl
  | true => cases a with
    | false => cases b with
      | false => rfl
      | true => rfl
    | true => cases b with
      | false => rfl
      | true => rfl

theorem bit_lcomm (a x b : Bool) : xb a (xb x b) = xb x (xb a b) := by
  rw [← xb_assoc, Found.Owf19.xb_comm a x, xb_assoc]

/-- (u + A) + (u + B) = A + B. -/
theorem xorL_cancel : forall (u A B : List Bool), A.length = u.length -> B.length = u.length ->
    xorL (xorL u A) (xorL u B) = xorL A B
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | [], _ :: _, _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | x :: u, a :: A, b :: B, h1, h2 => by
    show xb (xb x a) (xb x b) :: xorL (xorL u A) (xorL u B) = xb a b :: xorL A B
    rw [bit_cancel, xorL_cancel u A B (Nat.succ.inj h1) (Nat.succ.inj h2)]

/-- A + (u + B) = u + (A + B). -/
theorem xorL_lcomm : forall (A u B : List Bool), A.length = u.length -> B.length = u.length ->
    xorL A (xorL u B) = xorL u (xorL A B)
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | [], _ :: _, _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | a :: A, x :: u, b :: B, h1, h2 => by
    show xb a (xb x b) :: xorL A (xorL u B) = xb x (xb a b) :: xorL u (xorL A B)
    rw [bit_lcomm, xorL_lcomm A u B (Nat.succ.inj h1) (Nat.succ.inj h2)]

/-- Subset sums are linear in the selection. -/
theorem rT_xor (n : Nat) : forall (t t' s : List Bool), t.length = t'.length -> s.length = n * t.length ->
    xorL (rT n t s) (rT n t' s) = rT n (xorL t t') s
  | [], [], _, _, _ => xorL_zs n
  | [], _ :: _, _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | a :: t, a' :: t', s, hl, hs => by
    have hl' : t.length = t'.length := Nat.succ.inj hl
    have hn : n <= s.length := by rw [hs]; exact Nat.le_add_left n (n * t.length)
    have hd : (List.drop n s).length = n * t.length := len_drop n s _ (Eq.trans hs (Nat.add_comm _ _))
    have hd' : (List.drop n s).length = n * t'.length := by rw [hd, hl']
    have hu : (List.take n s).length = n := len_take_le n s hn
    have hR : (rT n t (List.drop n s)).length = (List.take n s).length := Eq.trans (len_rT n t _ hd) hu.symm
    have hR' : (rT n t' (List.drop n s)).length = (List.take n s).length := Eq.trans (len_rT n t' _ hd') hu.symm
    have ih := rT_xor n t t' (List.drop n s) hl' hd
    cases a with
    | true =>
      cases a' with
      | true =>
        show xorL (xorL (List.take n s) (rT n t (List.drop n s))) (xorL (List.take n s) (rT n t' (List.drop n s))) =
          rT n (xorL t t') (List.drop n s)
        rw [xorL_cancel _ _ _ hR hR', ih]
      | false =>
        show xorL (xorL (List.take n s) (rT n t (List.drop n s))) (rT n t' (List.drop n s)) =
          xorL (List.take n s) (rT n (xorL t t') (List.drop n s))
        rw [xorL_assoc _ _ _ hR.symm (Eq.trans hR hR'.symm), ih]
    | false =>
      cases a' with
      | true =>
        show xorL (rT n t (List.drop n s)) (xorL (List.take n s) (rT n t' (List.drop n s))) =
          xorL (List.take n s) (rT n (xorL t t') (List.drop n s))
        rw [xorL_lcomm _ _ _ hR hR', ih]
      | false =>
        show xorL (rT n t (List.drop n s)) (rT n t' (List.drop n s)) = rT n (xorL t t') (List.drop n s)
        exact ih

end Found.Owf21

#print axioms Found.Owf21.sumL_split
#print axioms Found.Owf21.sumL_shift
#print axioms Found.Owf21.sumL_unif
#print axioms Found.Owf21.xorL_assoc
#print axioms Found.Owf21.xorL_zs
#print axioms Found.Owf21.bit_cancel
#print axioms Found.Owf21.bit_lcomm
#print axioms Found.Owf21.xorL_cancel
#print axioms Found.Owf21.xorL_lcomm
#print axioms Found.Owf21.rT_xor
