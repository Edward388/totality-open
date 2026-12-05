/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 340. found/Owf340 -- counting through an injective map (T332, Liu--Pass forward in
  average form, 2).

  A list S of n-bit strings without repetitions (Owf35.Flat) meets every test P at most as often
  as the list of all n-bit strings: each string of S is matched once in allBits n, and each
  n-bit string occurs at most once in S.  For a map G injective on N-bit strings with outputs of
  length n, the seeds whose image passes P are at most the n-bit strings passing P.
    * mem_of_pos, beqL_comm, le1, point;
    * flat_le: count P S <= count P (allBits n);
    * inj_count: count (P o G) (allBits N) <= count P (allBits n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf339

namespace Found.Owf340

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv beqL_eq beqL_refl count_one)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv)
open Found.Owf35 (Flat)
open Found.Owf36 (InjOn img count_img flat_img len_img)

theorem mem_of_pos (g : List Bool -> Bool) : forall S : List (List Bool), 1 <= count g S ->
    Exists fun x => InL x S /\ g x = true
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | x :: S, h => by
    have h' : 1 <= count g S + (match g x with | true => 1 | false => 0) := h
    cases hx : g x with
    | true => exact Exists.intro x (And.intro (Or.inl rfl) hx)
    | false =>
      rw [hx] at h'
      have ⟨y, hy, gy⟩ := mem_of_pos g S h'
      exact Exists.intro y (And.intro (Or.inr hy) gy)

theorem beqL_comm (x y : List Bool) : beqL x y = beqL y x := by
  cases e : beqL x y with
  | true =>
    rw [beqL_eq x y e, beqL_refl]
  | false =>
    cases e2 : beqL y x with
    | false => rfl
    | true =>
      rw [beqL_eq y x e2, beqL_refl] at e
      cases e

theorem le1 (S : List (List Bool)) (hF : Flat S) (y : List Bool) : count (fun x => beqL x y) S <= 1 := by
  cases Found.Owf339.lor (count (fun x => beqL x y) S) 0 with
  | inl h0 => exact Nat.le_trans h0 (Nat.zero_le 1)
  | inr h1 =>
    have ⟨x, hx, e⟩ := mem_of_pos _ S h1
    have xy : x = y := beqL_eq x y e
    rw [xy] at hx
    exact Nat.le_of_eq (hF y hx)

theorem point (n : Nat) (P : List Bool -> Bool) (x : List Bool) (hx : x.length = n) :
    count (fun y => P y && beqL y x) (allBits n) = bv (P x) := by
  rw [Found.Owf3.count_ext _ (fun y => P x && beqL y x) (fun y => by
    cases e : beqL y x with
    | false => cases P y <;> cases P x <;> rfl
    | true => rw [beqL_eq y x e])]
  cases P x with
  | true => exact count_one n x hx
  | false => exact Found.Owf292.count_false _ (fun _ => rfl) _

theorem flat_le (n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (hF : Flat S)
    (P : List Bool -> Bool) : count P S <= count P (allBits n) := by
  rw [<- sumL_bv P S, <- sumL_bv P (allBits n)]
  refine Nat.le_trans (Nat.le_of_eq (Found.Owf18.sumL_congr_mem _
    (fun x => sumL (fun y => bv (P y && beqL y x)) (allBits n)) S (fun x hx =>
      ((sumL_bv (fun y => P y && beqL y x) (allBits n)).trans (point n P x (hS x hx))).symm))) ?_
  have hs : sumL (fun x => sumL (fun y => bv (P y && beqL y x)) (allBits n)) S =
      sumL (fun y => sumL (fun x => bv (P y && beqL y x)) S) (allBits n) :=
    Found.Owf14.sumL_swap (fun x y => bv (P y && beqL y x)) (allBits n) S
  refine Nat.le_trans (Nat.le_of_eq hs) ?_
  refine Found.Owf9.sumL_mono _ _ (allBits n) (fun y _ => ?_)
  refine Nat.le_trans (Nat.le_of_eq (sumL_bv (fun x => P y && beqL y x) S)) ?_
  cases P y with
  | false => exact Nat.le_of_eq (Found.Owf292.count_false _ (fun _ => rfl) _)
  | true =>
    have e : count (fun x => true && beqL y x) S = count (fun x => beqL x y) S :=
      Found.Owf3.count_ext _ _ (fun x => beqL_comm y x) S
    rw [e]
    exact le1 S hF y

theorem inj_count (G : List Bool -> List Bool) (N n : Nat) (hl : forall s, s.length = N -> (G s).length = n)
    (hi : InjOn G N) (P : List Bool -> Bool) :
    count (fun s => P (G s)) (allBits N) <= count P (allBits n) :=
  Nat.le_trans (Nat.le_of_eq (count_img P G (allBits N)).symm)
    (flat_le n (img G (allBits N)) (len_img G N n hl) (flat_img G N hi) P)

end Found.Owf340

#print axioms Found.Owf340.mem_of_pos
#print axioms Found.Owf340.beqL_comm
#print axioms Found.Owf340.le1
#print axioms Found.Owf340.point
#print axioms Found.Owf340.flat_le
#print axioms Found.Owf340.inj_count
