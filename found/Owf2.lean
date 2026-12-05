/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 2. found/Owf2 -- counting tools for pseudorandom generators: a list of all bit
  strings of length n holds each string once, and the strings in an image are counted by
  their preimages.

  Counts are over the list allBits n (Pnp8) and use Owf1's count and beqL. Proved:
    * beqL_refl, beqL_eq: beqL decides equality of bit lists;
    * count_mono, count_le_add, count_zero: monotone and subadditive counting;
    * count_one, count_le_one: a string of length n occurs exactly once in allBits n, and
      any string at most once;
    * image_count: if every u counted by g has a preimage s of length n under G, then the
      strings of a list holding each string at most once that g counts are at most the
      seeds s in allBits n with g (G s): #{u : g u} <= #{s : g (G s)}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf1

namespace Found.Owf2

open Found.Pnp8 (mapC allBits)
open Found.Owf1 (beqL count count_app count_mapC)

def bv (b : Bool) : Nat := match b with | true => 1 | false => 0

theorem beqB_eq (a b : Bool) (h : (a == b) = true) : a = b := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => exact Bool.noConfusion h
  | true => cases b with
    | false => exact Bool.noConfusion h
    | true => rfl

theorem beqL_refl : forall x : List Bool, beqL x x = true := by
  intro x
  induction x with
  | nil => rfl
  | cons a x ih =>
    show ((a == a) && beqL x x) = true
    rw [ih]
    cases a with
    | false => rfl
    | true => rfl

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem beqL_eq : forall x y : List Bool, beqL x y = true -> x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b y => exact Bool.noConfusion h
  | cons a x ih =>
    intro y h
    cases y with
    | nil => exact Bool.noConfusion h
    | cons b y =>
      have h' : ((a == b) && beqL x y) = true := h
      rw [beqB_eq a b (and_left h'), ih y (and_right h')]

/-! ## Counting -/

theorem bv_le (a b : Bool) (h : a = true -> b = true) : bv a <= bv b := by
  cases a with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl 1

theorem count_mono (f g : List Bool -> Bool) (h : forall u, f u = true -> g u = true) :
    forall A, count f A <= count g A := by
  intro A
  induction A with
  | nil => exact Nat.le_refl 0
  | cons u A ih => exact Nat.add_le_add ih (bv_le (f u) (g u) (h u))

theorem count_zero (f : List Bool -> Bool) (h : forall u, f u = false) : forall A, count f A = 0 := by
  intro A
  induction A with
  | nil => rfl
  | cons u A ih =>
    show count f A + bv (f u) = 0
    rw [ih, h u]
    rfl

theorem bv_or (a b : Bool) : bv (a || b) <= bv a + bv b := by
  cases a with
  | false => exact Nat.le_of_eq (Nat.zero_add _).symm
  | true => exact Nat.le_add_right 1 _

theorem count_le_add (f f1 f2 : List Bool -> Bool) (h : forall u, bv (f u) <= bv (f1 u) + bv (f2 u)) :
    forall A, count f A <= count f1 A + count f2 A := by
  intro A
  induction A with
  | nil => exact Nat.le_refl 0
  | cons u A ih =>
    show count f A + bv (f u) <= count f1 A + bv (f1 u) + (count f2 A + bv (f2 u))
    refine Nat.le_trans (Nat.add_le_add ih (h u)) (Nat.le_of_eq ?_)
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (count f2 A) (bv (f1 u)) (bv (f2 u))]

/-! ## Each string once in allBits -/

theorem count_one : forall n (x : List Bool), x.length = n -> count (fun y => beqL y x) (allBits n) = 1 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    cases x with
    | nil => rfl
    | cons b x => exact Nat.noConfusion hx
  | succ n ih =>
    intro x hx
    cases x with
    | nil => exact Nat.noConfusion hx
    | cons b x =>
      have hx' : x.length = n := Nat.succ.inj hx
      show count (fun y => beqL y (b :: x)) (mapC false (allBits n) ++ mapC true (allBits n)) = 1
      rw [count_app, count_mapC, count_mapC]
      cases b with
      | false =>
        show count (fun y => beqL y x) (allBits n) + count (fun _ => false) (allBits n) = 1
        rw [ih x hx', count_zero (fun _ => false) (fun _ => rfl)]
      | true =>
        show count (fun _ => false) (allBits n) + count (fun y => beqL y x) (allBits n) = 1
        rw [ih x hx', count_zero (fun _ => false) (fun _ => rfl)]

theorem count_le_one : forall n (x : List Bool), count (fun y => beqL y x) (allBits n) <= 1 := by
  intro n
  induction n with
  | zero =>
    intro x
    show 0 + bv (beqL [] x) <= 1
    rw [Nat.zero_add]
    cases beqL [] x with
    | false => exact Nat.zero_le 1
    | true => exact Nat.le_refl 1
  | succ n ih =>
    intro x
    show count (fun y => beqL y x) (mapC false (allBits n) ++ mapC true (allBits n)) <= 1
    rw [count_app, count_mapC, count_mapC]
    cases x with
    | nil =>
      show count (fun _ => false) (allBits n) + count (fun _ => false) (allBits n) <= 1
      rw [count_zero (fun _ => false) (fun _ => rfl)]
      exact Nat.zero_le 1
    | cons b x =>
      cases b with
      | false =>
        show count (fun y => beqL y x) (allBits n) + count (fun _ => false) (allBits n) <= 1
        rw [count_zero (fun _ => false) (fun _ => rfl)]
        exact ih x
      | true =>
        show count (fun _ => false) (allBits n) + count (fun y => beqL y x) (allBits n) <= 1
        rw [count_zero (fun _ => false) (fun _ => rfl), Nat.zero_add]
        exact ih x

/-! ## Images counted by preimages -/

/-- Some seed in B maps to u. -/
def hitc (G : List Bool -> List Bool) (u : List Bool) : List (List Bool) -> Bool
  | [] => false
  | s :: B => beqL u (G s) || hitc G u B

theorem or_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_r {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem hitc_of (G : List Bool -> List Bool) (u s : List Bool) (hs : G s = u) :
    forall B, 1 <= count (fun y => beqL y s) B -> hitc G u B = true := by
  intro B
  induction B with
  | nil => intro h; exact absurd h (Nat.not_succ_le_zero 0)
  | cons s' B ih =>
    intro h
    show (beqL u (G s') || hitc G u B) = true
    cases e : beqL s' s with
    | true =>
      have es : s' = s := beqL_eq s' s e
      apply or_l
      rw [es, hs]
      exact beqL_refl u
    | false =>
      apply or_r
      apply ih
      have h' : 1 <= count (fun y => beqL y s) B + bv (beqL s' s) := h
      rw [e] at h'
      exact h'

theorem image_le (G : List Bool -> List Bool) (g : List Bool -> Bool) (A : List (List Bool))
    (hA : forall v, count (fun y => beqL y v) A <= 1) :
    forall B, count (fun u => g u && hitc G u B) A <= count (fun s => g (G s)) B := by
  intro B
  induction B with
  | nil =>
    show count (fun u => g u && false) A <= 0
    rw [count_zero _ (fun u => by cases g u with | false => rfl | true => rfl)]
    exact Nat.le_refl 0
  | cons s B ih =>
    show count (fun u => g u && (beqL u (G s) || hitc G u B)) A <= count (fun s => g (G s)) B + bv (g (G s))
    have hsplit := count_le_add (fun u => g u && (beqL u (G s) || hitc G u B))
      (fun u => g u && beqL u (G s)) (fun u => g u && hitc G u B)
      (fun u => by
        cases g u with
        | false => exact Nat.zero_le _
        | true => exact bv_or _ _) A
    have hone : count (fun u => g u && beqL u (G s)) A <= bv (g (G s)) := by
      cases eg : g (G s) with
      | true =>
        exact Nat.le_trans (count_mono _ (fun y => beqL y (G s)) (fun u hu => and_right hu) A) (hA (G s))
      | false =>
        rw [count_zero _ (fun u => by
          cases eu : beqL u (G s) with
          | false => cases g u with | false => rfl | true => rfl
          | true =>
            have e1 : u = G s := beqL_eq u (G s) eu
            rw [e1, eg]
            rfl)]
        exact Nat.zero_le 0
    refine Nat.le_trans hsplit ?_
    rw [Nat.add_comm (count (fun s => g (G s)) B)]
    exact Nat.add_le_add hone ih

theorem image_count (G : List Bool -> List Bool) (g : List Bool -> Bool) (n : Nat) (A : List (List Bool))
    (hA : forall v, count (fun y => beqL y v) A <= 1)
    (hpre : forall u, g u = true -> Exists fun s => s.length = n /\ G s = u) :
    count g A <= count (fun s => g (G s)) (allBits n) := by
  refine Nat.le_trans (count_mono g (fun u => g u && hitc G u (allBits n)) ?_ A) (image_le G g A hA (allBits n))
  intro u hu
  cases hpre u hu with
  | intro s hs =>
    rw [hu, hitc_of G u s hs.2 (allBits n) (Nat.le_of_eq (count_one n s hs.1).symm)]
    rfl

end Found.Owf2

#print axioms Found.Owf2.beqB_eq
#print axioms Found.Owf2.beqL_refl
#print axioms Found.Owf2.beqL_eq
#print axioms Found.Owf2.count_mono
#print axioms Found.Owf2.count_zero
#print axioms Found.Owf2.count_le_add
#print axioms Found.Owf2.count_one
#print axioms Found.Owf2.count_le_one
#print axioms Found.Owf2.hitc_of
#print axioms Found.Owf2.image_le
#print axioms Found.Owf2.image_count
