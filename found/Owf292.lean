/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 292. found/Owf292 -- the counting core of the Liu--Pass backward direction
  (T332L, average-case hardness of time-bounded description to one-way functions, 1).

  Fix a clocked decoder R : List Bool -> Option (List Bool) (the output of a description within
  the step bound, none when it does not end), a length bound N and an inverter
  inv : Nat -> List Bool -> Option (List Bool) (given l and y it proposes a description).
    * hit, firstH, kmin: the shortest description of x of length at most N (search upward);
      kmin_spec: it prints x, has the stated length k and k <= N;
    * succI l y: inv proposes a description of length l printing y; fail l d: d prints some y
      and inv fails on (l, y);
    * bad x: x has a shortest description of length k and inv fails on (k, x);
    * bad_count: #{x in {0,1}^n : bad x} <= sum_{k <= N} #{d in {0,1}^k : fail k d}.
  The bad strings are where the decider "least l on which inv succeeds" can miss the true
  description length; the bound turns inversion failures into decider errors.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf291

namespace Found.Owf292

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf2 (beqL_eq count_le_one image_count count_mono and_left and_right)
open Found.Owf3 (beq_self)

/-! ## Order on Nat as Bool, by structural recursion -/

def ltB : Nat -> Nat -> Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | k + 1, m + 1 => ltB k m

def eqB : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | k + 1, m + 1 => eqB k m

theorem ltB_zero : forall k : Nat, ltB k 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem ltB_succ : forall k m : Nat, ltB k (m + 1) = (ltB k m || eqB k m)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, 0 => ltB_zero k
  | k + 1, m + 1 => ltB_succ k m

theorem eqB_eq : forall k m : Nat, eqB k m = true -> k = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | k + 1, m + 1, h => congrArg Nat.succ (eqB_eq k m h)

theorem eqB_refl : forall k : Nat, eqB k k = true
  | 0 => rfl
  | k + 1 => eqB_refl k

theorem ltB_of_lt : forall k m : Nat, k + 1 <= m -> ltB k m = true
  | _, 0, h => by cases h
  | 0, _ + 1, _ => rfl
  | k + 1, m + 1, h => ltB_of_lt k m (Nat.le_of_succ_le_succ h)

theorem beq_succ_self : forall n : Nat, Nat.beq (n + 1) n = false
  | 0 => rfl
  | n + 1 => beq_succ_self n

theorem and_tt {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

/-! ## Counting helpers -/

theorem count_false (g : List Bool -> Bool) (h : forall x, g x = false) :
    forall A, count g A = 0
  | [] => rfl
  | x :: xs => by
    show count g xs + (match g x with | true => 1 | false => 0) = 0
    rw [h x, count_false g h xs]
    rfl

theorem add4 (a b c u v w : Nat) (h1 : a <= b + c) (h2 : u <= v + w) : a + u <= (b + v) + (c + w) := by
  refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
  lib_nat

theorem count_or (p q : List Bool -> Bool) :
    forall A, count (fun x => p x || q x) A <= count p A + count q A
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := count_or p q xs
    show count (fun x => p x || q x) xs + (match p x || q x with | true => 1 | false => 0) <=
      (count p xs + (match p x with | true => 1 | false => 0)) + (count q xs + (match q x with | true => 1 | false => 0))
    cases hp : p x with
    | true =>
      cases hq : q x with
      | true => exact add4 _ _ _ 1 1 1 ih (Nat.le_add_right 1 1)
      | false => exact add4 _ _ _ 1 1 0 ih (Nat.le_refl 1)
    | false =>
      cases hq : q x with
      | true => exact add4 _ _ _ 1 0 1 ih (Nat.le_refl 1)
      | false => exact add4 _ _ _ 0 0 0 ih (Nat.le_refl 0)

/-! ## Shortest descriptions -/

section
variable (R : List Bool -> Option (List Bool))

def hit (x d : List Bool) : Bool :=
  match R d with
  | none => false
  | some y => beqL y x

def firstH (x : List Bool) : List (List Bool) -> Option (List Bool)
  | [] => none
  | d :: ds =>
    match hit R x d with
    | true => some d
    | false => firstH x ds

def kmin (x : List Bool) : Nat -> Nat -> Option (Nat × List Bool)
  | _, 0 => none
  | i, c + 1 =>
    match firstH R x (allBits i) with
    | some d => some (i, d)
    | none => kmin x (i + 1) c

theorem firstH_spec (x : List Bool) :
    forall (L : List (List Bool)) (d : List Bool), firstH R x L = some d -> InL d L /\ hit R x d = true
  | [], _, h => by
    have e : firstH R x [] = none := rfl
    rw [e] at h
    cases h
  | d0 :: ds, d, h => by
    cases hh : hit R x d0 with
    | true =>
      have e : firstH R x (d0 :: ds) = some d0 := by
        show (match hit R x d0 with | true => some d0 | false => firstH R x ds) = some d0
        rw [hh]
      rw [e] at h
      cases h
      exact And.intro (Or.inl rfl) hh
    | false =>
      have e : firstH R x (d0 :: ds) = firstH R x ds := by
        show (match hit R x d0 with | true => some d0 | false => firstH R x ds) = _
        rw [hh]
      rw [e] at h
      have r := firstH_spec x ds d h
      exact And.intro (Or.inr r.1) r.2

theorem kmin_spec (x : List Bool) :
    forall (c i k : Nat) (d : List Bool), kmin R x i c = some (k, d) ->
      hit R x d = true /\ d.length = k /\ k + 1 <= i + c
  | 0, i, _, _, h => by
    have e : kmin R x i 0 = none := rfl
    rw [e] at h
    cases h
  | c + 1, i, k, d, h => by
    cases hf : firstH R x (allBits i) with
    | some d' =>
      have e : kmin R x i (c + 1) = some (i, d') := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      have hp := Option.some.inj h
      have hk : i = k := congrArg Prod.fst hp
      have hd : d' = d := congrArg Prod.snd hp
      rw [<- hk, <- hd]
      have r := firstH_spec R x (allBits i) d' hf
      exact And.intro r.2 (And.intro (allBits_len i d' r.1)
        (Nat.add_le_add_left (Nat.le_add_left 1 c) i))
    | none =>
      have e : kmin R x i (c + 1) = kmin R x (i + 1) c := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      have r := kmin_spec x c (i + 1) k d h
      refine And.intro r.1 (And.intro r.2.1 ?_)
      rw [<- Found.Owf255.add_succ_r i c]
      exact r.2.2

/-! ## Inversion success, failures and bad strings -/

variable (N : Nat) (inv : Nat -> List Bool -> Option (List Bool))

def succI (l : Nat) (y : List Bool) : Bool :=
  match inv l y with
  | none => false
  | some d => Nat.beq d.length l && hit R y d

def fail (l : Nat) (d : List Bool) : Bool :=
  match R d with
  | none => false
  | some y => !(succI R inv l y)

def kOf (x : List Bool) : Nat :=
  match kmin R x 0 (N + 1) with
  | none => N + 1
  | some p => p.1

def bad (x : List Bool) : Bool :=
  match kmin R x 0 (N + 1) with
  | none => false
  | some p => !(succI R inv p.1 x)

/-- The output of d, or a string of length n + 1 when d does not halt. -/
def outD (n : Nat) (d : List Bool) : List Bool :=
  match R d with
  | none => tr (n + 1)
  | some y => y

def gK (n k : Nat) (x : List Bool) : Bool :=
  (bad R N inv x && eqB (kOf R N x) k) && Nat.beq x.length n

theorem bad_spec (x : List Bool) (h : bad R N inv x = true) :
    Exists fun d => hit R x d = true /\ d.length = kOf R N x /\ kOf R N x + 1 <= N + 1 /\
      succI R inv (kOf R N x) x = false := by
  cases hk : kmin R x 0 (N + 1) with
  | none =>
    have e : bad R N inv x = false := by
      show (match kmin R x 0 (N + 1) with | none => false | some p => !(succI R inv p.1 x)) = false
      rw [hk]
    rw [e] at h
    exact Bool.noConfusion h
  | some p =>
    have ek : kOf R N x = p.1 := by
      show (match kmin R x 0 (N + 1) with | none => N + 1 | some p => p.1) = p.1
      rw [hk]
    have eb : bad R N inv x = !(succI R inv p.1 x) := by
      show (match kmin R x 0 (N + 1) with | none => false | some p => !(succI R inv p.1 x)) = _
      rw [hk]
    rw [eb] at h
    have r := kmin_spec R x (N + 1) 0 p.1 p.2 hk
    rw [ek]
    refine Exists.intro p.2 (And.intro r.1 (And.intro r.2.1 (And.intro ?_ ?_)))
    · have q := r.2.2
      rw [Nat.zero_add] at q
      exact q
    · cases hs : succI R inv p.1 x with
      | true =>
        rw [hs] at h
        exact Bool.noConfusion (h : false = true)
      | false => rfl

theorem hit_out (n : Nat) (x d : List Bool) (h : hit R x d = true) : outD R n d = x := by
  cases hr : R d with
  | none =>
    have e : hit R x d = false := by
      show (match R d with | none => false | some y => beqL y x) = false
      rw [hr]
    rw [e] at h
    exact Bool.noConfusion h
  | some y =>
    have e : hit R x d = beqL y x := by
      show (match R d with | none => false | some y => beqL y x) = _
      rw [hr]
    rw [e] at h
    show (match R d with | none => tr (n + 1) | some y => y) = x
    rw [hr]
    exact beqL_eq y x h

theorem gK_fail (n k : Nat) (d : List Bool) (h : gK R N inv n k (outD R n d) = true) :
    fail R inv k d = true := by
  cases hr : R d with
  | none =>
    have e : outD R n d = tr (n + 1) := by
      show (match R d with | none => tr (n + 1) | some y => y) = _
      rw [hr]
    rw [e] at h
    have h' : ((bad R N inv (tr (n + 1)) && eqB (kOf R N (tr (n + 1))) k) &&
      Nat.beq (tr (n + 1)).length n) = true := h
    have hl := and_right h'
    rw [Found.Owf147.tr_len, beq_succ_self] at hl
    exact Bool.noConfusion hl
  | some y =>
    have e : outD R n d = y := by
      show (match R d with | none => tr (n + 1) | some y => y) = _
      rw [hr]
    rw [e] at h
    have h' : ((bad R N inv y && eqB (kOf R N y) k) && Nat.beq y.length n) = true := h
    have hb := and_left (and_left h')
    have hk := eqB_eq _ _ (and_right (and_left h'))
    have ⟨_, _, _, _, hs⟩ := bad_spec R N inv y hb
    rw [hk] at hs
    show (match R d with | none => false | some y => !(succI R inv k y)) = true
    rw [hr]
    show (!(succI R inv k y)) = true
    rw [hs]
    try rfl

theorem layer (n k : Nat) :
    count (fun x => bad R N inv x && eqB (kOf R N x) k) (allBits n) <=
      count (fail R inv k) (allBits k) := by
  have h1 : count (fun x => bad R N inv x && eqB (kOf R N x) k) (allBits n) <=
      count (gK R N inv n k) (allBits n) :=
    Found.Owf18.count_mono_len n _ _ (fun x hx h => by
      show ((bad R N inv x && eqB (kOf R N x) k) && Nat.beq x.length n) = true
      rw [hx, beq_self]
      exact and_tt h rfl)
  have h2 := image_count (outD R n) (gK R N inv n k) k (allBits n) (fun v => count_le_one n v)
    (fun u hu => by
      have hu' : ((bad R N inv u && eqB (kOf R N u) k) && Nat.beq u.length n) = true := hu
      have hb := and_left (and_left hu')
      have hk := eqB_eq _ _ (and_right (and_left hu'))
      have ⟨d, hd, hl, _, _⟩ := bad_spec R N inv u hb
      rw [hk] at hl
      exact Exists.intro d (And.intro hl (hit_out R n u d hd)))
  have h3 := count_mono (fun d => gK R N inv n k (outD R n d)) (fail R inv k)
    (fun d hd => gK_fail R N inv n k d hd) (allBits k)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

def sumF : Nat -> Nat
  | 0 => 0
  | m + 1 => sumF m + count (fail R inv m) (allBits m)

theorem upto (n : Nat) : forall m : Nat,
    count (fun x => bad R N inv x && ltB (kOf R N x) m) (allBits n) <= sumF R inv m
  | 0 => by
    rw [count_false _ (fun x => by
      show (bad R N inv x && ltB (kOf R N x) 0) = false
      cases bad R N inv x with
      | true => exact ltB_zero _
      | false => rfl)]
    exact Nat.le_refl 0
  | m + 1 => by
    have h1 := count_mono (fun x => bad R N inv x && ltB (kOf R N x) (m + 1))
      (fun x => (bad R N inv x && ltB (kOf R N x) m) || (bad R N inv x && eqB (kOf R N x) m))
      (fun x hx => by
        have hb := and_left hx
        have hl := and_right hx
        rw [ltB_succ] at hl
        show ((bad R N inv x && ltB (kOf R N x) m) || (bad R N inv x && eqB (kOf R N x) m)) = true
        rw [hb]
        exact hl) (allBits n)
    have h2 := count_or (fun x => bad R N inv x && ltB (kOf R N x) m)
      (fun x => bad R N inv x && eqB (kOf R N x) m) (allBits n)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.add_le_add (upto n m) (layer R N inv n m)))

theorem bad_count (n : Nat) :
    count (bad R N inv) (allBits n) <= sumF R inv (N + 1) := by
  have e : count (bad R N inv) (allBits n) =
      count (fun x => bad R N inv x && ltB (kOf R N x) (N + 1)) (allBits n) :=
    Found.Owf3.count_ext _ _ (fun x => by
      show bad R N inv x = (bad R N inv x && ltB (kOf R N x) (N + 1))
      cases hb : bad R N inv x with
      | false => rfl
      | true =>
        have ⟨_, _, _, hk, _⟩ := bad_spec R N inv x hb
        show true = (true && ltB (kOf R N x) (N + 1))
        rw [ltB_of_lt _ _ hk]
        try rfl) (allBits n)
  rw [e]
  exact upto R N inv n (N + 1)

end

end Found.Owf292

#print axioms Found.Owf292.ltB_zero
#print axioms Found.Owf292.ltB_succ
#print axioms Found.Owf292.eqB_eq
#print axioms Found.Owf292.eqB_refl
#print axioms Found.Owf292.ltB_of_lt
#print axioms Found.Owf292.beq_succ_self
#print axioms Found.Owf292.and_tt
#print axioms Found.Owf292.count_false
#print axioms Found.Owf292.add4
#print axioms Found.Owf292.count_or
#print axioms Found.Owf292.firstH_spec
#print axioms Found.Owf292.kmin_spec
#print axioms Found.Owf292.bad_spec
#print axioms Found.Owf292.hit_out
#print axioms Found.Owf292.gK_fail
#print axioms Found.Owf292.layer
#print axioms Found.Owf292.upto
#print axioms Found.Owf292.bad_count
