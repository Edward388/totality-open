/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 316. found/Owf316 -- a wrong answer of the decider makes the string bad
  (T332L, Liu--Pass backward, 25).

  wrongL: the decider decL (N + 1) x 0 (N + 1) differs from kOf x, the shortest description
  length capped at N + 1.
    * kmin_none: when the upward search finds nothing, no length it passed has a description;
    * dec_none: if the inverter fails at every length of the scan, the decider returns D;
    * wrong_bad: wrongL x = true -> bad x = true (Owf293.dec_ok when x has a description of
      length <= N; otherwise no length succeeds and both sides are N + 1);
    * count_wrong: #{x : wrongL x} <= #{x : bad x}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf315

namespace Found.Owf316

open Found.Pnp8 (allBits InL allBits_complete)
open Found.Owf1 (count)
open Found.Owf2 (count_mono)
open Found.Owf292 (hit firstH kmin succI bad kOf)
open Found.Owf293 (le_cases not_succ_le firstH_none decL succ_desc dec_ok)

section
variable (R : List Bool -> Option (List Bool))

theorem kmin_none (x : List Bool) :
    forall (c i : Nat), kmin R x i c = none ->
      forall l, i <= l -> l + 1 <= i + c -> firstH R x (allBits l) = none
  | 0, i, _, l, hil, hl => False.elim (not_succ_le i (Nat.le_trans (Nat.succ_le_succ hil) hl))
  | c + 1, i, h, l, hil, hl => by
    cases hf : firstH R x (allBits i) with
    | some d' =>
      have e : kmin R x i (c + 1) = some (i, d') := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      cases h
    | none =>
      have e : kmin R x i (c + 1) = kmin R x (i + 1) c := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      cases le_cases hil with
      | inl q =>
        rw [<- q]
        exact hf
      | inr q =>
        refine kmin_none x c (i + 1) h l q ?_
        rw [Found.Owf255.add_succ_r i c]
        exact hl

variable (inv : Nat -> List Bool -> Option (List Bool))

theorem dec_none (x : List Bool) (D : Nat) :
    forall c i, (forall l, i <= l -> l + 1 <= i + c -> succI R inv l x = false) -> decL R inv D x i c = D
  | 0, _, _ => rfl
  | c + 1, i, h => by
    show (match succI R inv i x with | true => i | false => decL R inv D x (i + 1) c) = D
    rw [h i (Nat.le_refl i) (Nat.succ_le_succ (Nat.le_add_right i c))]
    refine dec_none x D c (i + 1) (fun l hl hlc => h l (Nat.le_trans (Nat.le_succ i) hl) ?_)
    rw [<- Found.Owf255.add_succ_r i c]
    exact hlc

def wrongL (N : Nat) (x : List Bool) : Bool := !(Nat.beq (decL R inv (N + 1) x 0 (N + 1)) (kOf R N x))

theorem beq_refl' : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

theorem wrong_bad (N : Nat) (x : List Bool) (h : wrongL R inv N x = true) : bad R N inv x = true := by
  cases hk : kmin R x 0 (N + 1) with
  | some p =>
    cases hb : bad R N inv x with
    | true => rfl
    | false =>
      have hd := dec_ok R inv N x p.1 p.2 hk hb
      have ek : kOf R N x = p.1 := by
        show (match kmin R x 0 (N + 1) with | none => N + 1 | some p => p.1) = _
        rw [hk]
      have e : wrongL R inv N x = !(Nat.beq p.1 p.1) := by
        unfold wrongL
        rw [hd, ek]
      rw [e, beq_refl'] at h
      exact Bool.noConfusion (h : false = true)
  | none =>
    have hs : forall l, 0 <= l -> l + 1 <= 0 + (N + 1) -> succI R inv l x = false := fun l hil hl => by
      cases hsl : succI R inv l x with
      | false => rfl
      | true =>
        have ⟨d', hd', hh⟩ := succ_desc R inv l x hsl
        have hn := kmin_none R x (N + 1) 0 hk l hil hl
        have hm : InL d' (allBits l) := by
          rw [<- hd']
          exact allBits_complete d'
        have hf := firstH_none R x (allBits l) hn d' hm
        rw [hh] at hf
        exact Bool.noConfusion hf
    have hd := dec_none R inv x (N + 1) (N + 1) 0 hs
    have ek : kOf R N x = N + 1 := by
      show (match kmin R x 0 (N + 1) with | none => N + 1 | some p => p.1) = _
      rw [hk]
    have e : wrongL R inv N x = !(Nat.beq (N + 1) (N + 1)) := by
      unfold wrongL
      rw [hd, ek]
    rw [e, beq_refl'] at h
    exact Bool.noConfusion (h : false = true)

theorem count_wrong (N : Nat) (L : List (List Bool)) :
    count (wrongL R inv N) L <= count (bad R N inv) L :=
  count_mono _ _ (fun x h => wrong_bad R inv N x h) L

end

end Found.Owf316

#print axioms Found.Owf316.kmin_none
#print axioms Found.Owf316.dec_none
#print axioms Found.Owf316.beq_refl'
#print axioms Found.Owf316.wrong_bad
#print axioms Found.Owf316.count_wrong
