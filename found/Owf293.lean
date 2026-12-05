/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 293. found/Owf293 -- the decider built from an inverter finds the shortest
  description length on every string that is not bad (T332L, Liu--Pass backward, 2).

    * firstH_none: when the search over a list finds nothing, no element prints x;
    * kmin_min: the upward search found nothing at the lengths it passed;
    * decL: the least l in i, ..., i + c - 1 on which the inverter succeeds (N + 1 when none);
    * succ_ge: success at l gives a description of length l, so l >= the shortest length;
    * dec_ok: if x has a shortest description of length k <= N and x is not bad, the decider
      returns k.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf292

namespace Found.Owf293

open Found.Pnp8 (allBits InL allBits_complete)
open Found.Owf2 (and_left and_right)
open Found.Owf292 (hit firstH kmin succI bad kmin_spec)

theorem le_cases {i l : Nat} (h : i <= l) : i = l \/ i + 1 <= l := by
  cases h with
  | refl => exact Or.inl rfl
  | step h' => exact Or.inr (Nat.succ_le_succ h')

theorem not_succ_le : forall n : Nat, n + 1 <= n -> False
  | 0, h => by cases h
  | n + 1, h => not_succ_le n (Nat.le_of_succ_le_succ h)

section
variable (R : List Bool -> Option (List Bool))

theorem firstH_none (x : List Bool) :
    forall (L : List (List Bool)), firstH R x L = none -> forall d, InL d L -> hit R x d = false
  | [], _, _, hd => False.elim hd
  | d0 :: ds, h, d, hd => by
    cases hh : hit R x d0 with
    | true =>
      have e : firstH R x (d0 :: ds) = some d0 := by
        show (match hit R x d0 with | true => some d0 | false => firstH R x ds) = some d0
        rw [hh]
      rw [e] at h
      cases h
    | false =>
      have e : firstH R x (d0 :: ds) = firstH R x ds := by
        show (match hit R x d0 with | true => some d0 | false => firstH R x ds) = _
        rw [hh]
      rw [e] at h
      cases hd with
      | inl q =>
        rw [q]
        exact hh
      | inr q => exact firstH_none x ds h d q

theorem kmin_min (x : List Bool) :
    forall (c i k : Nat) (d : List Bool), kmin R x i c = some (k, d) ->
      forall l, i <= l -> l + 1 <= k -> firstH R x (allBits l) = none
  | 0, i, _, _, h, _, _, _ => by
    have e : kmin R x i 0 = none := rfl
    rw [e] at h
    cases h
  | c + 1, i, k, d, h, l, hil, hlk => by
    cases hf : firstH R x (allBits i) with
    | some d' =>
      have e : kmin R x i (c + 1) = some (i, d') := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      have hp := Option.some.inj h
      have hk : i = k := congrArg Prod.fst hp
      rw [<- hk] at hlk
      exact False.elim (not_succ_le i (Nat.le_trans (Nat.succ_le_succ hil) hlk))
    | none =>
      have e : kmin R x i (c + 1) = kmin R x (i + 1) c := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      cases le_cases hil with
      | inl q =>
        rw [<- q]
        exact hf
      | inr q => exact kmin_min x c (i + 1) k d h l q hlk

variable (inv : Nat -> List Bool -> Option (List Bool))

def decL (D : Nat) (x : List Bool) : Nat -> Nat -> Nat
  | _, 0 => D
  | i, c + 1 =>
    match succI R inv i x with
    | true => i
    | false => decL D x (i + 1) c

theorem succ_desc (l : Nat) (x : List Bool) (h : succI R inv l x = true) :
    Exists fun d => d.length = l /\ hit R x d = true := by
  cases hi : inv l x with
  | none =>
    have e : succI R inv l x = false := by
      show (match inv l x with | none => false | some d => Nat.beq d.length l && hit R x d) = false
      rw [hi]
    rw [e] at h
    exact Bool.noConfusion h
  | some d =>
    have e : succI R inv l x = (Nat.beq d.length l && hit R x d) := by
      show (match inv l x with | none => false | some d => Nat.beq d.length l && hit R x d) = _
      rw [hi]
    rw [e] at h
    exact Exists.intro d (And.intro (Found.Pnp2.beq_eq _ _ (and_left h)) (and_right h))

theorem below_fail (x : List Bool) (k : Nat) (d : List Bool) (N : Nat)
    (hk : kmin R x 0 (N + 1) = some (k, d)) (l : Nat) (hl : l + 1 <= k) :
    succI R inv l x = false := by
  cases hs : succI R inv l x with
  | false => rfl
  | true =>
    have ⟨d', hd', hh⟩ := succ_desc R inv l x hs
    have hn := kmin_min R x (N + 1) 0 k d hk l (Nat.zero_le l) hl
    have hm : InL d' (allBits l) := by
      rw [<- hd']
      exact allBits_complete d'
    have hf := firstH_none R x (allBits l) hn d' hm
    rw [hh] at hf
    exact Bool.noConfusion hf

theorem dec_scan (x : List Bool) (k D : Nat) (hk : succI R inv k x = true)
    (hb : forall l, l + 1 <= k -> succI R inv l x = false) :
    forall c i, i <= k -> k + 1 <= i + c -> decL R inv D x i c = k
  | 0, i, hi, hc => False.elim (not_succ_le k (Nat.le_trans hc hi))
  | c + 1, i, hi, hc => by
    cases le_cases hi with
    | inl q =>
      show (match succI R inv i x with | true => i | false => decL R inv D x (i + 1) c) = k
      rw [q, hk]
    | inr q =>
      show (match succI R inv i x with | true => i | false => decL R inv D x (i + 1) c) = k
      rw [hb i q]
      refine dec_scan x k D hk hb c (i + 1) q ?_
      rw [Found.Owf255.add_succ_r i c]
      exact hc

theorem dec_ok (N : Nat) (x : List Bool) (k : Nat) (d : List Bool)
    (hk : kmin R x 0 (N + 1) = some (k, d)) (hb : bad R N inv x = false) :
    decL R inv (N + 1) x 0 (N + 1) = k := by
  have hs : succI R inv k x = true := by
    have e : bad R N inv x = !(succI R inv k x) := by
      show (match kmin R x 0 (N + 1) with | none => false | some p => !(succI R inv p.1 x)) = _
      rw [hk]
    rw [e] at hb
    cases h : succI R inv k x with
    | true => rfl
    | false =>
      rw [h] at hb
      exact Bool.noConfusion (hb : true = false)
  have r := kmin_spec R x (N + 1) 0 k d hk
  refine dec_scan R inv x k (N + 1) hs (fun l hl => below_fail R inv x k d N hk l hl) (N + 1) 0
    (Nat.zero_le k) ?_
  exact r.2.2

end

end Found.Owf293

#print axioms Found.Owf293.le_cases
#print axioms Found.Owf293.not_succ_le
#print axioms Found.Owf293.firstH_none
#print axioms Found.Owf293.kmin_min
#print axioms Found.Owf293.succ_desc
#print axioms Found.Owf293.below_fail
#print axioms Found.Owf293.dec_scan
#print axioms Found.Owf293.dec_ok
