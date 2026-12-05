/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 309. found/Owf309 -- the decider is right off the bad strings for every inverter
  that succeeds where the given one does (T332L, Liu--Pass backward, 18).

  The program that runs the decider uses an inverter inv' that may answer more often than inv
  (it runs with more fuel and reads a timeout as the empty output); every answer of the decider
  is checked against R, so extra answers do no harm:
    * kmin_none: no description of length i .. i + c - 1 when kmin finds none;
    * dec_none: then the decider answers its default;
    * dec_any: with a shortest description of length k and inv' succeeding at k, it answers k;
    * dec_kOf: if x is not bad for inv and inv' succeeds wherever inv does, the decider with
      inv' answers kOf x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf308

namespace Found.Owf309

open Found.Pnp8 (allBits InL allBits_complete)
open Found.Owf292 (hit firstH kmin succI bad kmin_spec kOf)
open Found.Owf293 (le_cases not_succ_le firstH_none succ_desc below_fail dec_scan decL)

section
variable (R : List Bool -> Option (List Bool))

theorem kmin_none (x : List Bool) :
    forall (c i : Nat), kmin R x i c = none -> forall l, i <= l -> l + 1 <= i + c -> firstH R x (allBits l) = none
  | 0, i, _, l, hil, hlc => False.elim (not_succ_le i (Nat.le_trans (Nat.succ_le_succ hil) hlc))
  | c + 1, i, h, l, hil, hlc => by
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
        exact hlc

variable (inv : Nat -> List Bool -> Option (List Bool))

theorem no_succ (x : List Bool) (N : Nat) (hk : kmin R x 0 (N + 1) = none) (l : Nat) (hl : l + 1 <= N + 1) :
    succI R inv l x = false := by
  cases hs : succI R inv l x with
  | false => rfl
  | true =>
    have ⟨d', hd', hh⟩ := succ_desc R inv l x hs
    have hn := kmin_none R x (N + 1) 0 hk l (Nat.zero_le l) (by rw [Nat.zero_add]; exact hl)
    have hm : InL d' (allBits l) := by
      rw [<- hd']
      exact allBits_complete d'
    have hf := firstH_none R x (allBits l) hn d' hm
    rw [hh] at hf
    exact Bool.noConfusion hf

theorem dec_all_fail (x : List Bool) (D : Nat) (N : Nat)
    (hb : forall l, l + 1 <= N + 1 -> succI R inv l x = false) :
    forall c i, i + c = N + 1 -> decL R inv D x i c = D
  | 0, _, _ => rfl
  | c + 1, i, hc => by
    show (match succI R inv i x with | true => i | false => decL R inv D x (i + 1) c) = D
    have hi : i + 1 <= N + 1 := by
      rw [<- hc]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) i
    rw [hb i hi]
    refine dec_all_fail x D N hb c (i + 1) ?_
    rw [<- Found.Owf255.add_succ_r i c] at hc
    exact hc

theorem dec_none (x : List Bool) (N : Nat) (hk : kmin R x 0 (N + 1) = none) :
    decL R inv (N + 1) x 0 (N + 1) = N + 1 :=
  dec_all_fail R inv x (N + 1) N (no_succ R inv x N hk) (N + 1) 0 (Nat.zero_add _)

theorem dec_any (x : List Bool) (N k : Nat) (d : List Bool)
    (hk : kmin R x 0 (N + 1) = some (k, d)) (hs : succI R inv k x = true) :
    decL R inv (N + 1) x 0 (N + 1) = k :=
  dec_scan R inv x k (N + 1) hs (fun l hl => below_fail R inv x k d N hk l hl) (N + 1) 0
    (Nat.zero_le k) (kmin_spec R x (N + 1) 0 k d hk).2.2

theorem dec_kOf (inv' : Nat -> List Bool -> Option (List Bool)) (x : List Bool) (N : Nat)
    (hb : bad R N inv x = false)
    (hmono : forall l, succI R inv l x = true -> succI R inv' l x = true) :
    decL R inv' (N + 1) x 0 (N + 1) = kOf R N x := by
  cases hk : kmin R x 0 (N + 1) with
  | none =>
    have e : kOf R N x = N + 1 := by
      show (match kmin R x 0 (N + 1) with | none => N + 1 | some p => p.1) = _
      rw [hk]
    rw [e]
    exact dec_none R inv' x N hk
  | some p =>
    have e : kOf R N x = p.1 := by
      show (match kmin R x 0 (N + 1) with | none => N + 1 | some p => p.1) = _
      rw [hk]
    rw [e]
    have hk' : kmin R x 0 (N + 1) = some (p.1, p.2) := hk
    have hs : succI R inv p.1 x = true := by
      have e2 : bad R N inv x = !(succI R inv p.1 x) := by
        show (match kmin R x 0 (N + 1) with | none => false | some p => !(succI R inv p.1 x)) = _
        rw [hk]
      rw [e2] at hb
      cases h : succI R inv p.1 x with
      | true => rfl
      | false =>
        rw [h] at hb
        exact Bool.noConfusion (hb : true = false)
    exact dec_any R inv' x N p.1 p.2 hk' (hmono p.1 hs)

end

end Found.Owf309

#print axioms Found.Owf309.kmin_none
#print axioms Found.Owf309.no_succ
#print axioms Found.Owf309.dec_all_fail
#print axioms Found.Owf309.dec_none
#print axioms Found.Owf309.dec_any
#print axioms Found.Owf309.dec_kOf
