/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 11. found/Pnp11 -- Cook-Levin for local machines.

  The CNF of a width-W, k-bit local machine run for T steps, with some input cells pinned
  (unit clauses on the time-0 layer) and acceptance read at bit 0 of cell 0 at time T:
    full = tableau (Pnp9) ++ [accept] ++ pins.
  Proved: full is satisfiable iff some start (boundary false, pins respected; the other
  cells are the certificate) makes the machine accept after T steps. Its size is
  T W k 2^(3k) + (T + 1) k + 1 + (number of pins) clauses (Pnp9.tab_count).
  Open (PNP_MAP.md): Turing machines (or the machine model OM) as local machines. It
  relativizes (a tool). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp10

namespace Found.Pnp11

open Found.Pnp8
open Found.Pnp9
open Found.Pnp10

/-- Pins: (cell, bit, value) on the time-0 layer. -/
def pinCl : List (Nat × (Nat × Bool)) -> List (List (Bool × V))
  | [] => []
  | (j, (b, v)) :: ps => [(v, (0, (j, b)))] :: pinCl ps

def PinsOK (c0 : Conf) : List (Nat × (Nat × Bool)) -> Prop
  | [] => True
  | (j, (b, v)) :: ps => c0 j b = v /\ PinsOK c0 ps

def accCl (T : Nat) : List (Bool × V) := [(true, (T, (0, 0)))]

def full (delta : List Bool -> Nat -> Bool) (k W T : Nat) (ps : List (Nat × (Nat × Bool))) :
    List (List (Bool × V)) :=
  tab delta k W T ++ (accCl T :: pinCl ps)

theorem unit_clause (s : V -> Bool) (v : Bool) (x : V) :
    (clv s [(v, x)] = true -> s x = v) /\ (s x = v -> clv s [(v, x)] = true) := by
  apply And.intro
  · intro h
    have h' : (pol v (s x) || false) = true := h
    rw [or_false_eq] at h'
    exact pol_eq _ _ h'
  · intro h
    show (pol v (s x) || false) = true
    rw [h, pol_self]
    rfl

theorem pins_iff (s : V -> Bool) : forall ps : List (Nat × (Nat × Bool)),
    (cnfv s (pinCl ps) = true -> PinsOK (sl s 0) ps) /\
    (PinsOK (sl s 0) ps -> cnfv s (pinCl ps) = true) := by
  intro ps
  induction ps with
  | nil => exact And.intro (fun _ => True.intro) (fun _ => rfl)
  | cons e ps ih =>
    cases e with
    | mk j bv =>
      cases bv with
      | mk b v =>
        apply And.intro
        · intro h
          have h' : (clv s [(v, (0, (j, b)))] && cnfv s (pinCl ps)) = true := h
          exact And.intro ((unit_clause s v _).1 (and_l h')) (ih.1 (and_r h'))
        · intro h
          show (clv s [(v, (0, (j, b)))] && cnfv s (pinCl ps)) = true
          rw [(unit_clause s v _).2 h.1, ih.2 h.2]
          rfl

theorem pins_run (delta : List Bool -> Nat -> Bool) (k W : Nat) (c0 : Conf) :
    forall ps, PinsOK c0 ps -> PinsOK (sl (ofRun delta k W c0) 0) ps := by
  intro ps h
  exact h

/-- Cook-Levin for local machines: the CNF is satisfiable iff some certificate makes the
machine accept. -/
theorem cook_levin_local (delta : List Bool -> Nat -> Bool) (k W T : Nat) (hk : 0 < k)
    (ps : List (Nat × (Nat × Bool))) :
    ((Exists fun s : V -> Bool => cnfv s (full delta k W T ps) = true) ->
      Exists fun c0 : Conf => (forall b, b < k -> c0 W b = false) /\ PinsOK c0 ps /\
        runW delta k W T c0 0 0 = true) /\
    ((Exists fun c0 : Conf => (forall b, b < k -> c0 W b = false) /\ PinsOK c0 ps /\
        runW delta k W T c0 0 0 = true) ->
      Exists fun s : V -> Bool => cnfv s (full delta k W T ps) = true) := by
  apply And.intro
  · intro h
    exact Exists.elim h fun s hs => by
      have h1 : (cnfv s (tab delta k W T) && (clv s (accCl T) && cnfv s (pinCl ps))) = true :=
        (cnfv_append s _ _).symm.trans hs
      have htab := (tab_iff s delta k W T).1 (and_l h1)
      have hacc : s (T, (0, 0)) = true := (unit_clause s true _).1 (and_l (and_r h1))
      have hpin := (pins_iff s ps).1 (and_r (and_r h1))
      exact Exists.intro (sl s 0) (And.intro (fun b hb => htab.2 0 (Nat.zero_lt_succ T) b hb)
        (And.intro hpin ((sat_is_run s delta k W T htab.1 htab.2 T (Nat.lt_succ_self T) 0
          (Nat.zero_lt_succ W) 0 hk).symm.trans hacc)))
  · intro h
    exact Exists.elim h fun c0 hc => by
      apply Exists.intro (ofRun delta k W c0)
      show cnfv (ofRun delta k W c0) (tab delta k W T ++ (accCl T :: pinCl ps)) = true
      rw [cnfv_append]
      exact and_tt ((tab_iff _ delta k W T).2
          (And.intro (run_steps delta k W T c0) (run_bound delta k W T c0 hc.1)))
        (and_tt ((unit_clause _ true _).2 hc.2.2) ((pins_iff _ ps).2 hc.2.1))

end Found.Pnp11

#print axioms Found.Pnp11.unit_clause
#print axioms Found.Pnp11.pins_iff
#print axioms Found.Pnp11.pins_run
#print axioms Found.Pnp11.cook_levin_local
