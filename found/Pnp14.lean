/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 14. found/Pnp14 -- Cook-Levin for Turing machines.

  A one-tape Turing machine (Pnp12) started with its head at cell p0 + 1 in state q0
  (m bits). Unit clauses pin the time-0 layer to a Turing layout: on every cell j < W the
  head bit is [j = p0 + 1] and the state bits are those of q0 at the head; the input
  cells' symbols are pinned to the input; the other symbols are the certificate. With the
  tableau CNF of the local rule (Pnp9-Pnp11), proved: the CNF is satisfiable iff some
  tape (agreeing with the input, false at W) makes the machine hold true at tape cell 0
  after T steps -- for a machine whose head stays inside the width before T on every tape.
  Size: the tableau part has T W (m+2) 2^(3(m+2)) + (T+1)(m+2) clauses (Pnp9.tab_count);
  the acceptance and pin clauses add 1 + W (m+1) + (input length) by construction.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp13

namespace Found.Pnp14

open Found.Pnp7 (nthd)
open Found.Pnp9 (lt_succ_cases)
open Found.Pnp10 (Conf runW)
open Found.Pnp11 (PinsOK full cook_levin_local)
open Found.Pnp12
open Found.Pnp13

/-! ## Pins of a Turing layout -/

def cellPins (pos0 : Nat) (q0 : List Bool) (j : Nat) : Nat -> List (Nat × (Nat × Bool))
  | 0 => [(j, (1, Nat.beq j pos0))]
  | i + 1 => cellPins pos0 q0 j i ++ [(j, (i + 2, Nat.beq j pos0 && nthd q0 i))]

def allPins (pos0 : Nat) (q0 : List Bool) (m : Nat) : Nat -> List (Nat × (Nat × Bool))
  | 0 => []
  | n + 1 => allPins pos0 q0 m n ++ cellPins pos0 q0 n m

def inPins : List (Nat × Bool) -> List (Nat × (Nat × Bool))
  | [] => []
  | (j, v) :: r => (j, (0, v)) :: inPins r

def InputOK (tape : Nat -> Bool) : List (Nat × Bool) -> Prop
  | [] => True
  | (j, v) :: r => tape j = v /\ InputOK tape r

theorem pins_app (c : Conf) (B : List (Nat × (Nat × Bool))) : forall A,
    (PinsOK c (A ++ B) -> PinsOK c A /\ PinsOK c B) /\ (PinsOK c A /\ PinsOK c B -> PinsOK c (A ++ B)) := by
  intro A
  induction A with
  | nil => exact And.intro (fun h => And.intro True.intro h) (fun h => h.2)
  | cons e A ih =>
    cases e with
    | mk j bv =>
      cases bv with
      | mk b v =>
        exact And.intro
          (fun h => And.intro (And.intro h.1 (ih.1 h.2).1) (ih.1 h.2).2)
          (fun h => And.intro h.1.1 (ih.2 (And.intro h.1.2 h.2)))

theorem cellPins_iff (c : Conf) (pos0 : Nat) (q0 : List Bool) (j : Nat) : forall n,
    (PinsOK c (cellPins pos0 q0 j n) ->
      c j 1 = Nat.beq j pos0 /\ forall i, i < n -> c j (i + 2) = (Nat.beq j pos0 && nthd q0 i)) /\
    (c j 1 = Nat.beq j pos0 /\ (forall i, i < n -> c j (i + 2) = (Nat.beq j pos0 && nthd q0 i)) ->
      PinsOK c (cellPins pos0 q0 j n)) := by
  intro n
  induction n with
  | zero =>
    exact And.intro (fun h => And.intro h.1 (fun i hi => False.elim (Nat.not_lt_zero i hi)))
      (fun h => And.intro h.1 True.intro)
  | succ n ih =>
    apply And.intro
    · intro h
      have hs := (pins_app c _ _).1 h
      have h1 := ih.1 hs.1
      exact And.intro h1.1 (fun i hi => Or.elim (lt_succ_cases i n hi) (h1.2 i)
        (fun e => by rw [e]; exact hs.2.1))
    · intro h
      exact (pins_app c _ _).2 (And.intro
        (ih.2 (And.intro h.1 (fun i hi => h.2 i (Nat.lt_succ_of_lt hi))))
        (And.intro (h.2 n (Nat.lt_succ_self n)) True.intro))

theorem allPins_iff (c : Conf) (pos0 : Nat) (q0 : List Bool) (m : Nat) : forall n,
    (PinsOK c (allPins pos0 q0 m n) -> forall j, j < n -> PinsOK c (cellPins pos0 q0 j m)) /\
    ((forall j, j < n -> PinsOK c (cellPins pos0 q0 j m)) -> PinsOK c (allPins pos0 q0 m n)) := by
  intro n
  induction n with
  | zero => exact And.intro (fun _ j hj => False.elim (Nat.not_lt_zero j hj)) (fun _ => True.intro)
  | succ n ih =>
    apply And.intro
    · intro h j hj
      have hs := (pins_app c _ _).1 h
      exact Or.elim (lt_succ_cases j n hj) (fun hl => ih.1 hs.1 j hl) (fun e => by rw [e]; exact hs.2)
    · intro h
      exact (pins_app c _ _).2 (And.intro (ih.2 (fun j hj => h j (Nat.lt_succ_of_lt hj)))
        (h n (Nat.lt_succ_self n)))

theorem inPins_iff (c : Conf) : forall inp,
    (PinsOK c (inPins inp) -> InputOK (fun j => c j 0) inp) /\
    (InputOK (fun j => c j 0) inp -> PinsOK c (inPins inp)) := by
  intro inp
  induction inp with
  | nil => exact And.intro (fun _ => True.intro) (fun _ => True.intro)
  | cons e r ih =>
    cases e with
    | mk j v =>
      exact And.intro (fun h => And.intro h.1 (ih.1 h.2)) (fun h => And.intro h.1 (ih.2 h.2))

/-! ## Runs depend only on cells <= W and bits < k -/

theorem runW_ext (M : TM) (W : Nat) (x y : Conf)
    (h : forall c, c < W + 1 -> forall b, b < M.m + 2 -> x c b = y c b) :
    forall t, forall c, c < W + 1 -> forall b, b < M.m + 2 ->
      runW (rule M) (M.m + 2) W t x c b = runW (rule M) (M.m + 2) W t y c b := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => intro c hc b _; exact stepW_ext M W _ _ ih c hc b

/-! ## Cook-Levin for Turing machines -/

def pinsTM (M : TM) (W p0 : Nat) (q0 : List Bool) (inp : List (Nat × Bool)) : List (Nat × (Nat × Bool)) :=
  allPins (p0 + 1) q0 M.m W ++ inPins inp

theorem cook_levin_tm (M : TM) (W T p0 : Nat) (q0 : List Bool) (hq0 : q0.length = M.m)
    (hnext : forall a s, (M.next a s).length = M.m) (hp : p0 + 2 < W) (inp : List (Nat × Bool))
    (hin : forall tape : Nat -> Bool, Inside M W T (TC.mk tape (p0 + 1) q0)) :
    ((Exists fun s => Found.Pnp8.cnfv s (full (rule M) (M.m + 2) W T (pinsTM M W p0 q0 inp)) = true) ->
      Exists fun tape : Nat -> Bool => InputOK tape inp /\ tape W = false /\
        (tmRun M T (TC.mk tape (p0 + 1) q0)).tape 0 = true) /\
    ((Exists fun tape : Nat -> Bool => InputOK tape inp /\ tape W = false /\
        (tmRun M T (TC.mk tape (p0 + 1) q0)).tape 0 = true) ->
      Exists fun s => Found.Pnp8.cnfv s (full (rule M) (M.m + 2) W T (pinsTM M W p0 q0 inp)) = true) := by
  have hk : 0 < M.m + 2 := lt0 M
  have hW1 : p0 + 1 < W := Nat.lt_of_succ_lt hp
  have hbW : Nat.beq W (p0 + 1) = false := beqW W p0 hW1
  apply And.intro
  · intro h
    exact Exists.elim ((cook_levin_local (rule M) (M.m + 2) W T hk _).1 h) fun c0 hc => by
      have hpins := (pins_app c0 _ _).1 hc.2.1
      let c : TC := TC.mk (fun j => c0 j 0) (p0 + 1) q0
      have agree : forall j, j < W + 1 -> forall b, b < M.m + 2 -> c0 j b = lay c j b := by
        intro j hj b hb
        exact Or.elim (lt_succ_cases j W hj)
          (fun hjW => by
            have hcell := (cellPins_iff c0 (p0 + 1) q0 j M.m).1 ((allPins_iff c0 (p0 + 1) q0 M.m W).1 hpins.1 j hjW)
            match b, hb with
            | 0, _ => rfl
            | 1, _ => exact hcell.1
            | i + 2, hb' => exact hcell.2 i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb')))
          (fun e => by
            rw [e]
            match b, hb with
            | 0, _ => rfl
            | 1, hb' => exact (hc.1 1 hb').trans hbW.symm
            | i + 2, hb' =>
              show c0 W (i + 2) = (Nat.beq W (p0 + 1) && nthd q0 i)
              rw [hbW]; exact hc.1 (i + 2) hb')
      have hrun := runW_ext M W c0 (lay c) agree T 0 (Nat.zero_lt_succ W) 0 hk
      have hsim := simulate M W T c (hin _) (hc.1 0 hk) hq0 hnext T (Nat.lt_succ_self T) 0 (Nat.zero_lt_succ W) 0
      exact Exists.intro (fun j => c0 j 0) (And.intro ((inPins_iff c0 inp).1 hpins.2)
        (And.intro (hc.1 0 hk) ((hsim.symm.trans hrun.symm).trans hc.2.2)))
  · intro h
    exact Exists.elim h fun tape ht => by
      let c : TC := TC.mk tape (p0 + 1) q0
      apply (cook_levin_local (rule M) (M.m + 2) W T hk _).2
      apply Exists.intro (lay c)
      apply And.intro
      · intro b hb
        match b, hb with
        | 0, _ => exact ht.2.1
        | 1, _ => exact hbW
        | i + 2, _ =>
          show (Nat.beq W (p0 + 1) && nthd q0 i) = false
          rw [hbW]; rfl
      apply And.intro
      · exact (pins_app (lay c) _ _).2 (And.intro
          ((allPins_iff (lay c) (p0 + 1) q0 M.m W).2 (fun j _ =>
            (cellPins_iff (lay c) (p0 + 1) q0 j M.m).2 (And.intro rfl (fun i _ => rfl))))
          ((inPins_iff (lay c) inp).2 ht.1))
      · exact (simulate M W T c (hin _) ht.2.1 hq0 hnext T (Nat.lt_succ_self T) 0
          (Nat.zero_lt_succ W) 0).trans ht.2.2

end Found.Pnp14

#print axioms Found.Pnp14.pins_app
#print axioms Found.Pnp14.cellPins_iff
#print axioms Found.Pnp14.allPins_iff
#print axioms Found.Pnp14.inPins_iff
#print axioms Found.Pnp14.runW_ext
#print axioms Found.Pnp14.cook_levin_tm
