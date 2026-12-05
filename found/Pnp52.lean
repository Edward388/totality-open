/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 52. found/Pnp52 -- register machine instructions on the track machine (CL3c, 10).

  The registers of the register machine (Pnp20) are kept on the tracks of the multi-track
  machine (Pnp43): register i on the tracks A i (present) and V i (value), from cell 1,
  stored reversed (rv), so that the top of the register is the last laid cell. The head is
  at home cell 0 between instructions. Proved, for any machine M and track maps A, V:
    * rv_len: the stored list has the length of the register;
    * push_sim: a push of b on register rr (the push of Pnp49, 2 |x rr| + 1 steps) lays
      every register i < R as rv of the register after Pnp20's push instruction;
    * pop_empty_sim: a pop on an empty register (1 step) keeps every register, as Pnp20's
      pop does on an empty register;
    * pop_cons_sim: a pop on a register holding b :: tl (the pop of Pnp50) lays every
      register as rv of the register after Pnp20's pop, and the bit read is b.
  The other registers are kept when the one writing step of the instruction leaves their
  two tracks alone (Pnp51).
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp51
import found.Pnp20

namespace Found.Pnp52

open Found.Pnp7 (nthd)
open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46
open Found.Pnp47
open Found.Pnp48
open Found.Pnp49
open Found.Pnp50
open Found.Pnp51

/-- Reverse, by structural recursion: the top of a register is the last cell. -/
def rv : List Bool -> List Bool
  | [] => []
  | b :: l => rv l ++ [b]

theorem rv_len : forall l : List Bool, (rv l).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (rv l ++ [b]).length = l.length + 1
    rw [len_snoc b (rv l), ih]

/-- All registers below R laid on their tracks from cell 1. -/
def Regs (t : Tape) (A V : Nat -> Nat) (R : Nat) (x : Nat -> List Bool) : Prop :=
  forall i, i < R -> Lay t (A i) (V i) (0 + 1) (rv (x i))

/-- Push of b on register rr. -/
theorem push_sim (M : TMk) (A V : Nat -> Nat) (R : Nat) (x : Nat -> List Bool) (t0 : Tape)
    (q r : List Bool) (rr : Nat) (b : Bool) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : Regs t0 A V R x)
    (hkeep : forall s, nthd s (A rr) = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (0 + 1 + (rv (x rr)).length))) (A rr) = true)
    (hwv : nthd (M.write q (symAt M t0 (0 + 1 + (rv (x rr)).length))) (V rr) = b)
    (hrt : M.right q (symAt M t0 (0 + 1 + (rv (x rr)).length)) = false)
    (hnx : M.next q (symAt M t0 (0 + 1 + (rv (x rr)).length)) = r)
    (hkr : forall s, nthd s (A rr) = true -> Keep M r s false)
    (hoth : forall i, i < R -> Nat.beq i rr = false ->
      nthd (M.write q (symAt M t0 (0 + 1 + (rv (x rr)).length))) (A i) =
        nthd (symAt M t0 (0 + 1 + (rv (x rr)).length)) (A i) /\
      nthd (M.write q (symAt M t0 (0 + 1 + (rv (x rr)).length))) (V i) =
        nthd (symAt M t0 (0 + 1 + (rv (x rr)).length)) (V i)) :
    Regs (tmRun M ((rv (x rr)).length + 1 + (rv (x rr)).length) (TCk.mk t0 (0 + 1) q)).tape A V R
      (upd x rr (b :: x rr)) /\
    (tmRun M ((rv (x rr)).length + 1 + (rv (x rr)).length) (TCk.mk t0 (0 + 1) q)).pos = 0 /\
    (tmRun M ((rv (x rr)).length + 1 + (rv (x rr)).length) (TCk.mk t0 (0 + 1) q)).q = r := by
  have hp := push_ret M t0 (A rr) (V rr) 0 q r b (rv (x rr)) (hAV rr hR).1 (hAV rr hR).2 (hl rr hR)
    hkeep hwa hwv hrt hnx hkr
  refine And.intro ?_ (And.intro hp.2.1 hp.2.2)
  intro i hi
  cases e : Nat.beq i rr with
  | true =>
    have ei : i = rr := Found.Pnp2.beq_eq i rr e
    rw [ei, upd_same]
    exact hp.1
  | false =>
    rw [upd_other x rr i _ e]
    exact push_other M t0 (A rr) (V rr) 0 q r (rv (x rr)) (hAV rr hR).1 (hl rr hR) b (hAV rr hR).2
      hkeep hwa hwv hrt hnx hkr (A i) (V i) (0 + 1) (rv (x i)) (hAV i hi).1 (hAV i hi).2 (hl i hi)
      (hoth i hi e).1 (hoth i hi e).2

/-- Pop on an empty register rr: every register kept, 1 step. -/
theorem pop_empty_sim (M : TMk) (A V : Nat -> Nat) (R : Nat) (x : Nat -> List Bool) (t0 : Tape)
    (q e : List Bool) (rr : Nat) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : Regs t0 A V R x) (hx : x rr = [])
    (hturn : Turn M q e (symAt M t0 (0 + 1))) :
    Regs (tmRun M 1 (TCk.mk t0 (0 + 1) q)).tape A V R x /\
    (tmRun M 1 (TCk.mk t0 (0 + 1) q)).pos = 0 /\
    (tmRun M 1 (TCk.mk t0 (0 + 1) q)).q = e := by
  have hrr : Lay t0 (A rr) (V rr) (0 + 1) [] := by
    have h := hl rr hR
    rw [hx] at h
    exact h
  have hp := pop_empty M t0 (A rr) (V rr) 0 q e (hAV rr hR).1 (hAV rr hR).2 hrr hturn
  have hT : TEq M (tmRun M 1 (TCk.mk t0 (0 + 1) q)).tape t0 := tapeN_keep M t0 (0 + 1) q hturn.wr
  refine And.intro ?_ (And.intro hp.2.1 hp.2.2)
  intro i hi
  exact lay_teq M _ _ (A i) (V i) hT (hAV i hi).1 (hAV i hi).2 (rv (x i)) (0 + 1) (hl i hi)

/-- Pop on register rr holding b :: tl: the register becomes tl, the others are kept, b is read. -/
theorem pop_cons_sim (M : TMk) (A V : Nat -> Nat) (R : Nat) (x : Nat -> List Bool) (t0 : Tape)
    (q q1 : List Bool) (rr : Nat) (b : Bool) (tl : List Bool) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : Regs t0 A V R x) (hx : x rr = b :: tl)
    (hkeep : forall s, nthd s (A rr) = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (0 + 1 + (rv tl ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (0 + 1 + (rv tl).length))) (A rr) = false)
    (hrt : M.right q1 (symAt M t0 (0 + 1 + (rv tl).length)) = false)
    (hkr : forall s, nthd s (A rr) = true -> Keep M (M.next q1 (symAt M t0 (0 + 1 + (rv tl).length))) s false)
    (hoth : forall i, i < R -> Nat.beq i rr = false ->
      nthd (M.write q1 (symAt M t0 (0 + 1 + (rv tl).length))) (A i) =
        nthd (symAt M t0 (0 + 1 + (rv tl).length)) (A i) /\
      nthd (M.write q1 (symAt M t0 (0 + 1 + (rv tl).length))) (V i) =
        nthd (symAt M t0 (0 + 1 + (rv tl).length)) (V i)) :
    Regs (tmRun M ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) (TCk.mk t0 (0 + 1) q)).tape A V R
      (upd x rr tl) /\
    (tmRun M ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) (TCk.mk t0 (0 + 1) q)).pos = 0 /\
    (tmRun M ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) (TCk.mk t0 (0 + 1) q)).q =
      M.next q1 (symAt M t0 (0 + 1 + (rv tl).length)) /\
    nthd (symAt M t0 (0 + 1 + (rv tl).length)) (V rr) = b := by
  have hrr : Lay t0 (A rr) (V rr) (0 + 1) (rv tl ++ [b]) := by
    have h := hl rr hR
    rw [hx] at h
    exact h
  have hp := pop_ret M t0 (A rr) (V rr) 0 q q1 b (rv tl) (hAV rr hR).1 (hAV rr hR).2 hrr
    hkeep hturn herase hrt hkr
  refine And.intro ?_ (And.intro hp.2.1 (And.intro hp.2.2.1 hp.2.2.2))
  intro i hi
  cases e : Nat.beq i rr with
  | true =>
    have ei : i = rr := Found.Pnp2.beq_eq i rr e
    rw [ei, upd_same]
    exact hp.1
  | false =>
    rw [upd_other x rr i _ e]
    exact pop_other M t0 (A rr) (V rr) 0 q q1 b (rv tl) (hAV rr hR).1 (hAV rr hR).2 hrr
      hkeep hturn herase hrt hkr (A i) (V i) (0 + 1) (rv (x i)) (hAV i hi).1 (hAV i hi).2 (hl i hi)
      (hoth i hi e).1 (hoth i hi e).2

end Found.Pnp52

#print axioms Found.Pnp52.rv_len
#print axioms Found.Pnp52.push_sim
#print axioms Found.Pnp52.pop_empty_sim
#print axioms Found.Pnp52.pop_cons_sim
