/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 53. found/Pnp53 -- one whole register machine step on the track machine (CL3c, 11).

  The head waits at a home cell h between instructions; register i is laid on the tracks
  A i, V i from cell h + 1, reversed (Pnp52's rv). The state at home is code pc. One step of
  the register machine (Pnp20) is: one step right off home into the instruction state
  (Fwd), then the push or pop of Pnp49/Pnp50 back to home, or for a jump one step back.
  Proved, for any machine M, track maps A, V, home h and state code:
    * enter, after_enter: the step off home keeps the tape and puts the head on h + 1;
    * push_simH, pop_empty_simH, pop_cons_simH: Pnp52 with the home cell h in place of 0;
    * sim_push, sim_pop_empty, sim_pop_cons, sim_jmp: from a configuration related (Sim) to
      a register configuration whose instruction is push / pop / jump, the track machine
      reaches, after 1 + (2 n + 1), 1 + 1, 1 + (2 n + 3) (n the length of the popped
      register's tail) and 2 steps, a configuration related to Pnp20's step.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp52

namespace Found.Pnp53

open Found.Pnp7 (nthd)
open Found.Pnp12 (selN)
open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI step exec popTo)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46
open Found.Pnp47
open Found.Pnp48
open Found.Pnp49
open Found.Pnp50
open Found.Pnp51
open Found.Pnp52 (rv)

/-- All registers below R laid on their tracks from cell h + 1. -/
def RegsAt (t : Tape) (A V : Nat -> Nat) (R h : Nat) (x : Nat -> List Bool) : Prop :=
  forall i, i < R -> Lay t (A i) (V i) (h + 1) (rv (x i))

/-- Head at home, state = code of the counter, registers laid. -/
def Sim (_M : TMk) (A V : Nat -> Nat) (R h : Nat) (code : Nat -> List Bool) (c : TCk) (d : Cfg) : Prop :=
  c.pos = h /\ c.q = code d.pc /\ RegsAt c.tape A V R h d.regs

/-- Moving right into q1, writing the cell back. -/
structure Fwd (M : TMk) (q q1 : List Bool) (s : List Bool) : Prop where
  nx : M.next q s = q1
  wr : M.write q s = s
  rt : M.right q s = true

theorem enter (M : TMk) (t0 : Tape) (h : Nat) (q q1 : List Bool) (hf : Fwd M q q1 (symAt M t0 h)) :
    CEq M (tmRun M 1 (TCk.mk t0 h q)) (TCk.mk t0 (h + 1) q1) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact tapeN_keep M t0 h q hf.wr
  · show selN (M.right q (symAt M t0 h)) (h + 1) (h - 1) = h + 1
    rw [hf.rt]
    rfl
  · exact hf.nx

theorem after_enter (M : TMk) (t0 : Tape) (h : Nat) (q q1 : List Bool) (hf : Fwd M q q1 (symAt M t0 h))
    (n : Nat) : CEq M (tmRun M (1 + n) (TCk.mk t0 h q)) (tmRun M n (TCk.mk t0 (h + 1) q1)) := by
  rw [(run_add M 1 (TCk.mk t0 h q) n).symm]
  exact run_ext M _ _ (enter M t0 h q q1 hf) n

/-- Turning left off cell h + 1 back home. -/
theorem back (M : TMk) (t0 : Tape) (h : Nat) (q q1 : List Bool) (ht : Turn M q q1 (symAt M t0 (h + 1))) :
    CEq M (tmRun M 1 (TCk.mk t0 (h + 1) q)) (TCk.mk t0 h q1) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact tapeN_keep M t0 (h + 1) q ht.wr
  · show selN (M.right q (symAt M t0 (h + 1))) (h + 1 + 1) (h + 1 - 1) = h
    rw [ht.rt]
    rfl
  · exact ht.nx

/-- A configuration agreeing with one at home with laid registers is related. -/
theorem sim_of (M : TMk) (A V : Nat -> Nat) (R h : Nat) (code : Nat -> List Bool) (c d : TCk)
    (hc : CEq M c d) (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (pc : Nat) (x : Nat -> List Bool)
    (hpos : d.pos = h) (hq : d.q = code pc) (hr : RegsAt d.tape A V R h x) :
    Sim M A V R h code c (Cfg.mk pc x) := by
  refine And.intro (hc.2.1.trans hpos) (And.intro (hc.2.2.trans hq) ?_)
  intro i hi
  exact lay_teq M d.tape c.tape (A i) (V i) hc.1 (hAV i hi).1 (hAV i hi).2 (rv (x i)) (h + 1) (hr i hi)

/-! ## Pnp52 at home cell h -/

theorem push_simH (M : TMk) (A V : Nat -> Nat) (R h : Nat) (x : Nat -> List Bool) (t0 : Tape)
    (q r : List Bool) (rr : Nat) (b : Bool) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x)
    (hkeep : forall s, nthd s (A rr) = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (A rr) = true)
    (hwv : nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (V rr) = b)
    (hrt : M.right q (symAt M t0 (h + 1 + (rv (x rr)).length)) = false)
    (hnx : M.next q (symAt M t0 (h + 1 + (rv (x rr)).length)) = r)
    (hkr : forall s, nthd s (A rr) = true -> Keep M r s false)
    (hoth : forall i, i < R -> Nat.beq i rr = false ->
      nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (A i) =
        nthd (symAt M t0 (h + 1 + (rv (x rr)).length)) (A i) /\
      nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (V i) =
        nthd (symAt M t0 (h + 1 + (rv (x rr)).length)) (V i)) :
    RegsAt (tmRun M ((rv (x rr)).length + 1 + (rv (x rr)).length) (TCk.mk t0 (h + 1) q)).tape A V R h
      (upd x rr (b :: x rr)) /\
    (tmRun M ((rv (x rr)).length + 1 + (rv (x rr)).length) (TCk.mk t0 (h + 1) q)).pos = h /\
    (tmRun M ((rv (x rr)).length + 1 + (rv (x rr)).length) (TCk.mk t0 (h + 1) q)).q = r := by
  have hp := push_ret M t0 (A rr) (V rr) h q r b (rv (x rr)) (hAV rr hR).1 (hAV rr hR).2 (hl rr hR)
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
    exact push_other M t0 (A rr) (V rr) h q r (rv (x rr)) (hAV rr hR).1 (hl rr hR) b (hAV rr hR).2
      hkeep hwa hwv hrt hnx hkr (A i) (V i) (h + 1) (rv (x i)) (hAV i hi).1 (hAV i hi).2 (hl i hi)
      (hoth i hi e).1 (hoth i hi e).2

theorem pop_empty_simH (M : TMk) (A V : Nat -> Nat) (R h : Nat) (x : Nat -> List Bool) (t0 : Tape)
    (q e : List Bool) (rr : Nat) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x) (hx : x rr = [])
    (hturn : Turn M q e (symAt M t0 (h + 1))) :
    RegsAt (tmRun M 1 (TCk.mk t0 (h + 1) q)).tape A V R h x /\
    (tmRun M 1 (TCk.mk t0 (h + 1) q)).pos = h /\
    (tmRun M 1 (TCk.mk t0 (h + 1) q)).q = e := by
  have hrr : Lay t0 (A rr) (V rr) (h + 1) [] := by
    have h' := hl rr hR
    rw [hx] at h'
    exact h'
  have hp := pop_empty M t0 (A rr) (V rr) h q e (hAV rr hR).1 (hAV rr hR).2 hrr hturn
  have hT : TEq M (tmRun M 1 (TCk.mk t0 (h + 1) q)).tape t0 := tapeN_keep M t0 (h + 1) q hturn.wr
  refine And.intro ?_ (And.intro hp.2.1 hp.2.2)
  intro i hi
  exact lay_teq M _ _ (A i) (V i) hT (hAV i hi).1 (hAV i hi).2 (rv (x i)) (h + 1) (hl i hi)

theorem pop_cons_simH (M : TMk) (A V : Nat -> Nat) (R h : Nat) (x : Nat -> List Bool) (t0 : Tape)
    (q q1 : List Bool) (rr : Nat) (b : Bool) (tl : List Bool) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x) (hx : x rr = b :: tl)
    (hkeep : forall s, nthd s (A rr) = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (h + 1 + (rv tl ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (h + 1 + (rv tl).length))) (A rr) = false)
    (hrt : M.right q1 (symAt M t0 (h + 1 + (rv tl).length)) = false)
    (hkr : forall s, nthd s (A rr) = true -> Keep M (M.next q1 (symAt M t0 (h + 1 + (rv tl).length))) s false)
    (hoth : forall i, i < R -> Nat.beq i rr = false ->
      nthd (M.write q1 (symAt M t0 (h + 1 + (rv tl).length))) (A i) =
        nthd (symAt M t0 (h + 1 + (rv tl).length)) (A i) /\
      nthd (M.write q1 (symAt M t0 (h + 1 + (rv tl).length))) (V i) =
        nthd (symAt M t0 (h + 1 + (rv tl).length)) (V i)) :
    RegsAt (tmRun M ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) (TCk.mk t0 (h + 1) q)).tape A V R h
      (upd x rr tl) /\
    (tmRun M ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) (TCk.mk t0 (h + 1) q)).pos = h /\
    (tmRun M ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length) (TCk.mk t0 (h + 1) q)).q =
      M.next q1 (symAt M t0 (h + 1 + (rv tl).length)) /\
    nthd (symAt M t0 (h + 1 + (rv tl).length)) (V rr) = b := by
  have hrr : Lay t0 (A rr) (V rr) (h + 1) (rv tl ++ [b]) := by
    have h' := hl rr hR
    rw [hx] at h'
    exact h'
  have hp := pop_ret M t0 (A rr) (V rr) h q q1 b (rv tl) (hAV rr hR).1 (hAV rr hR).2 hrr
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
    exact pop_other M t0 (A rr) (V rr) h q q1 b (rv tl) (hAV rr hR).1 (hAV rr hR).2 hrr
      hkeep hturn herase hrt hkr (A i) (V i) (h + 1) (rv (x i)) (hAV i hi).1 (hAV i hi).2 (hl i hi)
      (hoth i hi e).1 (hoth i hi e).2

/-! ## One whole register machine step -/

/-- The jump target of a pop on a nonempty register: o on 1, z on 0. -/
def bsel : Bool -> Nat -> Nat -> Nat
  | true, o, _ => o
  | false, _, z => z

theorem pop_step_cons (p : List Ins) (pc : Nat) (x : Nat -> List Bool) (rr e z o : Nat) (b : Bool)
    (tl : List Bool) (hins : nthI p pc = some (Ins.pop rr e z o)) (hx : x rr = b :: tl) :
    step p (Cfg.mk pc x) = Cfg.mk (bsel b o z) (upd x rr tl) := by
  show exec (Cfg.mk pc x) (nthI p pc) = _
  rw [hins]
  show popTo (Cfg.mk pc x) rr e z o (x rr) = _
  rw [hx]
  cases b with
  | false => rfl
  | true => rfl

theorem sim_push (M : TMk) (A V : Nat -> Nat) (R h : Nat) (code : Nat -> List Bool) (p : List Ins)
    (pc : Nat) (x : Nat -> List Bool) (t0 : Tape) (q : List Bool) (rr : Nat) (b : Bool)
    (hins : nthI p pc = some (Ins.push rr b)) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x)
    (hf : Fwd M (code pc) q (symAt M t0 h))
    (hkeep : forall s, nthd s (A rr) = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (A rr) = true)
    (hwv : nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (V rr) = b)
    (hrt : M.right q (symAt M t0 (h + 1 + (rv (x rr)).length)) = false)
    (hnx : M.next q (symAt M t0 (h + 1 + (rv (x rr)).length)) = code (pc + 1))
    (hkr : forall s, nthd s (A rr) = true -> Keep M (code (pc + 1)) s false)
    (hoth : forall i, i < R -> Nat.beq i rr = false ->
      nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (A i) =
        nthd (symAt M t0 (h + 1 + (rv (x rr)).length)) (A i) /\
      nthd (M.write q (symAt M t0 (h + 1 + (rv (x rr)).length))) (V i) =
        nthd (symAt M t0 (h + 1 + (rv (x rr)).length)) (V i)) :
    Sim M A V R h code
      (tmRun M (1 + ((rv (x rr)).length + 1 + (rv (x rr)).length)) (TCk.mk t0 h (code pc)))
      (step p (Cfg.mk pc x)) := by
  have hs := push_simH M A V R h x t0 q (code (pc + 1)) rr b hR hAV hl hkeep hwa hwv hrt hnx hkr hoth
  have hc := after_enter M t0 h (code pc) q hf ((rv (x rr)).length + 1 + (rv (x rr)).length)
  have e : step p (Cfg.mk pc x) = Cfg.mk (pc + 1) (upd x rr (b :: x rr)) := by
    show exec (Cfg.mk pc x) (nthI p pc) = _
    rw [hins]
    rfl
  rw [e]
  exact sim_of M A V R h code _ _ hc hAV (pc + 1) _ hs.2.1 hs.2.2 hs.1

theorem sim_pop_empty (M : TMk) (A V : Nat -> Nat) (R h : Nat) (code : Nat -> List Bool) (p : List Ins)
    (pc : Nat) (x : Nat -> List Bool) (t0 : Tape) (q : List Bool) (rr e z o : Nat)
    (hins : nthI p pc = some (Ins.pop rr e z o)) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x) (hx : x rr = [])
    (hf : Fwd M (code pc) q (symAt M t0 h))
    (hturn : Turn M q (code e) (symAt M t0 (h + 1))) :
    Sim M A V R h code (tmRun M (1 + 1) (TCk.mk t0 h (code pc))) (step p (Cfg.mk pc x)) := by
  have hs := pop_empty_simH M A V R h x t0 q (code e) rr hR hAV hl hx hturn
  have hc := after_enter M t0 h (code pc) q hf 1
  have es : step p (Cfg.mk pc x) = Cfg.mk e x := by
    show exec (Cfg.mk pc x) (nthI p pc) = _
    rw [hins]
    show popTo (Cfg.mk pc x) rr e z o (x rr) = _
    rw [hx]
    rfl
  rw [es]
  exact sim_of M A V R h code _ _ hc hAV e x hs.2.1 hs.2.2 hs.1

theorem sim_pop_cons (M : TMk) (A V : Nat -> Nat) (R h : Nat) (code : Nat -> List Bool) (p : List Ins)
    (pc : Nat) (x : Nat -> List Bool) (t0 : Tape) (q q1 : List Bool) (rr e z o : Nat) (b : Bool)
    (tl : List Bool)
    (hins : nthI p pc = some (Ins.pop rr e z o)) (hR : rr < R)
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x) (hx : x rr = b :: tl)
    (hf : Fwd M (code pc) q (symAt M t0 h))
    (hkeep : forall s, nthd s (A rr) = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (h + 1 + (rv tl ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (h + 1 + (rv tl).length))) (A rr) = false)
    (hrt : M.right q1 (symAt M t0 (h + 1 + (rv tl).length)) = false)
    (hnx : M.next q1 (symAt M t0 (h + 1 + (rv tl).length)) = code (bsel b o z))
    (hkr : forall s, nthd s (A rr) = true -> Keep M (code (bsel b o z)) s false)
    (hoth : forall i, i < R -> Nat.beq i rr = false ->
      nthd (M.write q1 (symAt M t0 (h + 1 + (rv tl).length))) (A i) =
        nthd (symAt M t0 (h + 1 + (rv tl).length)) (A i) /\
      nthd (M.write q1 (symAt M t0 (h + 1 + (rv tl).length))) (V i) =
        nthd (symAt M t0 (h + 1 + (rv tl).length)) (V i)) :
    Sim M A V R h code
      (tmRun M (1 + ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length)) (TCk.mk t0 h (code pc)))
      (step p (Cfg.mk pc x)) := by
  have hkr' : forall s, nthd s (A rr) = true -> Keep M (M.next q1 (symAt M t0 (h + 1 + (rv tl).length))) s false := by
    rw [hnx]; exact hkr
  have hs := pop_cons_simH M A V R h x t0 q q1 rr b tl hR hAV hl hx hkeep hturn herase hrt hkr' hoth
  have hc := after_enter M t0 h (code pc) q hf ((rv tl ++ [b]).length + 1 + 1 + (rv tl).length)
  rw [pop_step_cons p pc x rr e z o b tl hins hx]
  exact sim_of M A V R h code _ _ hc hAV (bsel b o z) _ hs.2.1 (hs.2.2.1.trans hnx) hs.1

theorem sim_jmp (M : TMk) (A V : Nat -> Nat) (R h : Nat) (code : Nat -> List Bool) (p : List Ins)
    (pc : Nat) (x : Nat -> List Bool) (t0 : Tape) (q : List Bool) (l : Nat)
    (hins : nthI p pc = some (Ins.jmp l))
    (hAV : forall i, i < R -> A i < M.k + 1 /\ V i < M.k + 1)
    (hl : RegsAt t0 A V R h x)
    (hf : Fwd M (code pc) q (symAt M t0 h))
    (hturn : Turn M q (code l) (symAt M t0 (h + 1))) :
    Sim M A V R h code (tmRun M (1 + 1) (TCk.mk t0 h (code pc))) (step p (Cfg.mk pc x)) := by
  have hc := ceq_trans M _ _ _ (after_enter M t0 h (code pc) q hf 1) (back M t0 h q (code l) hturn)
  have es : step p (Cfg.mk pc x) = Cfg.mk l x := by
    show exec (Cfg.mk pc x) (nthI p pc) = _
    rw [hins]
    rfl
  rw [es]
  exact sim_of M A V R h code _ (TCk.mk t0 h (code l)) hc hAV l x rfl rfl hl

end Found.Pnp53

#print axioms Found.Pnp53.enter
#print axioms Found.Pnp53.after_enter
#print axioms Found.Pnp53.back
#print axioms Found.Pnp53.sim_of
#print axioms Found.Pnp53.push_simH
#print axioms Found.Pnp53.pop_empty_simH
#print axioms Found.Pnp53.pop_cons_simH
#print axioms Found.Pnp53.pop_step_cons
#print axioms Found.Pnp53.sim_push
#print axioms Found.Pnp53.sim_pop_empty
#print axioms Found.Pnp53.sim_pop_cons
#print axioms Found.Pnp53.sim_jmp
