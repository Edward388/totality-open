/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 45. found/Pnp45 -- sweeps of the multi-track machine (CL3c, 3).

  A register instruction is simulated by the multi-track machine of Pnp43/Pnp44 in a
  number of steps linear in the register lengths: the head sweeps over a register track
  to its end and back. This piece proves the sweep itself, for any machine M:
    * tapes agreeing on the tracks 0..k (TEq) have the same symbols and step to tapes
      agreeing on the tracks 0..k, with the same head and state;
    * sweepR: if for d < n the machine in state q reading the symbol of cell pos + d keeps
      the state, writes the symbol back and moves right, then after n steps the head is
      at pos + n, the state is q and the tape agrees with the start on every track;
    * sweepL: the same moving left over pos + 1 .. pos + n, from pos + n down to pos.
  So a sweep over n cells costs exactly n steps. It relativizes (a tool; PNP_MAP.md).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp44

namespace Found.Pnp45

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp10 (read_ext_k)
open Found.Pnp12 (sel selN)
open Found.Pnp43
open Found.Pnp44

variable (M : TMk)

/-- Tapes agreeing on the tracks 0..k. -/
def TEq (t u : Tape) : Prop := forall j i, i < M.k + 1 -> t j i = u j i

theorem nthd_read (f : Nat -> Bool) : forall n k i, i < n -> nthd (read f k n) i = f (k + i) := by
  intro n
  induction n with
  | zero => intro k i h; exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    intro k i h
    cases i with
    | zero => rfl
    | succ i =>
      show nthd (read f (k + 1) n) i = f (k + (i + 1))
      rw [ih (k + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm k 1 i, Nat.add_assoc k i 1]

theorem symAt_ext (t u : Tape) (h : TEq M t u) (p : Nat) : symAt M t p = symAt M u p :=
  read_ext_k (t p) (u p) (M.k + 1) (fun i hi => h p i hi)

/-- Writing back the symbol read leaves every track as it was. -/
theorem tapeN_keep (t : Tape) (p : Nat) (q : List Bool) (hw : M.write q (symAt M t p) = symAt M t p) :
    TEq M (tapeN M t p q) t := by
  intro j i hi
  show sel (Nat.beq j p) (nthd (M.write q (symAt M t p)) i) (t j i) = t j i
  cases h : Nat.beq j p with
  | false => rfl
  | true =>
    have e : j = p := Found.Pnp2.beq_eq j p h
    rw [e, hw]
    show nthd (read (t p) 0 (M.k + 1)) i = t p i
    rw [nthd_read (t p) (M.k + 1) 0 i hi, Nat.zero_add]

theorem teq_trans (a b c : Tape) (h1 : TEq M a b) (h2 : TEq M b c) : TEq M a c :=
  fun j i hi => (h1 j i hi).trans (h2 j i hi)

/-- One step in a state that keeps itself and writes back. -/
structure Keep (q : List Bool) (s : List Bool) (r : Bool) : Prop where
  nx : M.next q s = q
  wr : M.write q s = s
  rt : M.right q s = r

theorem step_keep (t t0 : Tape) (p : Nat) (q : List Bool) (r : Bool)
    (ht : TEq M t t0) (hk : Keep M q (symAt M t0 p) r) :
    TEq M (tmStep M (TCk.mk t p q)).tape t0 /\
    (tmStep M (TCk.mk t p q)).pos = selN r (p + 1) (p - 1) /\
    (tmStep M (TCk.mk t p q)).q = q := by
  have es : symAt M t p = symAt M t0 p := symAt_ext M t t0 ht p
  refine And.intro ?_ (And.intro ?_ ?_)
  · show TEq M (tapeN M t p q) t0
    have hw : M.write q (symAt M t p) = symAt M t p := by rw [es]; exact hk.wr
    exact teq_trans M _ _ _ (tapeN_keep M t p q hw) ht
  · show selN (M.right q (symAt M t p)) (p + 1) (p - 1) = selN r (p + 1) (p - 1)
    rw [es, hk.rt]
  · show M.next q (symAt M t p) = q
    rw [es]; exact hk.nx

/-- Sweep right over n cells: n steps. -/
theorem sweepR (t0 : Tape) (pos : Nat) (q : List Bool) :
    forall n, (forall d, d < n -> Keep M q (symAt M t0 (pos + d)) true) ->
    TEq M (tmRun M n (TCk.mk t0 pos q)).tape t0 /\
    (tmRun M n (TCk.mk t0 pos q)).pos = pos + n /\
    (tmRun M n (TCk.mk t0 pos q)).q = q := by
  intro n
  induction n with
  | zero =>
    intro _
    exact And.intro (fun _ _ _ => rfl) (And.intro rfl rfl)
  | succ n ih =>
    intro hk
    have h := ih (fun d hd => hk d (Nat.lt_succ_of_lt hd))
    have e : tmRun M n (TCk.mk t0 pos q) =
        TCk.mk (tmRun M n (TCk.mk t0 pos q)).tape (pos + n) q := by
      cases c : tmRun M n (TCk.mk t0 pos q) with
      | mk tp ps qq =>
        rw [c] at h
        have e1 : ps = pos + n := h.2.1
        have e2 : qq = q := h.2.2
        rw [e1, e2]
    have s := step_keep M (tmRun M n (TCk.mk t0 pos q)).tape t0 (pos + n) q true h.1
      (hk n (Nat.lt_succ_self n))
    show TEq M (tmStep M (tmRun M n (TCk.mk t0 pos q))).tape t0 /\
      (tmStep M (tmRun M n (TCk.mk t0 pos q))).pos = pos + n + 1 /\
      (tmStep M (tmRun M n (TCk.mk t0 pos q))).q = q
    rw [e]
    exact s

/-- Sweep left over the cells pos + 1 .. pos + n, from pos + n down to pos: n steps. -/
theorem sweepL : forall n (t0 : Tape) (pos : Nat) (q : List Bool),
    (forall d, d < n -> Keep M q (symAt M t0 (pos + 1 + d)) false) ->
    TEq M (tmRun M n (TCk.mk t0 (pos + n) q)).tape t0 /\
    (tmRun M n (TCk.mk t0 (pos + n) q)).pos = pos /\
    (tmRun M n (TCk.mk t0 (pos + n) q)).q = q := by
  intro n
  induction n with
  | zero =>
    intro t0 pos q _
    exact And.intro (fun _ _ _ => rfl) (And.intro rfl rfl)
  | succ n ih =>
    intro t0 pos q hk
    have h := ih t0 (pos + 1) q (fun d hd => by
      have e : pos + 1 + 1 + d = pos + 1 + (d + 1) := by rw [Nat.add_assoc (pos + 1) 1 d, Nat.add_comm 1 d]
      rw [e]; exact hk (d + 1) (Nat.succ_lt_succ hd))
    have e0 : pos + (n + 1) = pos + 1 + n := by
      rw [Nat.add_assoc, Nat.add_comm n 1]
    rw [e0]
    have e : tmRun M n (TCk.mk t0 (pos + 1 + n) q) =
        TCk.mk (tmRun M n (TCk.mk t0 (pos + 1 + n) q)).tape (pos + 1) q := by
      cases c : tmRun M n (TCk.mk t0 (pos + 1 + n) q) with
      | mk tp ps qq =>
        rw [c] at h
        have e1 : ps = pos + 1 := h.2.1
        have e2 : qq = q := h.2.2
        rw [e1, e2]
    have hlast : Keep M q (symAt M t0 (pos + 1)) false := hk 0 (Nat.zero_lt_succ n)
    have s := step_keep M (tmRun M n (TCk.mk t0 (pos + 1 + n) q)).tape t0 (pos + 1) q false h.1 hlast
    show TEq M (tmStep M (tmRun M n (TCk.mk t0 (pos + 1 + n) q))).tape t0 /\
      (tmStep M (tmRun M n (TCk.mk t0 (pos + 1 + n) q))).pos = pos /\
      (tmStep M (tmRun M n (TCk.mk t0 (pos + 1 + n) q))).q = q
    rw [e]
    exact s

end Found.Pnp45

#print axioms Found.Pnp45.nthd_read
#print axioms Found.Pnp45.symAt_ext
#print axioms Found.Pnp45.tapeN_keep
#print axioms Found.Pnp45.teq_trans
#print axioms Found.Pnp45.step_keep
#print axioms Found.Pnp45.sweepR
#print axioms Found.Pnp45.sweepL
