/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 68. found/Pnp68 -- a program placed as a fragment runs as it runs alone
  (toward search-to-decision, open lemma O5).

  If P sits at offset o in prog (Pnp21 Frag), every step of P from an instruction of P is a
  step of prog with the counter shifted by o. Proved:
    * frag_step: one step;
    * frag_run: n steps, as long as the run of P stays on instructions of P before step n;
    * frag_runs: in Runs form: a run of P from 0 to its end (pc = |P|) that stays inside is
      a run of prog from o to o + |P| with the same registers.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp21

namespace Found.Pnp68

open Found.Pnp20 (Ins Cfg nthI step exec popTo run)
open Found.Pnp21 (shift Frag Runs)

theorem frag_step (prog : List Ins) (o : Nat) (P : List Ins) (hf : Frag prog o P) (pc : Nat)
    (x : Nat -> List Bool) (ins : Ins) (hi : nthI P pc = some ins) :
    (step prog (Cfg.mk (o + pc) x)).pc = o + (step P (Cfg.mk pc x)).pc /\
    (step prog (Cfg.mk (o + pc) x)).regs = (step P (Cfg.mk pc x)).regs := by
  have hp : nthI prog (o + pc) = some (shift o ins) := hf pc ins hi
  show (exec (Cfg.mk (o + pc) x) (nthI prog (o + pc))).pc = o + (exec (Cfg.mk pc x) (nthI P pc)).pc /\
    (exec (Cfg.mk (o + pc) x) (nthI prog (o + pc))).regs = (exec (Cfg.mk pc x) (nthI P pc)).regs
  rw [hp, hi]
  cases ins with
  | push r b => exact And.intro (Nat.add_assoc o pc 1) rfl
  | pop r e z w =>
    show (popTo (Cfg.mk (o + pc) x) r (o + e) (o + z) (o + w) (x r)).pc = o + (popTo (Cfg.mk pc x) r e z w (x r)).pc /\
      (popTo (Cfg.mk (o + pc) x) r (o + e) (o + z) (o + w) (x r)).regs = (popTo (Cfg.mk pc x) r e z w (x r)).regs
    cases x r with
    | nil => exact And.intro rfl rfl
    | cons b t =>
      cases b with
      | false => exact And.intro rfl rfl
      | true => exact And.intro rfl rfl
  | jmp l => exact And.intro rfl rfl

/-- The run of P stays on its instructions before step n. -/
def Inside (P : List Ins) (n : Nat) (c : Cfg) : Prop :=
  forall m, m < n -> Exists fun ins => nthI P (run P m c).pc = some ins

theorem frag_run (prog : List Ins) (o : Nat) (P : List Ins) (hf : Frag prog o P) :
    forall n pc (x : Nat -> List Bool), Inside P n (Cfg.mk pc x) ->
      (run prog n (Cfg.mk (o + pc) x)).pc = o + (run P n (Cfg.mk pc x)).pc /\
      (run prog n (Cfg.mk (o + pc) x)).regs = (run P n (Cfg.mk pc x)).regs := by
  intro n
  induction n with
  | zero => intro pc x _; exact And.intro rfl rfl
  | succ n ih =>
    intro pc x hin
    cases hin 0 (Nat.succ_le_succ (Nat.zero_le n)) with
    | intro ins hi =>
      have s := frag_step prog o P hf pc x ins hi
      have e : step prog (Cfg.mk (o + pc) x) =
          Cfg.mk (o + (step P (Cfg.mk pc x)).pc) (step P (Cfg.mk pc x)).regs := by
        rw [(s.1).symm, (s.2).symm]
      have hin' : Inside P n (Cfg.mk (step P (Cfg.mk pc x)).pc (step P (Cfg.mk pc x)).regs) :=
        fun m hm => hin (m + 1) (Nat.succ_le_succ hm)
      show (run prog n (step prog (Cfg.mk (o + pc) x))).pc = o + (run P n (step P (Cfg.mk pc x))).pc /\
        (run prog n (step prog (Cfg.mk (o + pc) x))).regs = (run P n (step P (Cfg.mk pc x))).regs
      rw [e]
      exact ih _ _ hin'

theorem frag_runs (prog : List Ins) (o : Nat) (P : List Ins) (hf : Frag prog o P) (n : Nat)
    (x y : Nat -> List Bool) (hr : Runs P n 0 x P.length y) (hin : Inside P n (Cfg.mk 0 x)) :
    Runs prog n o x (o + P.length) y := by
  have r := frag_run prog o P hf n 0 x hin
  refine And.intro ?_ (fun i => ?_)
  · show (run prog n (Cfg.mk (o + 0) x)).pc = o + P.length
    rw [r.1, hr.1]
  · show (run prog n (Cfg.mk (o + 0) x)).regs i = y i
    rw [r.2]
    exact hr.2 i

end Found.Pnp68

#print axioms Found.Pnp68.frag_step
#print axioms Found.Pnp68.frag_run
#print axioms Found.Pnp68.frag_runs
