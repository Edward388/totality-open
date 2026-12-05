/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 69. found/Pnp69 -- calling a program inside another (toward search-to-decision,
  open lemma O5).

  A program D, relocated by k registers (Pnp67) and placed at offset o in prog (Pnp21 Frag),
  is a subroutine: if D alone runs from 0 on registers x to its end |D| with registers xf,
  staying on its instructions (Pnp68 Inside), then prog runs from o on any registers y that
  hold x from register k on, to o + |D|, with registers that hold xf from k on and keep the
  registers below k. Proved:
    * relocP_len: relocation keeps the length;
    * inside_reloc: the relocated run stays inside when the original does;
    * call_run: the subroutine call.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp67
import found.Pnp68

namespace Found.Pnp69

open Found.Pnp20 (Ins Cfg nthI run)
open Found.Pnp21 (Frag Runs)
open Found.Pnp67 (relocI relocP optMap nthI_reloc Rel run_reloc)
open Found.Pnp68 (Inside frag_runs)

theorem relocP_len (k : Nat) : forall p : List Ins, (relocP k p).length = p.length := by
  intro p
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg Nat.succ ih

theorem inside_reloc (k : Nat) (D : List Ins) (n : Nat) (x y y0 : Nat -> List Bool) (h : Rel k x y y0)
    (hin : Inside D n (Cfg.mk 0 x)) : Inside (relocP k D) n (Cfg.mk 0 y) := by
  intro m hm
  have r := run_reloc k D m (Cfg.mk 0 x) (Cfg.mk 0 y) y0 rfl h
  cases hin m hm with
  | intro ins hi =>
    refine Exists.intro (relocI k ins) ?_
    rw [r.1, nthI_reloc, hi]
    rfl

theorem call_run (prog : List Ins) (o k : Nat) (D : List Ins) (hf : Frag prog o (relocP k D)) (n : Nat)
    (x xf y y0 : Nat -> List Bool) (h : Rel k x y y0) (hr : Runs D n 0 x D.length xf)
    (hin : Inside D n (Cfg.mk 0 x)) :
    Exists fun z => Runs prog n o y (o + D.length) z /\ (forall i, z (i + k) = xf i) /\
      (forall i, i < k -> z i = y0 i) := by
  have r := run_reloc k D n (Cfg.mk 0 x) (Cfg.mk 0 y) y0 rfl h
  have hr' : Runs (relocP k D) n 0 y (relocP k D).length (run (relocP k D) n (Cfg.mk 0 y)).regs := by
    refine And.intro ?_ (fun _ => rfl)
    rw [r.1, hr.1, relocP_len]
  have fr := frag_runs prog o (relocP k D) hf n y _ hr' (inside_reloc k D n x y y0 h hin)
  rw [relocP_len] at fr
  refine Exists.intro _ (And.intro fr (And.intro (fun i => ?_) r.2.2))
  rw [r.2.1 i]
  exact hr.2 i

end Found.Pnp69

#print axioms Found.Pnp69.relocP_len
#print axioms Found.Pnp69.inside_reloc
#print axioms Found.Pnp69.call_run
