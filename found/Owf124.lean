/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 124. found/Owf124 -- a concrete machine model with output: staged register
  machines (T332L, step L1).

  A program is a list of register-machine programs (stages, Pnp20).  On fuel t the first
  stage is run until the first step k <= t at which it has ended (Owf4.resRM: counter at the
  end, output in register 16); its output is fed to the remaining stages with the remaining
  fuel t - k.  Sequencing is list append.  This is a value of the abstract model Pnp3.OM:
    * res_cases, res_step, res_mono, res_len: a stage that has ended stays ended with the same
      output, and its output has at most k bits;
    * srch_mono, srch_len, srch_hit, srch_seq: the fuel split;
    * prun_mono, prun_mono_add, prun_len, prun_seq: monotone in fuel, output length bound,
      sequencing;
    * RMS: the model (fuel_mono, out_le, seq_run);
    * stage_of_res, res_of_stage: a one-stage program is the register machine itself.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp86
import found.Pnp38
import lib.Semi

namespace Found.Owf124

open Found.Pnp3 (OM)
open Found.Pnp20 (Ins Cfg run nthI)
open Found.Pnp59 (inpR)
open Found.Owf4 (resRM selOL)

def pick : Option (List Bool) -> (List Bool -> Option (List Bool)) -> Option (List Bool) -> Option (List Bool)
  | none, _, d => d
  | some y, f, _ => f y

/-- Fuel split: try the first stage at k steps; remaining fuel r. -/
def srch (g : Nat -> List Bool -> Option (List Bool)) (I : List Ins) (x : List Bool) :
    Nat -> Nat -> Option (List Bool)
  | k, 0 => pick (resRM I k x) (g 0) none
  | k, r + 1 => pick (resRM I k x) (g (r + 1)) (srch g I x (k + 1) r)

def prun : List (List Ins) -> Nat -> List Bool -> Option (List Bool)
  | [], _, x => some x
  | I :: ps, t, x => srch (prun ps) I x 0 t

theorem succ_add' (a : Nat) : forall b : Nat, a + 1 + b = a + b + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add' a b)

/-! ## One stage -/

theorem res_cases (I : List Ins) (k : Nat) (x y : List Bool) (h : resRM I k x = some y) :
    (run I k (Cfg.mk 0 (inpR x))).pc = I.length /\ (run I k (Cfg.mk 0 (inpR x))).regs 16 = y := by
  have h' : selOL (Nat.beq (run I k (Cfg.mk 0 (inpR x))).pc I.length)
      (some ((run I k (Cfg.mk 0 (inpR x))).regs 16)) none = some y := h
  cases hb : Nat.beq (run I k (Cfg.mk 0 (inpR x))).pc I.length with
  | false => rw [hb] at h'; cases h'
  | true =>
    rw [hb] at h'
    have h2 : some ((run I k (Cfg.mk 0 (inpR x))).regs 16) = some y := h'
    cases h2
    exact And.intro (Nat.eq_of_beq_eq_true hb) rfl

theorem res_step (I : List Ins) (k : Nat) (x y : List Bool) (h : resRM I k x = some y) :
    resRM I (k + 1) x = some y := by
  have hc := res_cases I k x y h
  have e : run I (k + 1) (Cfg.mk 0 (inpR x)) = run I k (Cfg.mk 0 (inpR x)) := by
    rw [Found.Pnp20.run_add]
    exact Found.Pnp72.run_halt I _ (by rw [hc.1]; exact Found.Pnp85.nthI_len I) 1
  show selOL (Nat.beq (run I (k + 1) (Cfg.mk 0 (inpR x))).pc I.length)
      (some ((run I (k + 1) (Cfg.mk 0 (inpR x))).regs 16)) none = some y
  rw [e]
  exact h

theorem res_mono (I : List Ins) (k : Nat) (x y : List Bool) (h : resRM I k x = some y) :
    forall m, resRM I (k + m) x = some y
  | 0 => h
  | m + 1 => res_step I (k + m) x y (res_mono I k x y h m)

theorem res_len (I : List Ins) (k : Nat) (x y : List Bool) (h : resRM I k x = some y) :
    y.length <= k := by
  have hc := res_cases I k x y h
  rw [hc.2.symm]
  have a := Found.Pnp38.len_run I 16 k (Cfg.mk 0 (inpR x))
  have e : (inpR x 16).length = 0 := rfl
  rw [e, Nat.zero_add] at a
  exact a

/-! ## The fuel split -/

theorem srch_hit (g : Nat -> List Bool -> Option (List Bool)) (I : List Ins) (x : List Bool) (k : Nat)
    (y : List Bool) (h : resRM I k x = some y) : forall t, srch g I x k t = g t y
  | 0 => by show pick (resRM I k x) (g 0) none = g 0 y; rw [h]; rfl
  | t + 1 => by
    show pick (resRM I k x) (g (t + 1)) (srch g I x (k + 1) t) = g (t + 1) y
    rw [h]; rfl

theorem srch_mono (g : Nat -> List Bool -> Option (List Bool)) (I : List Ins) (x : List Bool)
    (gm : forall r y z, g r y = some z -> g (r + 1) y = some z) :
    forall r k z, srch g I x k r = some z -> srch g I x k (r + 1) = some z := by
  intro r
  induction r with
  | zero =>
    intro k z h
    have h' : pick (resRM I k x) (g 0) none = some z := h
    cases hr : resRM I k x with
    | none => rw [hr] at h'; cases h'
    | some y =>
      rw [hr] at h'
      rw [srch_hit g I x k y hr]
      exact gm 0 y z h'
  | succ r ih =>
    intro k z h
    have h' : pick (resRM I k x) (g (r + 1)) (srch g I x (k + 1) r) = some z := h
    cases hr : resRM I k x with
    | none =>
      rw [hr] at h'
      show pick (resRM I k x) (g (r + 1 + 1)) (srch g I x (k + 1) (r + 1)) = some z
      rw [hr]
      exact ih (k + 1) z h'
    | some y =>
      rw [hr] at h'
      rw [srch_hit g I x k y hr]
      exact gm (r + 1) y z h'

theorem srch_len (g : Nat -> List Bool -> Option (List Bool)) (I : List Ins) (x : List Bool)
    (gl : forall r y z, g r y = some z -> z.length <= r + y.length) :
    forall r k z, srch g I x k r = some z -> z.length <= k + r + x.length := by
  intro r
  induction r with
  | zero =>
    intro k z h
    have h' : pick (resRM I k x) (g 0) none = some z := h
    cases hr : resRM I k x with
    | none => rw [hr] at h'; cases h'
    | some y =>
      rw [hr] at h'
      have a := gl 0 y z h'
      rw [Nat.zero_add] at a
      exact Nat.le_trans a (Nat.le_trans (res_len I k x y hr) (Nat.le_add_right _ _))
  | succ r ih =>
    intro k z h
    have h' : pick (resRM I k x) (g (r + 1)) (srch g I x (k + 1) r) = some z := h
    cases hr : resRM I k x with
    | none =>
      rw [hr] at h'
      have a := ih (k + 1) z h'
      have e : k + 1 + r + x.length = k + (r + 1) + x.length := by
        generalize x.length = L
        lib_nat
      rw [e] at a
      exact a
    | some y =>
      rw [hr] at h'
      have a := Nat.le_trans (gl (r + 1) y z h') (Nat.add_le_add_left (res_len I k x y hr) _)
      have e : r + 1 + k = k + (r + 1) + 0 := by lib_nat
      rw [e] at a
      exact Nat.le_trans a (Nat.add_le_add_left (Nat.zero_le _) _)

theorem srch_seq (g g' h : Nat -> List Bool -> Option (List Bool)) (I : List Ins) (x : List Bool)
    (P : forall r y w s v, g r y = some w -> h s w = some v -> g' (r + s) y = some v) (s : Nat) (v : List Bool) :
    forall r k w, srch g I x k r = some w -> h s w = some v -> srch g' I x k (r + s) = some v := by
  intro r
  induction r with
  | zero =>
    intro k w hw hv
    have h' : pick (resRM I k x) (g 0) none = some w := hw
    cases hr : resRM I k x with
    | none => rw [hr] at h'; cases h'
    | some y =>
      rw [hr] at h'
      rw [srch_hit g' I x k y hr]
      exact P 0 y w s v h' hv
  | succ r ih =>
    intro k w hw hv
    have h' : pick (resRM I k x) (g (r + 1)) (srch g I x (k + 1) r) = some w := hw
    rw [succ_add']
    show pick (resRM I k x) (g' (r + s + 1)) (srch g' I x (k + 1) (r + s)) = some v
    cases hr : resRM I k x with
    | none =>
      rw [hr] at h'
      exact ih (k + 1) w h' hv
    | some y =>
      rw [hr] at h'
      have a := P (r + 1) y w s v h' hv
      rw [succ_add'] at a
      exact a

/-! ## Staged programs -/

theorem prun_mono : forall (ps : List (List Ins)) t x z, prun ps t x = some z -> prun ps (t + 1) x = some z
  | [], _, _, _, h => h
  | I :: ps, t, x, z, h => srch_mono (prun ps) I x (fun r y z => prun_mono ps r y z) t 0 z h

theorem prun_mono_add (ps : List (List Ins)) (t : Nat) (x z : List Bool) (h : prun ps t x = some z) :
    forall m, prun ps (t + m) x = some z
  | 0 => h
  | m + 1 => prun_mono ps (t + m) x z (prun_mono_add ps t x z h m)

theorem prun_len : forall (ps : List (List Ins)) t x z, prun ps t x = some z -> z.length <= t + x.length
  | [], t, x, z, h => by
    cases h
    exact Nat.le_add_left _ _
  | I :: ps, t, x, z, h => by
    have a := srch_len (prun ps) I x (fun r y z => prun_len ps r y z) t 0 z h
    rw [Nat.zero_add] at a
    exact a

theorem prun_seq : forall (p q : List (List Ins)) t s x y z,
    prun p t x = some y -> prun q s y = some z -> prun (p ++ q) (t + s) x = some z
  | [], q, t, s, x, y, z, hy, hz => by
    cases hy
    rw [Nat.add_comm]
    exact prun_mono_add q s x z hz t
  | I :: ps, q, t, s, x, y, z, hy, hz =>
    srch_seq (prun ps) (prun (ps ++ q)) (prun q) I x
      (fun r y' w s' v h1 h2 => prun_seq ps q r s' y' w v h1 h2) s z t 0 y hy hz

/-- The staged register-machine model. -/
def RMS : OM where
  Prog := List (List Ins)
  run := prun
  seq := fun p q => p ++ q
  fuel_mono := by
    intro p t t' x y h ht
    cases Found.Pnp85.le_dest ht with
    | intro d hd => rw [hd.symm]; exact prun_mono_add p t x y h d
  out_le := fun p t x y h => prun_len p t x y h
  seq_run := fun p q t s x y z h1 h2 => prun_seq p q t s x y z h1 h2

/-! ## One stage is the register machine -/

theorem srch_const_of (I : List Ins) (x y : List Bool) :
    forall r k, resRM I (k + r) x = some y -> srch (fun _ v => some v) I x k r = some y := by
  intro r
  induction r with
  | zero => intro k h; rw [srch_hit _ I x k y h]
  | succ r ih =>
    intro k h
    show pick (resRM I k x) (fun v => some v) (srch (fun _ v => some v) I x (k + 1) r) = some y
    cases hr : resRM I k x with
    | none =>
      apply ih (k + 1)
      rw [succ_add' k r]
      exact h
    | some y' =>
      have a := res_mono I k x y' hr (r + 1)
      rw [h] at a
      cases a
      rfl

theorem srch_const_to (I : List Ins) (x y : List Bool) :
    forall r k, srch (fun _ v => some v) I x k r = some y -> resRM I (k + r) x = some y := by
  intro r
  induction r with
  | zero =>
    intro k h
    have h' : pick (resRM I k x) (fun v => some v) none = some y := h
    cases hr : resRM I k x with
    | none => rw [hr] at h'; cases h'
    | some y' => rw [hr] at h'; cases h'; rfl
  | succ r ih =>
    intro k h
    have h' : pick (resRM I k x) (fun v => some v) (srch (fun _ v => some v) I x (k + 1) r) = some y := h
    cases hr : resRM I k x with
    | none =>
      rw [hr] at h'
      have a := ih (k + 1) h'
      rw [succ_add'] at a
      exact a
    | some y' =>
      rw [hr] at h'
      cases h'
      exact res_mono I k x y hr (r + 1)

theorem stage_of_res (I : List Ins) (t : Nat) (x y : List Bool) (h : resRM I t x = some y) :
    prun [I] t x = some y :=
  srch_const_of I x y t 0 (by rw [Nat.zero_add]; exact h)

theorem res_of_stage (I : List Ins) (t : Nat) (x y : List Bool) (h : prun [I] t x = some y) :
    resRM I t x = some y := by
  have a := srch_const_to I x y t 0 h
  rw [Nat.zero_add] at a
  exact a

end Found.Owf124

#print axioms Found.Owf124.succ_add'
#print axioms Found.Owf124.res_cases
#print axioms Found.Owf124.res_step
#print axioms Found.Owf124.res_mono
#print axioms Found.Owf124.res_len
#print axioms Found.Owf124.srch_hit
#print axioms Found.Owf124.srch_mono
#print axioms Found.Owf124.srch_len
#print axioms Found.Owf124.srch_seq
#print axioms Found.Owf124.prun_mono
#print axioms Found.Owf124.prun_mono_add
#print axioms Found.Owf124.prun_len
#print axioms Found.Owf124.prun_seq
#print axioms Found.Owf124.RMS
#print axioms Found.Owf124.srch_const_of
#print axioms Found.Owf124.srch_const_to
#print axioms Found.Owf124.stage_of_res
#print axioms Found.Owf124.res_of_stage
