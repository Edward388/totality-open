/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 125. found/Owf125 -- the full-fuel staged register-machine model RMF and the
  advice-ignoring law with a length bound (T332L, steps L1-L2a).

  A program is a list of register-machine stages; on fuel t every stage is run for t steps
  (Owf4.resRM) on the output of the previous one.  A program of k stages costs at most k t
  register-machine steps, so polynomial budgets mean the same as for one machine; output
  register 16 starts empty in every stage, so every output has at most t bits.  Proved:
    * frun_mono, frun_len, frun_seq: the model laws; RMF : Pnp3.OM;
    * res_of_runs: a run that reaches the end gives the stage result;
    * unenc_res, move_res: the stage UNENC 13 16 maps enc u a to u reversed, MOVE 13 16
      reverses its input;
    * strip_run: the two-stage prefix stripP turns enc u a into u when 7 |u| + 3 <= t;
    * IgnoreLawB, ignore_rmf: the bounded advice-ignoring law holds in RMF for advice
      encoding enc u a and every length bound c -- the distinguisher on (a, u) has the same
      output as A on u at the larger budget b + 7 c + 3, without any hypothesis.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf124
import found.Owf3

namespace Found.Owf125

open Found.Pnp3 (OM PE pe)
open Found.Pnp20 (Ins Cfg run nthI revApp move move_run upd_same beq_refl')
open Found.Pnp21 (Runs)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM selOL)
open Found.Owf3 (acc)
open Found.Owf124 (pick res_step res_mono res_len)

def frun : List (List Ins) -> Nat -> List Bool -> Option (List Bool)
  | [], _, x => some x
  | I :: ps, t, x => pick (resRM I t x) (frun ps t) none

theorem frun_mono : forall (ps : List (List Ins)) t x z, frun ps t x = some z -> frun ps (t + 1) x = some z
  | [], _, _, _, h => h
  | I :: ps, t, x, z, h => by
    have h' : pick (resRM I t x) (frun ps t) none = some z := h
    cases hr : resRM I t x with
    | none => rw [hr] at h'; cases h'
    | some y =>
      rw [hr] at h'
      show pick (resRM I (t + 1) x) (frun ps (t + 1)) none = some z
      rw [res_step I t x y hr]
      exact frun_mono ps t y z h'

theorem frun_mono_add (ps : List (List Ins)) (t : Nat) (x z : List Bool) (h : frun ps t x = some z) :
    forall m, frun ps (t + m) x = some z
  | 0 => h
  | m + 1 => frun_mono ps (t + m) x z (frun_mono_add ps t x z h m)

theorem frun_len' : forall (ps : List (List Ins)) t x z, frun ps t x = some z -> z = x \/ z.length <= t
  | [], _, _, _, h => by cases h; exact Or.inl rfl
  | I :: ps, t, x, z, h => by
    have h' : pick (resRM I t x) (frun ps t) none = some z := h
    cases hr : resRM I t x with
    | none => rw [hr] at h'; cases h'
    | some y =>
      rw [hr] at h'
      cases frun_len' ps t y z h' with
      | inl e => rw [e]; exact Or.inr (res_len I t x y hr)
      | inr l => exact Or.inr l

theorem frun_len (ps : List (List Ins)) (t : Nat) (x z : List Bool) (h : frun ps t x = some z) :
    z.length <= t + x.length := by
  cases frun_len' ps t x z h with
  | inl e => rw [e]; exact Nat.le_add_left _ _
  | inr l => exact Nat.le_trans l (Nat.le_add_right _ _)

theorem frun_seq : forall (p q : List (List Ins)) t s x y z,
    frun p t x = some y -> frun q s y = some z -> frun (p ++ q) (t + s) x = some z
  | [], q, t, s, x, y, z, hy, hz => by
    cases hy
    rw [Nat.add_comm]
    exact frun_mono_add q s x z hz t
  | I :: ps, q, t, s, x, y, z, hy, hz => by
    have h' : pick (resRM I t x) (frun ps t) none = some y := hy
    cases hr : resRM I t x with
    | none => rw [hr] at h'; cases h'
    | some w =>
      rw [hr] at h'
      show pick (resRM I (t + s) x) (frun (ps ++ q) (t + s)) none = some z
      rw [res_mono I t x w hr s]
      exact frun_seq ps q t s w y z h' hz

/-- The full-fuel staged register-machine model. -/
def RMF : OM where
  Prog := List (List Ins)
  run := frun
  seq := fun p q => p ++ q
  fuel_mono := by
    intro p t t' x y h ht
    cases Found.Pnp85.le_dest ht with
    | intro d hd => rw [hd.symm]; exact frun_mono_add p t x y h d
  out_le := fun p t x y h => frun_len p t x y h
  seq_run := fun p q t s x y z h1 h2 => frun_seq p q t s x y z h1 h2

/-! ## Stage results from runs -/

theorem res_of_runs (I : List Ins) (N t : Nat) (z : List Bool) (y : Nat -> List Bool)
    (hr : Runs I N 0 (inpR z) I.length y) (h : N <= t) : resRM I t z = some (y 16) := by
  have hs := Found.Pnp85.run_stay I N t h (inpR z) y hr
  show selOL (Nat.beq (run I t (Cfg.mk 0 (inpR z))).pc I.length)
      (some ((run I t (Cfg.mk 0 (inpR z))).regs 16)) none = some (y 16)
  rw [hs.1, beq_refl', hs.2 16]
  rfl

theorem revApp_rr : forall (u m k : List Bool), revApp (revApp u m) k = revApp m (u ++ k)
  | [], _, _ => rfl
  | b :: u, m, k => revApp_rr u (b :: m) k

theorem app_nil' : forall u : List Bool, u ++ [] = u
  | [] => rfl
  | b :: u => congrArg (b :: ·) (app_nil' u)

theorem revApp_len : forall (u m : List Bool), (revApp u m).length = u.length + m.length
  | [], m => (Nat.zero_add _).symm
  | b :: u, m => by
    show (revApp u (b :: m)).length = (u.length + 1) + m.length
    rw [revApp_len u (b :: m)]
    show u.length + (m.length + 1) = _
    lib_nat

theorem rev_rev (u : List Bool) : revApp (revApp u []) [] = u := by
  rw [revApp_rr]
  exact app_nil' u

def unS : List Ins := Found.Pnp71.unencP 13 16

theorem unenc_res (u a : List Bool) (t : Nat) (h : 4 * u.length + 2 <= t) :
    resRM unS t (enc u a) = some (revApp u []) := by
  have hu : Found.Pnp71.UnAt unS 0 13 16 :=
    Found.Pnp71.UnAt.mk rfl rfl rfl rfl rfl rfl rfl
  have hr := Found.Pnp71.unenc_run unS 0 13 16 hu rfl a u (inpR (enc u a)) (inpR_13 _)
  rw [res_of_runs unS (4 * u.length + 2) t (enc u a) _ hr h]
  rfl

theorem move_res (v : List Bool) (t : Nat) (h : 3 * v.length + 1 <= t) :
    resRM (move 13 16) t v = some (revApp v []) := by
  have mr := move_run 13 16 rfl v [] (inpR v) (inpR_13 v) rfl
  have hr : Runs (move 13 16) (3 * v.length + 1) 0 (inpR v) (move 13 16).length
      (fun i => (run (move 13 16) (3 * v.length + 1) (Cfg.mk 0 (inpR v))).regs i) :=
    And.intro mr.1 (fun _ => rfl)
  rw [res_of_runs (move 13 16) _ t v _ hr h]
  exact congrArg some mr.2.2.1

def stripP : List (List Ins) := [unS, move 13 16]

theorem strip_run (A : List (List Ins)) (t : Nat) (u a : List Bool) (h : 7 * u.length + 3 <= t) :
    frun (stripP ++ A) t (enc u a) = frun A t u := by
  have e : 7 * u.length + 3 = (4 * u.length + 2) + (3 * u.length + 1) := by
    generalize u.length = L
    lib_nat
  rw [e] at h
  have h1 := Nat.le_trans (Nat.le_add_right _ _) h
  have h2 : 3 * (revApp u []).length + 1 <= t := by
    rw [revApp_len]
    exact Nat.le_trans (Nat.le_add_left _ _) h
  show pick (resRM unS t (enc u a)) (frun (move 13 16 :: A) t) none = frun A t u
  rw [unenc_res u a t h1]
  show pick (resRM (move 13 16) t (revApp u [])) (frun A t) none = frun A t u
  rw [move_res (revApp u []) t h2, rev_rev]
  rfl

/-! ## The bounded advice-ignoring law -/

def IgnoreLawB (M : OM) (encA : List Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun D : M.Prog => Exists fun b' : PE =>
    (forall n, pe b n <= pe b' n) /\
    forall n a u, u.length <= pe c n -> acc M D (pe b' n) (encA a u) = acc M A (pe b' n) u

theorem ignore_rmf (c : PE) : IgnoreLawB RMF (fun a u => enc u a) c := by
  intro A b
  refine Exists.intro (List.append stripP A) (Exists.intro (.add b (.add (.mul (.c 7) c) (.c 3))) (And.intro ?_ ?_))
  · intro n; exact Nat.le_add_right _ _
  · intro n a u hu
    have h : 7 * u.length + 3 <= pe b n + (7 * pe c n + 3) :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hu) 3) (Nat.le_add_left _ _)
    show Found.Owf3.bitOut (frun (List.append stripP A) (pe b n + (7 * pe c n + 3)) (enc u a)) =
      Found.Owf3.bitOut (frun A (pe b n + (7 * pe c n + 3)) u)
    exact congrArg Found.Owf3.bitOut (strip_run A _ u a h)

end Found.Owf125

#print axioms Found.Owf125.frun_mono
#print axioms Found.Owf125.frun_mono_add
#print axioms Found.Owf125.frun_len'
#print axioms Found.Owf125.frun_len
#print axioms Found.Owf125.frun_seq
#print axioms Found.Owf125.RMF
#print axioms Found.Owf125.res_of_runs
#print axioms Found.Owf125.revApp_rr
#print axioms Found.Owf125.app_nil'
#print axioms Found.Owf125.revApp_len
#print axioms Found.Owf125.rev_rev
#print axioms Found.Owf125.unenc_res
#print axioms Found.Owf125.move_res
#print axioms Found.Owf125.strip_run
#print axioms Found.Owf125.ignore_rmf
