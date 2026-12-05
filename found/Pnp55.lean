/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 55. found/Pnp55 -- tools for building the track machine of a register program
  (CL3c, 13).

  The track machine that runs a register program (Pnp56) writes single bits of a cell and
  tests whether any register track is set. It also needs two facts about whole runs: marker
  tracks that no write touches stay as they are, and a cell carrying a marker bit on which
  every write is the identity keeps all its bits. Proved, for any machine M:
    * setd, nthd_setd_same, nthd_setd_other: setting bit i of a symbol changes bit i only;
    * anyT, anyT_true, anyT_false: the test "some track A i, i < R, is set";
    * run_bit: if no write changes bit a, bit a of every cell is constant along a run;
    * run_marked: if no write changes bit mk, and every write on a symbol with bit mk set
      leaves bit a, then bit a of every cell marked mk is constant along a run.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp53

namespace Found.Pnp55

open Found.Pnp7 (nthd)
open Found.Pnp43
open Found.Pnp44

/-! ## Setting one bit of a symbol -/

def setd : List Bool -> Nat -> Bool -> List Bool
  | [], 0, b => [b]
  | [], i + 1, b => false :: setd [] i b
  | _ :: L, 0, b => b :: L
  | x :: L, i + 1, b => x :: setd L i b

theorem nthd_setd_same : forall (L : List Bool) (i : Nat) (b : Bool), nthd (setd L i b) i = b := by
  intro L
  induction L with
  | nil =>
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih => intro b; exact ih b
  | cons x L ih =>
    intro i b
    cases i with
    | zero => rfl
    | succ i => exact ih i b

theorem nthd_nil_setd : forall (i j : Nat) (b : Bool), Nat.beq j i = false -> nthd (setd [] i b) j = false := by
  intro i
  induction i with
  | zero =>
    intro j b h
    cases j with
    | zero => exact Bool.noConfusion h
    | succ j => rfl
  | succ i ih =>
    intro j b h
    cases j with
    | zero => rfl
    | succ j => exact ih j b h

theorem nthd_setd_other : forall (L : List Bool) (i j : Nat) (b : Bool), Nat.beq j i = false ->
    nthd (setd L i b) j = nthd L j := by
  intro L
  induction L with
  | nil => intro i j b h; exact nthd_nil_setd i j b h
  | cons x L ih =>
    intro i j b h
    cases i with
    | zero =>
      cases j with
      | zero => exact Bool.noConfusion h
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih i j b h

/-! ## Some register track set -/

def anyT (s : List Bool) (A : Nat -> Nat) : Nat -> Bool
  | 0 => false
  | R + 1 => anyT s A R || nthd s (A R)

theorem or_true_r (a : Bool) : (a || true) = true := by
  cases a with
  | false => rfl
  | true => rfl

theorem anyT_true (s : List Bool) (A : Nat -> Nat) (rr : Nat) (hs : nthd s (A rr) = true) :
    forall R, rr < R -> anyT s A R = true := by
  intro R
  induction R with
  | zero => intro h; exact absurd h (Nat.not_succ_le_zero rr)
  | succ R ih =>
    intro h
    show (anyT s A R || nthd s (A R)) = true
    have hle : rr <= R := Nat.le_of_lt_succ h
    cases hle with
    | refl => rw [hs]; exact or_true_r _
    | step hm => rw [ih (Nat.succ_le_succ hm)]; rfl

theorem anyT_false (s : List Bool) (A : Nat -> Nat) :
    forall R, (forall i, i < R -> nthd s (A i) = false) -> anyT s A R = false := by
  intro R
  induction R with
  | zero => intro _; rfl
  | succ R ih =>
    intro h
    show (anyT s A R || nthd s (A R)) = false
    rw [ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ R))), h R (Nat.le_refl _)]
    rfl

/-! ## Bits kept along runs -/

theorem step_bit (M : TMk) (a : Nat) (ha : a < M.k + 1)
    (hw : forall q s, nthd (M.write q s) a = nthd s a) (c : TCk) (j : Nat) :
    (tmStep M c).tape j a = c.tape j a := by
  show Found.Pnp12.sel (Nat.beq j c.pos) (nthd (M.write c.q (symAt M c.tape c.pos)) a) (c.tape j a) = c.tape j a
  cases e : Nat.beq j c.pos with
  | true =>
    have ej : j = c.pos := Found.Pnp2.beq_eq j c.pos e
    rw [ej, hw, Found.Pnp47.nthd_sym M c.tape c.pos a ha]
    rfl
  | false => rfl

theorem run_bit (M : TMk) (a : Nat) (ha : a < M.k + 1)
    (hw : forall q s, nthd (M.write q s) a = nthd s a) :
    forall n c j, (tmRun M n c).tape j a = c.tape j a := by
  intro n
  induction n with
  | zero => intro c j; rfl
  | succ n ih =>
    intro c j
    show (tmStep M (tmRun M n c)).tape j a = c.tape j a
    rw [step_bit M a ha hw]
    exact ih c j

theorem run_marked (M : TMk) (mk a : Nat) (hmk : mk < M.k + 1) (ha : a < M.k + 1)
    (hwm : forall q s, nthd (M.write q s) mk = nthd s mk)
    (hw : forall q s, nthd s mk = true -> nthd (M.write q s) a = nthd s a) :
    forall n c j, c.tape j mk = true -> (tmRun M n c).tape j a = c.tape j a := by
  intro n
  induction n with
  | zero => intro c j _; rfl
  | succ n ih =>
    intro c j hj
    show Found.Pnp12.sel (Nat.beq j (tmRun M n c).pos)
      (nthd (M.write (tmRun M n c).q (symAt M (tmRun M n c).tape (tmRun M n c).pos)) a)
      ((tmRun M n c).tape j a) = c.tape j a
    cases e : Nat.beq j (tmRun M n c).pos with
    | true =>
      have ej : j = (tmRun M n c).pos := Found.Pnp2.beq_eq j _ e
      have hm : nthd (symAt M (tmRun M n c).tape (tmRun M n c).pos) mk = true := by
        rw [Found.Pnp47.nthd_sym M _ _ mk hmk, ej.symm, run_bit M mk hmk hwm n c j]
        exact hj
      rw [hw _ _ hm, Found.Pnp47.nthd_sym M _ _ a ha, ej.symm]
      exact ih c j hj
    | false => exact ih c j hj

end Found.Pnp55

#print axioms Found.Pnp55.nthd_setd_same
#print axioms Found.Pnp55.nthd_nil_setd
#print axioms Found.Pnp55.nthd_setd_other
#print axioms Found.Pnp55.or_true_r
#print axioms Found.Pnp55.anyT_true
#print axioms Found.Pnp55.anyT_false
#print axioms Found.Pnp55.step_bit
#print axioms Found.Pnp55.run_bit
#print axioms Found.Pnp55.run_marked
