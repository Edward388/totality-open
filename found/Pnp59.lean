/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 59. found/Pnp59 -- the Cook-Levin reduction computed by a concrete track
  machine in polynomially many steps (CL3c, 17).

  Pnp42.cl3b runs the register program RED = redP ... on input l (register 13) and leaves
  enc (red ...) in register 16 within pe redPE |l| steps. With Pnp58 the program runs on its
  own track machine mach RED R W, W = length RED, R = 14 + (sumR RED + 3) (sumR bounds every
  register the program names). Proved:
    * sumR, insReg_lt, progOK_sum: every program's registers lie below sumR p, so
      ProgOK p (14 + (sumR p + 3)) holds for every program p;
    * frag_self: a program is a fragment of itself at offset 0;
    * inpR, regSz_low, regSz_inp: the input configuration (l in register 13, all else
      empty) has size exactly |l| below any R = 14 + d;
    * red_tm: for every Turing machine M and its parameters, the track machine of RED,
      started on the start tape of l, reaches within pe tmE |l| steps -- one polynomial
      expression tmE, independent of l -- a configuration with head 0, the halting state
      code W |RED|, and enc (red ...) laid (reversed) from cell 1 on the tracks of register 16.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp58
import found.Pnp42

namespace Found.Pnp59

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp12 (TM rule)
open Found.Pnp19 (encCNF)
open Found.Pnp20 (Ins Cfg nthI selR beq_refl')
open Found.Pnp21 (Frag Runs shift)
open Found.Pnp32 (inpOf)
open Found.Pnp37 (redP)
open Found.Pnp42 (redPE cl3b)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp47 (Lay)
open Found.Pnp52 (rv)
open Found.Pnp54 (regSz stepE)
open Found.Pnp56
open Found.Pnp57
open Found.Pnp58

/-! ## A register bound for every program -/

def insReg : Ins -> Nat
  | .push r _ => r
  | .pop r _ _ _ => r
  | .jmp _ => 0

def sumR : List Ins -> Nat
  | [] => 0
  | i :: p => insReg i + 1 + sumR p

theorem insReg_lt : forall (p : List Ins) (n : Nat) (i : Ins), nthI p n = some i -> insReg i < sumR p := by
  intro p
  induction p with
  | nil =>
    intro n i h
    have h' : (none : Option Ins) = some i := h
    cases h'
  | cons a p ih =>
    intro n i h
    cases n with
    | zero =>
      have e : some a = some i := h
      cases e
      exact Nat.le_add_right (insReg a + 1) (sumR p)
    | succ n =>
      exact Nat.lt_of_lt_of_le (ih n i h) (Nat.le_add_left _ _)

theorem lt_big (a s : Nat) (h : a < s) : a < 14 + (s + 3) :=
  Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right s 3) (Nat.le_add_left _ 14))

theorem progOK_sum (p : List Ins) : ProgOK p (14 + (sumR p + 3)) :=
  And.intro
    (fun pc _ _ h => lt_big _ _ (insReg_lt p pc _ h))
    (fun pc _ _ _ _ h => lt_big _ _ (insReg_lt p pc _ h))

theorem shift_zero (ins : Ins) : shift 0 ins = ins := by
  cases ins with
  | push r b => rfl
  | pop r e z w =>
    show Ins.pop r (0 + e) (0 + z) (0 + w) = Ins.pop r e z w
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  | jmp l =>
    show Ins.jmp (0 + l) = Ins.jmp l
    rw [Nat.zero_add]

theorem frag_self (p : List Ins) : Frag p 0 p := by
  intro i ins h
  rw [Nat.zero_add, shift_zero]
  exact h

/-! ## The input configuration -/

def inpR (l : List Bool) : Nat -> List Bool := fun i => selR (Nat.beq i 13) l []

theorem inpR_13 (l : List Bool) : inpR l 13 = l := by
  show selR (Nat.beq 13 13) l [] = l
  rw [beq_refl']
  rfl

theorem inpR_other (l : List Bool) (i : Nat) (h : Nat.beq i 13 = false) : inpR l i = [] := by
  show selR (Nat.beq i 13) l [] = []
  rw [h]
  rfl

theorem regSz_low (l : List Bool) : forall R, R <= 13 -> regSz (inpR l) R = 0 := by
  intro R
  induction R with
  | zero => intro _; rfl
  | succ R ih =>
    intro h
    show regSz (inpR l) R + (inpR l R).length = 0
    rw [ih (Nat.le_of_succ_le h), inpR_other l R (beq_lt R 13 h)]
    rfl

theorem regSz_inp (l : List Bool) : forall d, regSz (inpR l) (14 + d) = l.length := by
  intro d
  induction d with
  | zero =>
    show regSz (inpR l) 13 + (inpR l 13).length = l.length
    rw [regSz_low l 13 (Nat.le_refl _), inpR_13, Nat.zero_add]
  | succ d ih =>
    show regSz (inpR l) (14 + d) + (inpR l (14 + d)).length = l.length
    rw [ih, inpR_other l (14 + d) (beq_gt (14 + d) 13 (Nat.le_add_right 14 d))]
    rfl

/-! ## RED on its track machine -/

/-- The step bound: N * stepE (|l| + N) with N = redPE. -/
def tmE (e : PE) : PE := .mul e (Found.Pnp3.comp stepE (.add .x e))

theorem red_tm (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) (l : List Bool) :
    Exists (fun K =>
      K <= pe (tmE (redPE (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)) l.length /\
      (tmRun (mach (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)
          (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3))
          (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length) K
        (TCk.mk (startT (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3)) (inpR l)) 0
          (code (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length 0))).pos = 0 /\
      (tmRun (mach (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)
          (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3))
          (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length) K
        (TCk.mk (startT (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3)) (inpR l)) 0
          (code (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length 0))).q =
        code (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length
          (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length /\
      Lay (tmRun (mach (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)
          (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3))
          (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length) K
        (TCk.mk (startT (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3)) (inpR l)) 0
          (code (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length 0))).tape
        (trA 16) (trV (14 + (sumR (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) + 3)) 16) (0 + 1)
        (rv (encCNF (Found.Pnp18.red M (p0 + 1 + pe eR l.length + 1) (pe eT l.length) p0 q0 (inpOf s l))))) := by
  cases cl3b (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) 0 M p0 q0 s eR eT (frag_self _) l (inpR l)
      (inpR_13 l) (inpR_other l) with
  | intro N hN =>
    cases hN with
    | intro y hy =>
      have hr : Runs (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) N 0 (inpR l)
          (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length y := by
        have r := hy.1
        rw [Nat.zero_add] at r
        exact r
      cases tm_runs _ _ _ (Nat.le_refl _) (progOK_sum _) N 0 _ (inpR l) y hr with
      | intro K hK =>
        refine Exists.intro K (And.intro ?_ (And.intro hK.2.1 (And.intro hK.2.2.1 ?_)))
        · refine Nat.le_trans hK.1 ?_
          rw [regSz_inp l]
          show N * pe stepE (l.length + N) <=
            pe (redPE (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) l.length *
              pe (Found.Pnp3.comp stepE (.add .x (redPE (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT))) l.length
          rw [pe_comp]
          exact Nat.mul_le_mul hy.2.2 (pe_mono _ _ (Nat.add_le_add_left hy.2.2 _) stepE)
        · have h16 := hK.2.2.2 16 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16)
            (Nat.add_le_add_left (Nat.le_add_left 3 _) 14))
          rw [hy.2.1] at h16
          exact h16

end Found.Pnp59

#print axioms Found.Pnp59.insReg_lt
#print axioms Found.Pnp59.lt_big
#print axioms Found.Pnp59.progOK_sum
#print axioms Found.Pnp59.shift_zero
#print axioms Found.Pnp59.frag_self
#print axioms Found.Pnp59.inpR_13
#print axioms Found.Pnp59.inpR_other
#print axioms Found.Pnp59.regSz_low
#print axioms Found.Pnp59.regSz_inp
#print axioms Found.Pnp59.red_tm
