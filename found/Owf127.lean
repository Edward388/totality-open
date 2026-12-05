/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 127. found/Owf127 -- the clocked stage CKP I (T332L, the clock tool, 2).

  CKP I = UNENC 13 C followed at offset 7 by the instrumented copy of I (Owf126), with the
  counter register C = (largest register of I) + 17.  On input enc (1^m) x the prefix moves
  the m ticks into C and leaves x in register 13.  Proved:
    * blk, nth_blk_ins, nth_blk_end, ckAt: the layout satisfies Owf126.CkAt;
    * clk_fwd: if I has ended on x after t steps, CKP I has ended on enc (1^(t + m')) x with
      the same output once 4 (t + m') + 2 + 2 t + 1 <= T;
    * clk_bwd: if CKP I has ended on enc (1^m) x, then I has ended on x after m steps with
      the same output (a run of I past m steps never ends the clocked stage);
    * clk_eq: resRM (CKP I) T (enc (1^m) x) = resRM I m x for 6 m + 3 <= T.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf126

namespace Found.Owf127

open Found.Pnp20 (Ins Cfg upd selR nthI step exec run run_eqv run_add upd_same upd_other revApp)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf126 (onesC selN tg ckI regOk CkAt Agree ble_of_le fwd bwd)

/-! ## Layout -/

def blk (o C L : Nat) : Nat -> List Ins -> List Ins
  | _, [] => [.jmp (o + (L + L) + 2), .jmp (o + (L + L) + 1)]
  | j, i :: p => .pop C (o + (L + L) + 1) (o + (j + j) + 1) (o + (j + j) + 1) :: ckI o L i :: blk o C L (j + 1) p

theorem two_succ (i : Nat) : (i + 1) + (i + 1) = (i + i) + 1 + 1 := by lib_nat

theorem nth_blk_ins (o C L : Nat) : forall (p : List Ins) (j i : Nat) (ins : Ins), nthI p i = some ins ->
    nthI (blk o C L j p) (i + i) = some (.pop C (o + (L + L) + 1) (o + ((j + i) + (j + i)) + 1) (o + ((j + i) + (j + i)) + 1)) /\
    nthI (blk o C L j p) (i + i + 1) = some (ckI o L ins)
  | [], _, _, _, h => by cases h
  | a :: p, j, 0, ins, h => by
    have h' : some a = some ins := h
    cases h'
    exact And.intro rfl rfl
  | a :: p, j, i + 1, ins, h => by
    have ih := nth_blk_ins o C L p (j + 1) i ins h
    have e : j + 1 + i = j + (i + 1) := by lib_nat
    rw [e] at ih
    rw [two_succ i]
    exact ih

theorem nth_blk_end (o C L : Nat) : forall (p : List Ins) (j : Nat),
    nthI (blk o C L j p) (p.length + p.length) = some (.jmp (o + (L + L) + 2)) /\
    nthI (blk o C L j p) (p.length + p.length + 1) = some (.jmp (o + (L + L) + 1)) /\
    nthI (blk o C L j p) (p.length + p.length + 2) = none
  | [], _ => And.intro rfl (And.intro rfl rfl)
  | _ :: p, j => by
    have ih := nth_blk_end o C L p (j + 1)
    show nthI (blk o C L j (_ :: p)) ((p.length + 1) + (p.length + 1)) = _ /\
      nthI (blk o C L j (_ :: p)) ((p.length + 1) + (p.length + 1) + 1) = _ /\
      nthI (blk o C L j (_ :: p)) ((p.length + 1) + (p.length + 1) + 2) = none
    rw [two_succ p.length]
    exact ih

theorem nthI_app : forall (P Q : List Ins) (k : Nat), nthI (P ++ Q) (P.length + k) = nthI Q k
  | [], Q, k => by show nthI Q (0 + k) = nthI Q k; rw [Nat.zero_add]
  | a :: P, Q, k => by
    have e : (a :: P).length + k = (P.length + k) + 1 := Found.Owf124.succ_add' P.length k
    rw [e]
    exact nthI_app P Q k

/-! ## The counter register -/

def regI : Ins -> Nat
  | .push r _ => r
  | .pop r _ _ _ => r
  | .jmp _ => 0

theorem le_of_ble : forall a b : Nat, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble a b h)

def maxR : List Ins -> Nat
  | [] => 0
  | i :: p => selN (Nat.ble (regI i) (maxR p)) (maxR p) (regI i)

theorem le_maxR_head (i : Ins) (p : List Ins) : regI i <= maxR (i :: p) := by
  show regI i <= selN (Nat.ble (regI i) (maxR p)) (maxR p) (regI i)
  cases h : Nat.ble (regI i) (maxR p) with
  | true => exact le_of_ble _ _ h
  | false => exact Nat.le_refl _

theorem le_maxR_tail (i : Ins) (p : List Ins) : maxR p <= maxR (i :: p) := by
  show maxR p <= selN (Nat.ble (regI i) (maxR p)) (maxR p) (regI i)
  cases h : Nat.ble (regI i) (maxR p) with
  | true => exact Nat.le_refl _
  | false =>
    cases Nat.lt_or_ge (maxR p) (regI i) with
    | inl l => exact Nat.le_of_lt l
    | inr g => rw [ble_of_le _ _ g] at h; cases h

theorem le_maxR : forall (p : List Ins) (n : Nat) (ins : Ins), nthI p n = some ins -> regI ins <= maxR p
  | [], _, _, h => by cases h
  | i :: p, 0, ins, h => by
    have h' : some i = some ins := h
    cases h'
    exact le_maxR_head i p
  | i :: p, n + 1, ins, h => Nat.le_trans (le_maxR p n ins h) (le_maxR_tail i p)

def cOf (I : List Ins) : Nat := maxR I + 17

theorem regOk_of (I : List Ins) (n : Nat) (ins : Ins) (h : nthI I n = some ins) : regOk (cOf I) ins := by
  have l : regI ins < cOf I := Nat.lt_of_le_of_lt (le_maxR I n ins h) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 16))
  cases ins with
  | push r b => exact Found.Pnp56.beq_lt r _ l
  | pop r e z w => exact Found.Pnp56.beq_lt r _ l
  | jmp _ => exact True.intro

theorem c13 (I : List Ins) : Nat.beq 13 (cOf I) = false :=
  Found.Pnp56.beq_lt 13 _ (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_left 17 (maxR I)))

theorem c16 (I : List Ins) : Nat.beq 16 (cOf I) = false :=
  Found.Pnp56.beq_lt 16 _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 (maxR I)))

/-! ## The clocked stage -/

def CKP (I : List Ins) : List Ins :=
  Found.Pnp71.unencP 13 (cOf I) ++ blk 7 (cOf I) I.length 0 I

theorem ckAt (I : List Ins) : CkAt (CKP I) 7 (cOf I) I := by
  have pre : forall k, nthI (CKP I) (7 + k) = nthI (blk 7 (cOf I) I.length 0 I) k :=
    fun k => nthI_app (Found.Pnp71.unencP 13 (cOf I)) _ k
  have en := nth_blk_end 7 (cOf I) I.length I 0
  refine CkAt.mk ?_ ?_ ?_ ?_ ?_
  · intro i ins h
    have a := nth_blk_ins 7 (cOf I) I.length I 0 i ins h
    rw [Nat.zero_add] at a
    exact And.intro ((pre (i + i)).trans a.1) ((pre (i + i + 1)).trans a.2)
  · exact (pre _).trans en.1
  · exact (pre _).trans en.2.1
  · exact (pre _).trans en.2.2
  · exact fun i ins h => regOk_of I i ins h

theorem blk_len (o C L : Nat) : forall (p : List Ins) (j : Nat), (blk o C L j p).length = p.length + p.length + 2
  | [], _ => rfl
  | _ :: p, j => by
    show (blk o C L (j + 1) p).length + 1 + 1 = (p.length + 1) + (p.length + 1) + 2
    rw [blk_len o C L p (j + 1), two_succ p.length]

theorem ckp_len (I : List Ins) : (CKP I).length = 7 + (I.length + I.length) + 2 := by
  show (blk 7 (cOf I) I.length 0 I).length + 1 + 1 + 1 + 1 + 1 + 1 + 1 = _
  rw [blk_len 7 (cOf I) I.length I 0]
  generalize I.length = L
  lib_nat

theorem revApp_ones : forall m k, revApp (onesC m) (onesC k) = onesC (k + m)
  | 0, _ => rfl
  | m + 1, k => by
    show revApp (onesC m) (onesC (k + 1)) = onesC (k + (m + 1))
    rw [revApp_ones m (k + 1), Found.Owf124.succ_add']
    rfl

theorem ones_len : forall m, (onesC m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (ones_len m)

/-- The registers after the prefix. -/
def uregs (I : List Ins) (m : Nat) (x : List Bool) : Nat -> List Bool :=
  Found.Pnp71.unOut 13 (cOf I) (inpR (enc (onesC m) x)) (onesC m) x

theorem pre_runs (I : List Ins) (m : Nat) (x : List Bool) :
    Runs (CKP I) (4 * m + 2) 0 (inpR (enc (onesC m) x)) 7 (uregs I m x) := by
  have hu : Found.Pnp71.UnAt (CKP I) 0 13 (cOf I) := Found.Pnp71.UnAt.mk rfl rfl rfl rfl rfl rfl rfl
  have r := Found.Pnp71.unenc_run (CKP I) 0 13 (cOf I) hu (c13 I) x (onesC m) _ (inpR_13 _)
  rw [ones_len m] at r
  exact r

theorem uregs_C (I : List Ins) (m : Nat) (x : List Bool) : uregs I m x (cOf I) = onesC m := by
  show upd _ (cOf I) (revApp (onesC m) (inpR (enc (onesC m) x) (cOf I))) (cOf I) = onesC m
  rw [upd_same]
  have e : inpR (enc (onesC m) x) (cOf I) = onesC 0 := by
    show selR (Nat.beq (cOf I) 13) _ [] = []
    rw [Found.Pnp70.nsym 13 (cOf I) (c13 I)]
    rfl
  rw [e, revApp_ones, Nat.zero_add]

theorem uregs_agree (I : List Ins) (m : Nat) (x : List Bool) : Agree (cOf I) (inpR x) (uregs I m x) := by
  intro i hi
  show upd (upd (inpR (enc (onesC m) x)) 13 x) (cOf I) _ i = inpR x i
  rw [upd_other _ (cOf I) i _ hi]
  show selR (Nat.beq i 13) x (inpR (enc (onesC m) x) i) = selR (Nat.beq i 13) x []
  cases h : Nat.beq i 13 with
  | true => rfl
  | false =>
    show selR (Nat.beq i 13) (enc (onesC m) x) [] = []
    rw [h]
    rfl

theorem clk_fwd (I : List Ins) (t m' : Nat) (x y : List Bool) (T : Nat) (h : resRM I t x = some y)
    (hT : 4 * (t + m') + 2 + (t + t + 1) <= T) :
    resRM (CKP I) T (enc (onesC (t + m')) x) = some y := by
  have hc := Found.Owf124.res_cases I t x y h
  cases fwd (CKP I) 7 (cOf I) I (ckAt I) t 0 (inpR x) (uregs I (t + m') x) m' (Nat.zero_le _)
      (uregs_agree I (t + m') x) (uregs_C I (t + m') x) hc.1 with
  | intro N hN =>
    cases hN with
    | intro y' hy' =>
      have r := runs_seq (CKP I) _ _ 0 7 _ _ _ _ (pre_runs I (t + m') x) hy'.2.1
      rw [(ckp_len I).symm] at r
      rw [Found.Owf125.res_of_runs (CKP I) _ T _ y' r
        (Nat.le_trans (Nat.add_le_add_left hy'.1 _) hT)]
      rw [hy'.2.2 16 (c16 I), hc.2]

theorem clk_bwd (I : List Ins) (m : Nat) (x y : List Bool) (T : Nat)
    (h : resRM (CKP I) T (enc (onesC m) x) = some y) : resRM I m x = some y := by
  have hc := Found.Owf124.res_cases (CKP I) T _ y h
  rw [ckp_len I] at hc
  have pr := pre_runs I m x
  cases Nat.lt_or_ge T (4 * m + 2) with
  | inl hlt =>
    exfalso
    cases Found.Pnp85.le_dest (Nat.le_of_lt hlt) with
    | intro d hd =>
      have st := Found.Pnp72.run_halt (CKP I) (run (CKP I) T (Cfg.mk 0 (inpR (enc (onesC m) x))))
        (by rw [hc.1, (ckp_len I).symm]; exact Found.Pnp85.nthI_len _) d
      have e : (run (CKP I) (4 * m + 2) (Cfg.mk 0 (inpR (enc (onesC m) x)))).pc = 7 + (I.length + I.length) + 2 := by
        rw [hd.symm, run_add, st]
        exact hc.1
      rw [pr.1] at e
      have l : 7 < 7 + (I.length + I.length) + 2 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right 7 _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      rw [e.symm] at l
      exact Nat.lt_irrefl _ l
  | inr hge =>
    cases Found.Pnp85.le_dest hge with
    | intro N hN =>
      have ev : Found.Pnp20.Eqv (run (CKP I) (4 * m + 2) (Cfg.mk 0 (inpR (enc (onesC m) x))))
          (Cfg.mk 7 (uregs I m x)) := And.intro pr.1 pr.2
      have ev2 := run_eqv (CKP I) N _ _ ev
      have eR : run (CKP I) T (Cfg.mk 0 (inpR (enc (onesC m) x))) =
          run (CKP I) N (run (CKP I) (4 * m + 2) (Cfg.mk 0 (inpR (enc (onesC m) x)))) := by
        rw [hN.symm, run_add]
      rw [eR] at hc
      rw [ev2.1] at hc
      cases bwd (CKP I) 7 (cOf I) I (ckAt I) m N 0 (inpR x) (uregs I m x) (Nat.zero_le _)
          (uregs_agree I m x) (uregs_C I m x) hc.1 with
      | intro n hn =>
        have r0 : resRM I n x = some ((run I n (Cfg.mk 0 (inpR x))).regs 16) := by
          show Found.Owf4.selOL (Nat.beq (run I n (Cfg.mk 0 (inpR x))).pc I.length) _ none = _
          rw [hn.2.1, Found.Pnp20.beq_refl']
          rfl
        cases Found.Pnp85.le_dest hn.1 with
        | intro d hd =>
          have r1 := Found.Owf124.res_mono I n x _ r0 d
          rw [hd] at r1
          rw [r1]
          have a : (run (CKP I) N (Cfg.mk 7 (uregs I m x))).regs 16 = (run I n (Cfg.mk 0 (inpR x))).regs 16 :=
            hn.2.2 16 (c16 I)
          rw [(ev2.2 16).symm, hc.2] at a
          rw [a]

theorem clk_eq (I : List Ins) (m : Nat) (x : List Bool) (T : Nat) (hT : 6 * m + 3 <= T) :
    resRM (CKP I) T (enc (onesC m) x) = resRM I m x := by
  cases h : resRM I m x with
  | some y =>
    have e : 4 * (m + 0) + 2 + (m + m + 1) = 6 * m + 3 := by lib_nat
    exact clk_fwd I m 0 x y T h (by rw [e]; exact hT)
  | none =>
    cases h2 : resRM (CKP I) T (enc (onesC m) x) with
    | none => rfl
    | some y =>
      have a := clk_bwd I m x y T h2
      rw [h] at a
      cases a

end Found.Owf127

#print axioms Found.Owf127.two_succ
#print axioms Found.Owf127.nth_blk_ins
#print axioms Found.Owf127.nth_blk_end
#print axioms Found.Owf127.nthI_app
#print axioms Found.Owf127.le_of_ble
#print axioms Found.Owf127.blk_len
#print axioms Found.Owf127.le_maxR_head
#print axioms Found.Owf127.le_maxR_tail
#print axioms Found.Owf127.le_maxR
#print axioms Found.Owf127.regOk_of
#print axioms Found.Owf127.c13
#print axioms Found.Owf127.c16
#print axioms Found.Owf127.ckAt
#print axioms Found.Owf127.ckp_len
#print axioms Found.Owf127.revApp_ones
#print axioms Found.Owf127.ones_len
#print axioms Found.Owf127.pre_runs
#print axioms Found.Owf127.uregs_C
#print axioms Found.Owf127.uregs_agree
#print axioms Found.Owf127.clk_fwd
#print axioms Found.Owf127.clk_bwd
#print axioms Found.Owf127.clk_eq
