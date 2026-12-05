/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 445. found/Owf445 -- a prefix that clocks the input by its own length (toward the
  bridge from the RMN chain to P differs from NP on the register machine).

  ELEN (21 instructions, at offset o) turns the start registers inpR x into inpR (enc x 1^|x|):
  a loop pops x from register 13, pushing (0, b) reversed on 14 and a 1 on 15 per bit; then
  MOVE 15 -> 13, two pushes of 1 on 13, and MOVE 14 -> 13.
    * elP, elF, el_iter, el_steps: the program, the loop body and its effect and cost;
    * fr_mv1, fr_mv2: the two MOVE fragments;
    * el_run: Runs prog (14 |x| + 5) o (inpR x) (o + 21) R with R pointwise inpR (enc x (tr |x|)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf444
import found.Pnp37
import found.Owf140

namespace Found.Owf445

open Found.Pnp20 (Ins Cfg nthI run upd upd_same upd_other selR revApp move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr tr_len tr_cons app_nil'' revApp_tr)
open Found.Pnp32 (steps2 iter2 loop2_inv)
open Found.Pnp36 (runs_cnt)
open Found.Pnp37 (move_runs revApp_len)
open Found.Pnp59 (inpR)
open Found.Pnp70 (run1_push)
open Found.Pnp4 (dbl enc)

def elP : List Ins :=
  [.pop 13 9 1 5, .push 14 false, .push 14 false, .push 15 true, .jmp 0,
   .push 14 false, .push 14 true, .push 15 true, .jmp 0,
   .pop 15 14 10 12, .push 13 false, .jmp 9, .push 13 true, .jmp 9,
   .push 13 true, .push 13 true,
   .pop 14 21 17 19, .push 13 false, .jmp 16, .push 13 true, .jmp 16]

def elF (v : Bool) (z : Nat -> List Bool) : Nat -> List Bool :=
  upd (upd (upd z 14 (false :: z 14)) 14 (v :: upd z 14 (false :: z 14) 14)) 15
    (true :: upd (upd z 14 (false :: z 14)) 14 (v :: upd z 14 (false :: z 14) 14) 15)

theorem el_iter : forall (l : List Bool) (z : Nat -> List Bool), z 13 = l ->
    iter2 13 elF l z 14 = revApp (dbl l) (z 14) /\ iter2 13 elF l z 15 = tr l.length ++ z 15 /\
    iter2 13 elF l z 13 = [] /\
    (forall i, Nat.beq i 13 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> iter2 13 elF l z i = z i) := by
  intro l
  induction l with
  | nil => intro z hz; exact And.intro rfl (And.intro rfl (And.intro hz (fun _ _ _ _ => rfl)))
  | cons b l ih =>
    intro z _
    have r := ih (elF b (upd z 13 l)) rfl
    refine And.intro r.1 (And.intro ?_ (And.intro r.2.2.1 (fun i a c d => ?_)))
    · show iter2 13 elF l (elF b (upd z 13 l)) 15 = _
      rw [r.2.1]
      exact tr_cons l.length (z 15)
    · show iter2 13 elF l (elF b (upd z 13 l)) i = _
      rw [r.2.2.2 i a c d]
      exact (upd_other _ 15 i _ d).trans ((upd_other _ 14 i _ c).trans ((upd_other _ 14 i _ c).trans (upd_other z 13 i _ a)))

theorem el_steps : forall (l : List Bool) (z : Nat -> List Bool), steps2 13 (fun _ _ => 3) elF l z = 5 * l.length + 1 := by
  intro l
  induction l with
  | nil => intro z; rfl
  | cons b l ih =>
    intro z
    show 5 + steps2 13 (fun _ _ => 3) elF l (elF b (upd z 13 l)) = 5 * l.length + 5 + 1
    rw [ih, Nat.add_comm 5 (5 * l.length + 1), Nat.add_right_comm]

section
variable (prog : List Ins) (o : Nat) (hf : Frag prog o elP)
include hf

theorem fr_mv1 : Frag prog (o + 9) (move 15 13) := by
  intro i ins hi
  cases i with
  | zero => cases hi; exact (hf 9 _ rfl : nthI prog (o + 9) = some (shift o (.pop 15 14 10 12)))
  | succ i => cases i with
    | zero => cases hi; exact (hf 10 _ rfl : nthI prog (o + 10) = some (shift o (.push 13 false)))
    | succ i => cases i with
      | zero => cases hi; exact (hf 11 _ rfl : nthI prog (o + 11) = some (shift o (.jmp 9)))
      | succ i => cases i with
        | zero => cases hi; exact (hf 12 _ rfl : nthI prog (o + 12) = some (shift o (.push 13 true)))
        | succ i => cases i with
          | zero => cases hi; exact (hf 13 _ rfl : nthI prog (o + 13) = some (shift o (.jmp 9)))
          | succ i => cases hi

theorem fr_mv2 : Frag prog (o + 16) (move 14 13) := by
  intro i ins hi
  cases i with
  | zero => cases hi; exact (hf 16 _ rfl : nthI prog (o + 16) = some (shift o (.pop 14 21 17 19)))
  | succ i => cases i with
    | zero => cases hi; exact (hf 17 _ rfl : nthI prog (o + 17) = some (shift o (.push 13 false)))
    | succ i => cases i with
      | zero => cases hi; exact (hf 18 _ rfl : nthI prog (o + 18) = some (shift o (.jmp 16)))
      | succ i => cases i with
        | zero => cases hi; exact (hf 19 _ rfl : nthI prog (o + 19) = some (shift o (.push 13 true)))
        | succ i => cases i with
          | zero => cases hi; exact (hf 20 _ rfl : nthI prog (o + 20) = some (shift o (.jmp 16)))
          | succ i => cases hi

theorem el_loop (x : Nat -> List Bool) (l : List Bool) (h13 : x 13 = l) :
    Runs prog (5 * l.length + 1) o x (o + 9) (iter2 13 elF l x) := by
  have i0 : nthI prog o = some (.pop 13 (o + 9) (o + 1) (o + 5)) := hf 0 _ rfl
  have i1 : nthI prog (o + 1) = some (.push 14 false) := hf 1 _ rfl
  have i2 : nthI prog (o + 1 + 1) = some (.push 14 false) := hf 2 _ rfl
  have i3 : nthI prog (o + 1 + 1 + 1) = some (.push 15 true) := hf 3 _ rfl
  have i4 : nthI prog (o + 4) = some (.jmp o) := hf 4 _ rfl
  have i5 : nthI prog (o + 5) = some (.push 14 false) := hf 5 _ rfl
  have i6 : nthI prog (o + 5 + 1) = some (.push 14 true) := hf 6 _ rfl
  have i7 : nthI prog (o + 5 + 1 + 1) = some (.push 15 true) := hf 7 _ rfl
  have i8 : nthI prog (o + 8) = some (.jmp o) := hf 8 _ rfl
  have hb0 : forall z, True -> Runs prog 3 (o + 1) z (o + 4) (elF false z) := by
    intro z _
    exact runs_seq prog 2 1 _ _ _ _ _ _ (runs_seq prog 1 1 _ _ _ _ _ _ (run1_push prog (o + 1) 14 false i1 z)
      (run1_push prog (o + 1 + 1) 14 false i2 _)) (run1_push prog (o + 1 + 1 + 1) 15 true i3 _)
  have hb1 : forall z, True -> Runs prog 3 (o + 5) z (o + 8) (elF true z) := by
    intro z _
    exact runs_seq prog 2 1 _ _ _ _ _ _ (runs_seq prog 1 1 _ _ _ _ _ _ (run1_push prog (o + 5) 14 false i5 z)
      (run1_push prog (o + 5 + 1) 14 true i6 _)) (run1_push prog (o + 5 + 1 + 1) 15 true i7 _)
  have L := loop2_inv 13 (fun _ _ => 3) elF (fun _ => True) prog o (o + 5) (o + 4) (o + 8) (o + 9)
    i0 i4 i8 hb0 hb1 (fun _ _ => rfl) (fun _ _ _ _ _ => True.intro) (fun _ _ _ => True.intro) l x h13 True.intro
  exact runs_cnt prog _ _ _ _ _ _ (el_steps l x) L

theorem el_run (x : List Bool) :
    Exists fun R : Nat -> List Bool => Runs prog (14 * x.length + 5) o (inpR x) (o + 21) R /\
      forall i, R i = inpR (enc x (tr x.length)) i := by
  have it := el_iter x (inpR x) rfl
  have L := el_loop prog o hf (inpR x) x rfl
  have h15 : iter2 13 elF x (inpR x) 15 = tr x.length ++ [] := it.2.1
  have M1 := move_runs prog (o + 9) 15 13 (fr_mv1 prog o hf) rfl _ [] _ h15 it.2.2.1
  have i14 : nthI prog (o + 9 + 5) = some (.push 13 true) := hf 14 _ rfl
  have i15 : nthI prog (o + 9 + 5 + 1) = some (.push 13 true) := hf 15 _ rfl
  have s3 := runs_seq prog _ _ _ _ _ _ _ _ (runs_seq prog _ _ _ _ _ _ _ _ (runs_seq prog _ _ _ _ _ _ _ _ L M1)
    (run1_push prog (o + 9 + 5) 13 true i14 _)) (run1_push prog (o + 9 + 5 + 1) 13 true i15 _)
  have s4 := runs_seq prog _ _ _ _ _ _ _ _ s3 (move_runs prog (o + 16) 14 13 (fr_mv2 prog o hf) rfl (revApp (dbl x) [])
    (true :: true :: revApp (tr x.length ++ []) []) _ it.1 rfl)
  have e1 : (tr x.length ++ []).length = x.length := by rw [app_nil'', tr_len]
  have e2 : (revApp (dbl x) []).length = x.length + x.length := by
    rw [revApp_len, Found.Owf140.dbl_len]; rfl
  have ec : 5 * x.length + 1 + (3 * (tr x.length ++ []).length + 1) + 1 + 1 +
      (3 * (revApp (dbl x) []).length + 1) = 14 * x.length + 5 := by
    rw [e1, e2]
    generalize x.length = n
    lib_nat
  refine Exists.intro _ (And.intro (runs_cnt prog _ _ _ _ _ _ ec s4) ?_)
  intro i
  cases h13 : Nat.beq i 13 with
  | true =>
    rw [Found.Pnp2.beq_eq i 13 h13]
    show revApp (revApp (dbl x) []) (true :: true :: revApp (tr x.length ++ []) []) = dbl x ++ (true :: true :: tr x.length)
    rw [Found.Owf125.revApp_rr, app_nil'', revApp_tr, app_nil'']
    rfl
  | false =>
    cases h14 : Nat.beq i 14 with
    | true => rw [Found.Pnp2.beq_eq i 14 h14]; rfl
    | false =>
      cases h15' : Nat.beq i 15 with
      | true => rw [Found.Pnp2.beq_eq i 15 h15']; rfl
      | false =>
        show selR (Nat.beq i 13) _ (selR (Nat.beq i 14) _ (selR (Nat.beq i 13) _ (selR (Nat.beq i 13) _
          (selR (Nat.beq i 13) _ (selR (Nat.beq i 15) _ (iter2 13 elF x (inpR x) i)))))) =
          selR (Nat.beq i 13) _ []
        rw [h13, h14, h15', it.2.2.2 i h13 h14 h15']
        show selR (Nat.beq i 13) x [] = []
        rw [h13]; rfl

end

end Found.Owf445

#print axioms Found.Owf445.el_iter
#print axioms Found.Owf445.el_steps
#print axioms Found.Owf445.fr_mv1
#print axioms Found.Owf445.fr_mv2
#print axioms Found.Owf445.el_loop
#print axioms Found.Owf445.el_run
