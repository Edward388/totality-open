/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 37. found/Pnp37 -- the reduction map as one register program (CL3b, 18).

  RED = LEN (count the input bits of register 13 into register 17, keeping a reversed copy
  in 2); MOVE 2 -> 13 (the input back in order); EVAL W into 9 (W = pos0 + R(n) + 1 for a
  polynomial R); COPY 9 -> 10; DROP 10 1 (W - 1); EVAL T into 11; push 1 on 4; WRITER
  (Pnp35); MOVE 0 -> 16. Proved: started with the input l in register 13 and every other
  register empty, RED runs as one program fragment and leaves in register 16 exactly the CNF
  encoding (Pnp19) of the Cook-Levin tableau CNF of l (Pnp11.full with the layout pins and
  the input pins at cells s, s + 1, ...), with T = pe eT |l| and W = pos0 + pe eR |l| + 1;
  for a Turing machine verifier this is enc (Pnp18.red M W T p0 q0 (inpOf s l)).
  The step count is still an existential here (the polynomial bound is the next piece).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp36
import found.Pnp18
import found.Pnp41

namespace Found.Pnp37

open Found.Pnp3 (PE pe)
open Found.Pnp11 (full)
open Found.Pnp12 (TM rule)
open Found.Pnp14 (allPins inPins pinsTM)
open Found.Pnp19 (encCNF)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp23 (tr tr_len tr_cons app_nil'' ne_symm')
open Found.Pnp27 (copyF copy_run)
open Found.Pnp28 (seqI frag_seq)
open Found.Pnp32 (steps2 iter2 loop2_inv inpOf)
open Found.Pnp34 (dropI drop_run revApp_twice)
open Found.Pnp35 (seq_runs runs_len push_run writer writer_run len_drop)
open Found.Pnp36 (comp ecost Pre comp_run runs_post runs_cnt upd_self)

/-! ## MOVE as a run -/

theorem move_runs (prog : List Ins) (o r s : Nat) (hf : Frag prog o (move r s)) (hrs : Nat.beq r s = false)
    (l m : List Bool) (x : Nat -> List Bool) (hr : x r = l) (hs : x s = m) :
    Runs prog (3 * l.length + 1) o x (o + 5) (upd (upd x r []) s (revApp l m)) := by
  have h := frag_move_run prog o r s hf hrs l m x hr hs
  refine And.intro h.1 (fun i => ?_)
  show _ = selR (Nat.beq i s) (revApp l m) (selR (Nat.beq i r) [] (x i))
  cases e1 : Nat.beq i s with
  | true => rw [Found.Pnp2.beq_eq i s e1]; exact h.2.2.1
  | false =>
    cases e2 : Nat.beq i r with
    | true => rw [Found.Pnp2.beq_eq i r e2]; exact h.2.1
    | false => exact h.2.2.2 i e2 e1

/-! ## LEN: count the input, keep it -/

def lenL : List Ins := [.pop 13 7 1 4, .push 2 false, .push 17 true, .jmp 0, .push 2 true, .push 17 true, .jmp 0]

def lenF (v : Bool) (z : Nat -> List Bool) : Nat -> List Bool :=
  upd (upd z 2 (v :: z 2)) 17 (true :: upd z 2 (v :: z 2) 17)

theorem len_iter : forall (l : List Bool) (z : Nat -> List Bool), z 13 = l ->
    iter2 13 lenF l z 2 = revApp l (z 2) /\ iter2 13 lenF l z 17 = tr l.length ++ z 17 /\
    iter2 13 lenF l z 13 = [] /\
    (forall i, Nat.beq i 2 = false -> Nat.beq i 13 = false -> Nat.beq i 17 = false -> iter2 13 lenF l z i = z i) := by
  intro l
  induction l with
  | nil => intro z hz; exact And.intro rfl (And.intro rfl (And.intro hz (fun _ _ _ _ => rfl)))
  | cons b l ih =>
    intro z _
    have r := ih (lenF b (upd z 13 l)) rfl
    refine And.intro r.1 (And.intro ?_ (And.intro r.2.2.1 (fun i a c d => ?_)))
    · show iter2 13 lenF l (lenF b (upd z 13 l)) 17 = _
      rw [r.2.1]
      exact tr_cons l.length (z 17)
    · show iter2 13 lenF l (lenF b (upd z 13 l)) i = _
      rw [r.2.2.2 i a c d]
      exact (upd_other _ 17 i _ d).trans ((upd_other _ 2 i _ a).trans (upd_other z 13 i _ c))

theorem len_steps : forall (l : List Bool) (z : Nat -> List Bool), steps2 13 (fun _ _ => 2) lenF l z = 4 * l.length + 1 := by
  intro l
  induction l with
  | nil => intro z; rfl
  | cons b l ih =>
    intro z
    show 4 + steps2 13 (fun _ _ => 2) lenF l (lenF b (upd z 13 l)) = 4 * l.length + 4 + 1
    rw [ih, Nat.add_comm 4 (4 * l.length + 1), Nat.add_right_comm]

theorem lenL_run (prog : List Ins) (o : Nat) (hf : Frag prog o lenL) (l : List Bool) (x : Nat -> List Bool)
    (h13 : x 13 = l) :
    Runs prog (4 * l.length + 1) o x (o + 7) (iter2 13 lenF l x) := by
  have i0 : nthI prog o = some (.pop 13 (o + 7) (o + 1) (o + 4)) := hf 0 _ rfl
  have i3 : nthI prog (o + 1 + 2) = some (.jmp o) := hf 3 _ rfl
  have i6 : nthI prog (o + 4 + 2) = some (.jmp o) := hf 6 _ rfl
  have i1 : nthI prog (o + 1) = some (.push 2 false) := hf 1 _ rfl
  have i2 : nthI prog (o + 2) = some (.push 17 true) := hf 2 _ rfl
  have i4 : nthI prog (o + 4) = some (.push 2 true) := hf 4 _ rfl
  have i5 : nthI prog (o + 5) = some (.push 17 true) := hf 5 _ rfl
  have hb0 : forall z, True -> Runs prog 2 (o + 1) z (o + 1 + 2) (lenF false z) := by
    intro z _
    show (run prog 1 (exec (Cfg.mk (o + 1) z) (nthI prog (o + 1)))).pc = _ /\
      forall i, (run prog 1 (exec (Cfg.mk (o + 1) z) (nthI prog (o + 1)))).regs i = _
    rw [i1]
    show (run prog 0 (exec (Cfg.mk (o + 2) _) (nthI prog (o + 2)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + 2) (upd z 2 (false :: z 2))) (nthI prog (o + 2)))).regs i = _
    rw [i2]
    exact And.intro rfl (fun _ => rfl)
  have hb1 : forall z, True -> Runs prog 2 (o + 4) z (o + 4 + 2) (lenF true z) := by
    intro z _
    show (run prog 1 (exec (Cfg.mk (o + 4) z) (nthI prog (o + 4)))).pc = _ /\
      forall i, (run prog 1 (exec (Cfg.mk (o + 4) z) (nthI prog (o + 4)))).regs i = _
    rw [i4]
    show (run prog 0 (exec (Cfg.mk (o + 5) _) (nthI prog (o + 5)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + 5) (upd z 2 (true :: z 2))) (nthI prog (o + 5)))).regs i = _
    rw [i5]
    exact And.intro rfl (fun _ => rfl)
  have L := loop2_inv 13 (fun _ _ => 2) lenF (fun _ => True) prog o (o + 4) (o + 1 + 2) (o + 4 + 2) (o + 7)
    i0 i3 i6 hb0 hb1 (fun _ _ => rfl) (fun _ _ _ _ _ => True.intro) (fun _ _ _ => True.intro) l x h13 True.intro
  exact runs_cnt prog _ _ _ _ _ _ (len_steps l x) L

/-! ## RED -/

theorem ne18 (i a : Nat) (hi : 18 <= i) (ha : a + 1 <= 18) : Nat.beq i a = false :=
  Found.Pnp2.beq_false_of_ne i a (fun e => Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha (Eq.subst (motive := fun z => 18 <= z) e hi)))

theorem lt18 (a : Nat) (h : Nat.ble (a + 1) 18 = true) : a < 18 := Nat.le_of_ble_eq_true h

def eW (pos0 : Nat) (eR : PE) : PE := .add (.add (.c pos0) eR) (.c 1)

def redP (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) : List Ins :=
  seqI lenL (seqI (move 2 13) (seqI (comp 1 17 (eW pos0 eR) 9 18) (seqI (copyF 9 1 10) (seqI (dropI 10 1)
  (seqI (comp 1 17 eT 11 18) (seqI [.push 4 true] (seqI (writer k delta m pos0 q0 s) (move 0 16))))))))

theorem revApp_len : forall (l m : List Bool), (revApp l m).length = l.length + m.length := by
  intro l
  induction l with
  | nil => intro m; exact (Nat.zero_add _).symm
  | cons b l ih =>
    intro m
    show (revApp l (b :: m)).length = l.length + 1 + m.length
    rw [ih]
    exact (Nat.add_right_comm l.length 1 m.length).symm

/-- The step bound of RED, n the input length. -/
def redB (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) (n : Nat) : Nat :=
  (4 * n + 1) + ((3 * n + 1) + (ecost (eW pos0 eR) n + ((4 * (pos0 + pe eR n + 1) + 1 + (3 * (pos0 + pe eR n + 1) + 1)) +
  (1 + (ecost eT n + (1 + (Found.Pnp35.WB k delta m pos0 q0 s (pe eR n) (pe eT n) n +
  (3 * Found.Pnp35.WB k delta m pos0 q0 s (pe eR n) (pe eT n) n + 1))))))))

theorem redP_run (prog : List Ins) (o k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool)
    (s : Nat) (eR eT : PE) (hf : Frag prog o (redP k delta m pos0 q0 s eR eT)) (l : List Bool) (x : Nat -> List Bool)
    (h13 : x 13 = l) (hx : forall i, Nat.beq i 13 = false -> x i = []) :
    Exists fun N => Exists fun y => Runs prog N o x (o + (redP k delta m pos0 q0 s eR eT).length) y /\
      y 16 = encCNF (full delta k (pos0 + pe eR l.length + 1) (pe eT l.length)
        (allPins pos0 q0 m (pos0 + pe eR l.length + 1) ++ inPins (inpOf s l))) /\
      N <= redB k delta m pos0 q0 s eR eT l.length := by
  have g0 := frag_seq prog o _ _ hf
  have g1 := frag_seq prog _ _ _ g0.2
  have g2 := frag_seq prog _ _ _ g1.2
  have g3 := frag_seq prog _ _ _ g2.2
  have g4 := frag_seq prog _ _ _ g3.2
  have g5 := frag_seq prog _ _ _ g4.2
  have g6 := frag_seq prog _ _ _ g5.2
  have g7 := frag_seq prog _ _ _ g6.2
  -- 1. LEN
  have R1 := runs_len prog _ _ _ _ 7 lenL.length rfl (lenL_run prog o g0.1 l x h13)
  let x1 := iter2 13 lenF l x
  have q1 := len_iter l x h13
  -- 2. MOVE 2 -> 13
  have e1_2 : x1 2 = revApp l [] := q1.1.trans (congrArg (revApp l) (hx 2 rfl))
  have R2 := runs_len prog _ _ _ _ 5 (move 2 13).length rfl (move_runs prog _ 2 13 g1.1 rfl (revApp l []) [] x1 e1_2 q1.2.2.1)
  let x2 := upd (upd x1 2 []) 13 (revApp (revApp l []) [])
  have k2 : forall i, 18 <= i -> x2 i = [] := by
    intro i hi
    have a : x2 i = x i := (upd_other _ 13 i _ (ne18 i 13 hi (Nat.le_of_ble_eq_true rfl))).trans
      ((upd_other x1 2 i _ (ne18 i 2 hi (Nat.le_of_ble_eq_true rfl))).trans
        (q1.2.2.2 i (ne18 i 2 hi (Nat.le_of_ble_eq_true rfl)) (ne18 i 13 hi (Nat.le_of_ble_eq_true rfl))
          (ne18 i 17 hi (Nat.le_refl 18))))
    exact a.trans (hx i (ne18 i 13 hi (Nat.le_of_ble_eq_true rfl)))
  have e2_1 : x2 1 = [] := (q1.2.2.2 1 rfl rfl rfl).trans (hx 1 rfl)
  have e2_17 : x2 17 = tr l.length := by
    show iter2 13 lenF l x 17 = tr l.length
    rw [q1.2.1, hx 17 rfl, app_nil'']
  have p2 : Pre 1 17 l.length 18 x2 := And.intro e2_1 (And.intro e2_17 k2)
  -- 3. EVAL W into 9
  have R3 := comp_run 1 17 prog l.length rfl (eW pos0 eR) 9 18 _ x2 g2.1 p2 (lt18 _ rfl)
    (lt18 _ rfl) (lt18 _ rfl) rfl rfl
  let x3 := upd x2 9 (tr (pe (eW pos0 eR) l.length) ++ x2 9)
  have e2_9 : x2 9 = [] := (q1.2.2.2 9 rfl rfl rfl).trans (hx 9 rfl)
  have e3_9 : x3 9 = tr (pos0 + pe eR l.length + 1) := by
    show tr (pe (eW pos0 eR) l.length) ++ x2 9 = _
    rw [e2_9, app_nil'']
    rfl
  -- 4. COPY 9 -> 10
  have R4 := runs_len prog _ _ _ _ 9 (copyF 9 1 10).length rfl
    (copy_run prog _ 9 1 10 g3.1 rfl rfl rfl (pos0 + pe eR l.length + 1) x3 e3_9 e2_1)
  let x4 := upd x3 10 (tr (pos0 + pe eR l.length + 1) ++ x3 10)
  have e4_10 : x4 10 = tr (pos0 + pe eR l.length + 1) := by
    show tr (pos0 + pe eR l.length + 1) ++ iter2 13 lenF l x 10 = _
    rw [(q1.2.2.2 10 rfl rfl rfl).trans (hx 10 rfl), app_nil'']
  -- 5. DROP 10 1
  have R5 := runs_len prog _ _ _ _ _ _ (len_drop 10 1).symm (drop_run prog 10 1 _ (pos0 + pe eR l.length) x4 g4.1 e4_10)
  let x5 := upd x4 10 (tr (pos0 + pe eR l.length))
  have k5 : forall i, 18 <= i -> x5 i = [] := fun i hi =>
    (upd_other _ 10 i _ (ne18 i 10 hi (Nat.le_of_ble_eq_true rfl))).trans
      ((upd_other _ 10 i _ (ne18 i 10 hi (Nat.le_of_ble_eq_true rfl))).trans
        ((upd_other _ 9 i _ (ne18 i 9 hi (Nat.le_of_ble_eq_true rfl))).trans (k2 i hi)))
  have p5 : Pre 1 17 l.length 18 x5 := And.intro e2_1 (And.intro e2_17 k5)
  -- 6. EVAL T into 11
  have R6 := comp_run 1 17 prog l.length rfl eT 11 18 _ x5 g5.1 p5 (lt18 _ rfl)
    (lt18 _ rfl) (lt18 _ rfl) rfl rfl
  let x6 := upd x5 11 (tr (pe eT l.length) ++ x5 11)
  -- 7. push 1 on 4
  have R7 := push_run prog _ 4 true g6.1 x6
  let x7 := upd x6 4 (true :: x6 4)
  -- 8. WRITER
  have z : forall i, Nat.beq i 2 = false -> Nat.beq i 13 = false -> Nat.beq i 17 = false -> x1 i = [] :=
    fun i a b c => (q1.2.2.2 i a b c).trans (hx i b)
  have w11 : x7 11 = tr (pe eT l.length) := by
    show tr (pe eT l.length) ++ x1 11 = _
    rw [z 11 rfl rfl rfl, app_nil'']
  have w4 : x7 4 = tr 1 := by
    show true :: x1 4 = tr 1
    rw [z 4 rfl rfl rfl]
    rfl
  have W8 := writer_run prog _ k delta m pos0 q0 s (pe eR l.length) (pe eT l.length) l g7.1 x7
    (z 0 rfl rfl rfl) e2_1 rfl (z 3 rfl rfl rfl) w4 (z 5 rfl rfl rfl) (z 6 rfl rfl rfl) (z 7 rfl rfl rfl) e3_9 rfl w11 (z 12 rfl rfl rfl) (revApp_twice l)
    (z 14 rfl rfl rfl) (z 15 rfl rfl rfl)
  exact Exists.elim W8 fun N8 hN => Exists.elim hN fun y8 hy => by
    have y16 : y8 16 = [] := (hy.2.2.1 16 (Nat.le_refl 16)).trans (z 16 rfl rfl rfl)
    have R9 := runs_len prog _ _ _ _ 5 (move 0 16).length rfl
      (move_runs prog _ 0 16 g7.2 rfl _ [] y8 hy.2.1 y16)
    have RUN := seq_runs prog _ _ _ _ _ _ _ _ R1 (seq_runs prog _ _ _ _ _ _ _ _ R2 (seq_runs prog _ _ _ _ _ _ _ _ R3
      (seq_runs prog _ _ _ _ _ _ _ _ R4 (seq_runs prog _ _ _ _ _ _ _ _ R5 (seq_runs prog _ _ _ _ _ _ _ _ R6
      (seq_runs prog _ _ _ _ _ _ _ _ R7 (seq_runs prog _ _ _ _ _ _ _ _ hy.1 R9)))))))
    have hx70 : (x7 0).length = 0 := congrArg List.length (z 0 rfl rfl rfl)
    have o8 : (y8 0).length <= Found.Pnp35.WB k delta m pos0 q0 s (pe eR l.length) (pe eT l.length) l.length :=
      Nat.le_trans (Found.Pnp38.runs_len_le prog _ _ _ x7 y8 hy.1 0)
        (Nat.le_trans (Nat.le_of_eq ((congrArg (fun z => z + N8) hx70).trans (Nat.zero_add N8))) hy.2.2.2)
    have b9 : 3 * (revApp (encCNF (full delta k (pos0 + pe eR l.length + 1) (pe eT l.length)
        (allPins pos0 q0 m (pos0 + pe eR l.length + 1) ++ inPins (inpOf s l)))) []).length + 1 <=
        3 * Found.Pnp35.WB k delta m pos0 q0 s (pe eR l.length) (pe eT l.length) l.length + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 3) (Nat.le_trans (Nat.le_of_eq (congrArg List.length hy.2.1).symm) o8)) 1
    have b2 : 3 * (revApp l []).length + 1 <= 3 * l.length + 1 := Nat.le_of_eq (by rw [revApp_len]; rfl)
    have BND := Nat.add_le_add (Nat.le_refl (4 * l.length + 1)) (Nat.add_le_add b2
      (Nat.add_le_add (Nat.le_refl (ecost (eW pos0 eR) l.length))
      (Nat.add_le_add (Nat.le_refl (4 * (pos0 + pe eR l.length + 1) + 1 + (3 * (pos0 + pe eR l.length + 1) + 1)))
      (Nat.add_le_add (Nat.le_refl 1) (Nat.add_le_add (Nat.le_refl (ecost eT l.length))
      (Nat.add_le_add (Nat.le_refl 1) (Nat.add_le_add hy.2.2.2 b9)))))))
    refine Exists.intro _ (Exists.intro _ (And.intro RUN (And.intro ?_ BND)))
    show selR (Nat.beq 16 16) _ _ = _
    exact revApp_twice _

/-- For a Turing machine verifier (Pnp18.red): the register program writes enc (red x). -/
theorem redP_tm (prog : List Ins) (o : Nat) (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE)
    (hf : Frag prog o (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)) (l : List Bool) (x : Nat -> List Bool)
    (h13 : x 13 = l) (hx : forall i, Nat.beq i 13 = false -> x i = []) :
    Exists fun N => Exists fun y => Runs prog N o x (o + (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length) y /\
      y 16 = encCNF (Found.Pnp18.red M (p0 + 1 + pe eR l.length + 1) (pe eT l.length) p0 q0 (inpOf s l)) /\
      N <= redB (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT l.length :=
  redP_run prog o (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT hf l x h13 hx

end Found.Pnp37

#print axioms Found.Pnp37.move_runs
#print axioms Found.Pnp37.len_iter
#print axioms Found.Pnp37.len_steps
#print axioms Found.Pnp37.lenL_run
#print axioms Found.Pnp37.ne18
#print axioms Found.Pnp37.revApp_len
#print axioms Found.Pnp37.lt18
#print axioms Found.Pnp37.redP_run
#print axioms Found.Pnp37.redP_tm
