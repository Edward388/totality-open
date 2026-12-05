/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 165. found/Owf165 -- a clocked evaluation stage with a timeout exit (T332L, the
  prediction law, 3).

  EvalG Q I reads enc (1^n) (enc u (enc u' p)) and writes enc (1^n) (enc u' (enc [v] p)) where
  v = bitOut (resRM I (pe Q n) (enc u (1^n))): it puts pe Q n ticks on register 3, builds
  enc u (1^n) as the input of I relocated to registers from 20 on, and runs the clocked block
  with a timeout exit (Owf162); a timeout gives v = false.  Every run of EvalG ends.
    * hiB, ble_le, allNe_ge, allNe_hi: registers from 20 on;
    * evg_res: the result within evB steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf164

namespace Found.Owf165

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp67 (relocP)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf3 (bitOut)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev revApp_len res_of_runs app_nil')
open Found.Owf126 (onesC)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf132 (tr_ones)
open Found.Owf133 (pushI pushL loopF costL pushes_run loop_run loopF_other pushL_notin dup_val dbl_val revDbl_eq cost_le loopF_r)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr tr_len inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR)
open Found.Owf162 (blkF blkF_len stageF_some stageF_none)
open Found.Owf163 (allNe ZeroB zb_sub zb_frame1 zb_frame2 zb_frame3 zb_clear zb_at)

/-! ## Registers from 20 on -/

def hiB : List Nat -> Bool
  | [] => true
  | a :: l => cond (Nat.ble (a + 1) 20) (hiB l) false

theorem ble_le : forall a b : Nat, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem allNe_ge (i : Nat) (hi : 20 <= i) : forall l : List Nat, hiB l = true -> allNe i l = true
  | [], _ => rfl
  | a :: l, h => by
    cases e : Nat.ble (a + 1) 20 with
    | false =>
      have h' : cond (Nat.ble (a + 1) 20) (hiB l) false = true := h
      rw [e] at h'
      cases h'
    | true =>
      have h' : cond (Nat.ble (a + 1) 20) (hiB l) false = true := h
      rw [e] at h'
      show cond (Nat.beq i a) false (allNe i l) = true
      rw [Found.Pnp56.beq_gt i a (Nat.lt_of_lt_of_le (ble_le _ _ e) hi)]
      exact allNe_ge i hi l h'

theorem allNe_hi (i : Nat) (e : Nat.beq i 13 = false) (l : List Nat) (h : hiB l = true) :
    allNe (i + 20) (33 :: l) = true := by
  show cond (Nat.beq (i + 20) 33) false (allNe (i + 20) l) = true
  have b : Nat.beq (i + 20) 33 = false := (Found.Pnp56.beq_add_r i 13 20).trans e
  rw [b]
  exact allNe_ge (i + 20) (Nat.le_add_left 20 i) l h

/-! ## The stage -/

def DU0 : List (Nat × Bool) := [(33, false), (10, false)]
def DU1 : List (Nat × Bool) := [(33, true), (10, true)]
def DB0 : List (Nat × Bool) := [(33, false), (33, false)]
def DB1 : List (Nat × Bool) := [(33, true), (33, false)]
def P33 : List (Nat × Bool) := [(33, true), (33, true)]
def TL : List Ins := [.pop 36 1 1 3, .push 15 false, .jmp 5, .push 15 true, .jmp 5]

def lQ (Q : PE) : Nat := (Found.Pnp36.comp 6 2 Q 3 20).length
def lR (I : List Ins) : Nat := (relocP 20 I).length
def oX (Q : PE) (I : List Ins) : Nat := 26 + lQ Q + 16 + (lR I + lR I) + 2

def EvalG (Q : PE) (I : List Ins) : List Ins :=
  (Found.Pnp71.unencP 13 2).map (shift 0) ++ ((Found.Pnp71.unencP 13 1).map (shift 7) ++
  ((Found.Pnp71.unencP 13 9).map (shift 14) ++ ((move 13 12).map (shift 21) ++
  ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 26) ++ ((loopP 2 DU0 DU1).map (shift (26 + lQ Q)) ++
  (pushI P33 ++ ((loopP 1 DB0 DB1).map (shift (26 + lQ Q + 9)) ++
  (blkF (26 + lQ Q + 16) 3 (lR I) (oX Q I + 1) 0 (relocP 20 I) ++ (TL.map (shift (oX Q I)) ++
  ((move 12 16).map (shift (oX Q I + 5)) ++ (pushI TT ++ ((loopP 15 D0 D1).map (shift (oX Q I + 12)) ++
  (pushI TT ++ ((loopP 9 D0 D1).map (shift (oX Q I + 21)) ++
  (pushI TT ++ (loopP 10 D0 D1).map (shift (oX Q I + 30)))))))))))))))))

def evB (n U U' P m E : Nat) : Nat :=
  (4 * n + 2) + (4 * U + 2) + (4 * U' + 2) + (3 * P + 1) + E + (n * (2 + 2) + 1) + 2 + (U * (2 + 2) + 1) +
    (m + m + 5) + (3 * P + 1) + 2 + (1 * (2 + 2) + 1) + 2 + (U' * (2 + 2) + 1) + 2 + (n * (2 + 2) + 1)

theorem p33_val (x : Nat -> List Bool) : pushL P33 x 33 = true :: true :: x 33 := by
  show upd (upd x 33 (true :: x 33)) 33 (true :: upd x 33 (true :: x 33) 33) 33 = _
  rw [upd_same, upd_same]

theorem p33_other (x : Nat -> List Bool) (i : Nat) (h : Nat.beq i 33 = false) : pushL P33 x i = x i :=
  pushL_notin P33 x i (And.intro h (And.intro h True.intro))

theorem evg_res (Q : PE) (I : List Ins) (n : Nat) (u u' p : List Bool) (t : Nat)
    (ht : evB n u.length u'.length p.length (pe Q n) (Found.Pnp36.ecost Q n) <= t) :
    resRM (EvalG Q I) t (enc (tr n) (enc u (enc u' p))) =
      some (enc (tr n) (enc u' (enc [bitOut (resRM I (pe Q n) (enc u (tr n)))] p))) := by
  let m := pe Q n
  let y := enc u (tr n)
  let prog := EvalG Q I
  let LQ := lQ Q
  let LR := lR I
  let X := oX Q I
  let x0 := inpR (enc (tr n) (enc u (enc u' p)))
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub prog 26 ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 26)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  rw [Found.Owf130.map_len (shift 26) (Found.Pnp36.comp 6 2 Q 3 20)] at r4
  have s5 : Sub prog (26 + LQ) ((loopP 2 DU0 DU1).map (shift (26 + LQ))) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog (26 + LQ + 7) (pushI P33) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 : Sub prog (26 + LQ + 9) ((loopP 1 DB0 DB1).map (shift (26 + LQ + 9))) := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 : Sub prog (26 + LQ + 16) (blkF (26 + LQ + 16) 3 (relocP 20 I).length (X + 1) 0 (relocP 20 I)) :=
    sub_app_l _ _ _ _ r7
  have r8 : Sub prog X (TL.map (shift X) ++ ((move 12 16).map (shift (X + 5)) ++ (pushI TT ++
      ((loopP 15 D0 D1).map (shift (X + 12)) ++ (pushI TT ++ ((loopP 9 D0 D1).map (shift (X + 21)) ++
      (pushI TT ++ (loopP 10 D0 D1).map (shift (X + 30))))))))) := by
    have a := sub_app_r _ _ _ _ r7
    rw [blkF_len] at a
    exact a
  have s9 : Sub prog X (TL.map (shift X)) := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 : Sub prog (X + 5) ((move 12 16).map (shift (X + 5))) := sub_app_l _ _ _ _ r9
  have r10 := sub_app_r _ _ _ _ r9
  have s11 : Sub prog (X + 10) (pushI TT) := sub_app_l _ _ _ _ r10
  have r11 := sub_app_r _ _ _ _ r10
  have s12 : Sub prog (X + 12) ((loopP 15 D0 D1).map (shift (X + 12))) := sub_app_l _ _ _ _ r11
  have r12 := sub_app_r _ _ _ _ r11
  have s13 : Sub prog (X + 19) (pushI TT) := sub_app_l _ _ _ _ r12
  have r13 := sub_app_r _ _ _ _ r12
  have s14 : Sub prog (X + 21) ((loopP 9 D0 D1).map (shift (X + 21))) := sub_app_l _ _ _ _ r13
  have r14 := sub_app_r _ _ _ _ r13
  have s15 : Sub prog (X + 28) (pushI TT) := sub_app_l _ _ _ _ r14
  have s16 : Sub prog (X + 30) ((loopP 10 D0 D1).map (shift (X + 30))) := sub_app_r _ _ _ _ r14
  have f0 : Frag prog 0 (Found.Pnp71.unencP 13 2) := sub_frag _ _ _ s0
  have f1 : Frag prog 7 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s1
  have f2 : Frag prog 14 (Found.Pnp71.unencP 13 9) := sub_frag _ _ _ s2
  have f3 : Frag prog 21 (move 13 12) := sub_frag _ _ _ s3
  have fT : Frag prog X TL := sub_frag _ _ _ s9
  have fM : Frag prog (X + 5) (move 12 16) := sub_frag _ _ _ s10
  -- unpack 1^n, u, u' and the payload
  have u1 := unR prog 0 2 f0 rfl (tr n) (enc u (enc u' p)) x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 2 x0 (tr n) (enc u (enc u' p))
  have u2 := unR prog 7 1 f1 rfl u (enc u' p) U1 (uo_S 13 2 rfl x0 _ _)
  let U2 := Found.Pnp71.unOut 13 1 U1 u (enc u' p)
  have u3 := unR prog 14 9 f2 rfl u' p U2 (uo_S 13 1 rfl U1 _ _)
  let U3 := Found.Pnp71.unOut 13 9 U2 u' p
  have z0 : ZeroB x0 [13] := fun i hi => inp_other _ i (Found.Owf163.an_cons i 13 [] hi).1
  have z1 : ZeroB U1 [2, 13, 13] := zb_frame2 x0 U1 2 13 [13] z0 (fun i a b => uo_o 13 2 i a b x0 _ _)
  have z2 : ZeroB U2 [1, 13, 2, 13, 13] := zb_frame2 U1 U2 1 13 _ z1 (fun i a b => uo_o 13 1 i a b U1 _ _)
  have z3 : ZeroB U3 [9, 13, 1, 13, 2, 13, 13] := zb_frame2 U2 U3 9 13 _ z2 (fun i a b => uo_o 13 9 i a b U2 _ _)
  have c2 : U3 2 = tr n := (uo_o 13 9 2 rfl rfl U2 _ _).trans ((uo_o 13 1 2 rfl rfl U1 _ _).trans
    ((uo_X 13 2 x0 _ _).trans ((congrArg (revApp (tr n)) (inp_other _ 2 rfl)).trans (revApp_tr n))))
  have c1 : U3 1 = revApp u [] := (uo_o 13 9 1 rfl rfl U2 _ _).trans ((uo_X 13 1 U1 u _).trans
    (congrArg (revApp u) (zb_at U1 _ z1 1 rfl)))
  have c9 : U3 9 = revApp u' [] := (uo_X 13 9 U2 u' _).trans (congrArg (revApp u') (zb_at U2 _ z2 9 rfl))
  have c13 : U3 13 = p := uo_S 13 9 rfl U2 _ _
  obtain ⟨M1, hM1⟩ := mvR prog 21 13 12 f3 rfl p U3 c13 (zb_at U3 _ z3 12 rfl)
  have zM1 : ZeroB M1 [1, 2, 9, 12] :=
    zb_clear M1 13 _ (zb_sub M1 _ [13, 1, 2, 9, 12] (zb_frame2 U3 M1 13 12 _ z3 hM1.2.2.2) rfl) hM1.2.2.1
  have m2 : M1 2 = tr n := (hM1.2.2.2 2 rfl rfl).trans c2
  have m1 : M1 1 = revApp u [] := (hM1.2.2.2 1 rfl rfl).trans c1
  have m9 : M1 9 = revApp u' [] := (hM1.2.2.2 9 rfl rfl).trans c9
  have m12 : M1 12 = revApp p [] := hM1.2.1
  -- the counter
  have hpre : Found.Pnp36.Pre 6 2 n 20 M1 :=
    And.intro (zb_at M1 _ zM1 6 rfl) (And.intro m2 (fun i hi => zb_at M1 _ zM1 i (allNe_ge i hi _ rfl)))
  have c4 := Found.Pnp36.comp_run 6 2 prog n rfl Q 3 20 26 M1 (sub_frag _ _ _ s4) hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zb_at M1 _ zM1 3 rfl, app_nil'] at c4
  let R3 := upd M1 3 (tr m)
  have zR3 : ZeroB R3 [3, 1, 2, 9, 12] := zb_frame1 M1 R3 3 _ zM1 (fun i h => upd_other M1 3 i _ h)
  have k3 : forall i, Nat.beq i 3 = false -> R3 i = M1 i := fun i h => upd_other M1 3 i _ h
  -- two copies of 1^n
  have r3_2 : R3 2 = tr n := (k3 2 rfl).trans m2
  have l5 := loop_run prog (26 + LQ) 2 DU0 DU1 (lpAt_of prog _ 2 DU0 DU1 s5)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) R3 r3_2
  let R4 := loopF 2 DU0 DU1 (tr n) R3
  have dv := dup_val 2 33 10 rfl rfl rfl (tr n) R3
  have k4 : forall i, Nat.beq i 2 = false -> Nat.beq i 33 = false -> Nat.beq i 10 = false -> R4 i = R3 i :=
    fun i a b c => loopF_other 2 DU0 DU1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ R3
  have r4_2 : R4 2 = [] := loopF_r 2 DU0 DU1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (tr n) R3 r3_2
  have zR4 : ZeroB R4 [33, 10, 3, 1, 9, 12] :=
    zb_clear R4 2 _ (zb_sub R4 _ [2, 33, 10, 3, 1, 9, 12] (zb_frame3 R3 R4 2 33 10 _ zR3 k4) rfl) r4_2
  have r4_33 : R4 33 = tr n := dv.1.trans ((congrArg (revApp (tr n)) (zb_at R3 _ zR3 33 rfl)).trans (revApp_tr n))
  have r4_10 : R4 10 = tr n := dv.2.trans ((congrArg (revApp (tr n)) (zb_at R3 _ zR3 10 rfl)).trans (revApp_tr n))
  -- 1 1 on 33
  have p6 := pushes_run prog P33 (26 + LQ + 7) R4 s6
  let R5 := pushL P33 R4
  have zR5 : ZeroB R5 [33, 10, 3, 1, 9, 12] := zb_sub R5 _ _ (zb_frame1 R4 R5 33 _ zR4 (fun i h => p33_other R4 i h)) rfl
  have r5_33 : R5 33 = true :: true :: tr n := (p33_val R4).trans (congrArg (fun l => true :: true :: l) r4_33)
  have r5_1 : R5 1 = revApp u [] := (p33_other R4 1 rfl).trans ((k4 1 rfl rfl rfl).trans ((k3 1 rfl).trans m1))
  -- dbl u on 33
  have l7 := loop_run prog (26 + LQ + 9) 1 DB0 DB1 (lpAt_of prog _ 1 DB0 DB1 s7)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp u []) R5 r5_1
  let R6 := loopF 1 DB0 DB1 (revApp u []) R5
  have k6 : forall i, Nat.beq i 1 = false -> Nat.beq i 33 = false -> R6 i = R5 i :=
    fun i a b => loopF_other 1 DB0 DB1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ R5
  have r6_1 : R6 1 = [] := loopF_r 1 DB0 DB1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (revApp u []) R5 r5_1
  have zR6 : ZeroB R6 [33, 10, 3, 9, 12] :=
    zb_clear R6 1 _ (zb_sub R6 _ [1, 33, 10, 3, 9, 12] (zb_frame2 R5 R6 1 33 _ zR5 k6) rfl) r6_1
  have r6_33 : R6 33 = y := by
    show loopF 1 [(33, false), (33, false)] [(33, true), (33, false)] (revApp u []) R5 33 = dbl u ++ true :: true :: tr n
    rw [dbl_val 1 33 rfl (revApp u []) R5, revDbl_eq, r5_33]
  have r6_3 : R6 3 = tr m := (k6 3 rfl rfl).trans ((p33_other R4 3 rfl).trans ((k4 3 rfl rfl rfl).trans (upd_same M1 3 _)))
  have kL : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 33 = false ->
      Nat.beq i 10 = false -> R6 i = M1 i := fun i a b c d e =>
    (k6 i a d).trans ((p33_other R4 i d).trans ((k4 i b d e).trans (k3 i c)))
  -- the clocked block
  have hR : forall i, R6 (i + 20) = inpR y i := by
    intro i
    cases e : Nat.beq i 13 with
    | true =>
      rw [Found.Pnp2.beq_eq i 13 e]
      exact r6_33.trans (inpR_13 y).symm
    | false =>
      show R6 (i + 20) = selR (Nat.beq i 13) y []
      rw [e]
      exact zb_at R6 _ zR6 (i + 20) (allNe_hi i e [10, 3, 9, 12] rfl)
  have hC : R6 3 = onesC m := r6_3.trans (tr_ones m)
  have h320 : 3 < 20 := Nat.le_add_right 4 16
  have mrg : Exists fun N8 => Exists fun R8 => N8 <= m + m + 5 /\ Runs prog N8 (26 + LQ + 16) R6 (X + 5) R8 /\
      R8 15 = [bitOut (resRM I m y)] /\
      (forall i, i < 20 -> Nat.beq i 3 = false -> Nat.beq i 15 = false -> R8 i = R6 i) := by
    cases hres : resRM I m y with
    | some z =>
      obtain ⟨N, R', hN⟩ := stageF_some prog (26 + LQ + 16) 3 20 (X + 1) I h320 s8 m y z R6 hR hC hres
      have q36 : R' 36 = z := hN.2.2.1
      have q15 : R' 15 = [] := (hN.2.2.2.1 15 (Nat.le_add_right 16 4) rfl).trans (zb_at R6 _ zR6 15 rfl)
      have kq : forall i, i < 20 -> Nat.beq i 3 = false -> R' i = R6 i := hN.2.2.2.1
      cases z with
      | nil =>
        have a1 := run1_pop_nil prog X 36 (X + 1) (X + 1) (X + 3) (fT 0 _ rfl) R' q36
        have a2 := run1_push prog (X + 1) 15 false (fT 1 _ rfl) R'
        have a3 := run1_jmp prog (X + 1 + 1) (X + 5) (fT 2 _ rfl) (upd R' 15 (false :: R' 15))
        refine Exists.intro _ (Exists.intro (upd R' 15 (false :: R' 15)) (And.intro ?_ (And.intro
          (runs_seq prog _ _ _ _ _ R6 R' _ (runs_seq prog _ _ _ _ _ R6 R' R' hN.2.1 a1)
            (runs_seq prog _ _ _ _ _ R' _ _ a2 a3)) (And.intro ?_ ?_))))
        · exact Nat.le_succ_of_le (Nat.add_le_add_right (Nat.add_le_add_right hN.1 1) (1 + 1))
        · show upd R' 15 (false :: R' 15) 15 = [false]
          rw [upd_same, q15]
        · intro i hi h3 h15
          show upd R' 15 _ i = R6 i
          rw [upd_other R' 15 i _ h15]
          exact kq i hi h3
      | cons bb z' =>
        have a1 := run1_pop_cons prog X 36 (X + 1) (X + 1) (X + 3) (fT 0 _ rfl) R' bb z' q36
        let R'' := upd R' 36 z'
        have q15' : R'' 15 = [] := q15
        have kq' : forall i, i < 20 -> Nat.beq i 3 = false -> R'' i = R6 i := fun i hi h3 =>
          (upd_other R' 36 i z' (Found.Pnp56.beq_lt i 36 (Nat.lt_of_lt_of_le hi (Nat.le_add_right 20 16)))).trans (kq i hi h3)
        cases bb with
        | false =>
          have a2 := run1_push prog (X + 1) 15 false (fT 1 _ rfl) R''
          have a3 := run1_jmp prog (X + 1 + 1) (X + 5) (fT 2 _ rfl) (upd R'' 15 (false :: R'' 15))
          refine Exists.intro _ (Exists.intro (upd R'' 15 (false :: R'' 15)) (And.intro ?_ (And.intro
            (runs_seq prog _ _ _ _ _ R6 R'' _ (runs_seq prog _ _ _ _ _ R6 R' R'' hN.2.1 a1)
              (runs_seq prog _ _ _ _ _ R'' _ _ a2 a3)) (And.intro ?_ ?_))))
          · exact Nat.le_succ_of_le (Nat.add_le_add_right (Nat.add_le_add_right hN.1 1) (1 + 1))
          · show upd R'' 15 (false :: R'' 15) 15 = [false]
            rw [upd_same, q15']
          · intro i hi h3 h15
            show upd R'' 15 _ i = R6 i
            rw [upd_other R'' 15 i _ h15]
            exact kq' i hi h3
        | true =>
          have a2 := run1_push prog (X + 3) 15 true (fT 3 _ rfl) R''
          have a3 := run1_jmp prog (X + 3 + 1) (X + 5) (fT 4 _ rfl) (upd R'' 15 (true :: R'' 15))
          refine Exists.intro _ (Exists.intro (upd R'' 15 (true :: R'' 15)) (And.intro ?_ (And.intro
            (runs_seq prog _ _ _ _ _ R6 R'' _ (runs_seq prog _ _ _ _ _ R6 R' R'' hN.2.1 a1)
              (runs_seq prog _ _ _ _ _ R'' _ _ a2 a3)) (And.intro ?_ ?_))))
          · exact Nat.le_succ_of_le (Nat.add_le_add_right (Nat.add_le_add_right hN.1 1) (1 + 1))
          · show upd R'' 15 (true :: R'' 15) 15 = [true]
            rw [upd_same, q15']
          · intro i hi h3 h15
            show upd R'' 15 _ i = R6 i
            rw [upd_other R'' 15 i _ h15]
            exact kq' i hi h3
    | none =>
      obtain ⟨N, R', hN⟩ := stageF_none prog (26 + LQ + 16) 3 20 (X + 1) I h320 s8 m y R6 hR hC hres
      have q15 : R' 15 = [] := (hN.2.2 15 (Nat.le_add_right 16 4) rfl).trans (zb_at R6 _ zR6 15 rfl)
      have a2 := run1_push prog (X + 1) 15 false (fT 1 _ rfl) R'
      have a3 := run1_jmp prog (X + 1 + 1) (X + 5) (fT 2 _ rfl) (upd R' 15 (false :: R' 15))
      refine Exists.intro _ (Exists.intro (upd R' 15 (false :: R' 15)) (And.intro ?_ (And.intro
        (runs_seq prog _ _ _ _ _ R6 R' _ hN.2.1 (runs_seq prog _ _ _ _ _ R' _ _ a2 a3)) (And.intro ?_ ?_))))
      · exact Nat.le_succ_of_le (Nat.add_le_add_right hN.1 (1 + 1))
      · show upd R' 15 (false :: R' 15) 15 = [false]
        rw [upd_same, q15]
      · intro i hi h3 h15
        show upd R' 15 _ i = R6 i
        rw [upd_other R' 15 i _ h15]
        exact hN.2.2 i hi h3
  obtain ⟨N8, R8, h8⟩ := mrg
  have r8_12 : R8 12 = revApp p [] := (h8.2.2.2 12 (Nat.le_add_right 13 7) rfl rfl).trans ((kL 12 rfl rfl rfl rfl rfl).trans m12)
  have r8_16 : R8 16 = [] := (h8.2.2.2 16 (Nat.le_add_right 17 3) rfl rfl).trans (zb_at R6 _ zR6 16 rfl)
  have r8_9 : R8 9 = revApp u' [] := (h8.2.2.2 9 (Nat.le_add_right 10 10) rfl rfl).trans ((kL 9 rfl rfl rfl rfl rfl).trans m9)
  have r8_10 : R8 10 = tr n := (h8.2.2.2 10 (Nat.le_add_right 11 9) rfl rfl).trans
    ((k6 10 rfl rfl).trans ((p33_other R4 10 rfl).trans r4_10))
  -- the output
  obtain ⟨M9, hM9⟩ := mvR prog (X + 5) 12 16 fM rfl (revApp p []) R8 r8_12 r8_16
  have q16 : M9 16 = p := hM9.2.1.trans (rev_rev p)
  have q15 : M9 15 = [bitOut (resRM I m y)] := (hM9.2.2.2 15 rfl rfl).trans h8.2.2.1
  have q9 : M9 9 = revApp u' [] := (hM9.2.2.2 9 rfl rfl).trans r8_9
  have q10 : M9 10 = tr n := (hM9.2.2.2 10 rfl rfl).trans r8_10
  have p10 := pushes_run prog TT (X + 10) M9 s11
  let R10 := pushL TT M9
  have l11 := loop_run prog (X + 12) 15 D0 D1 (lpAt_of prog _ 15 D0 D1 s12)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) [bitOut (resRM I m y)] R10
    ((tt_other M9 15 rfl).trans q15)
  let R11 := loopF 15 D0 D1 [bitOut (resRM I m y)] R10
  have w16 : R11 16 = enc [bitOut (resRM I m y)] p := by
    show loopF 15 D0 D1 [bitOut (resRM I m y)] R10 16 = _
    rw [dbl16 15 rfl]
    refine (revDbl_eq [bitOut (resRM I m y)] (R10 16)).trans ?_
    show dbl [_] ++ pushL TT M9 16 = _
    rw [tt_val, q16]
    rfl
  have w9 : R11 9 = revApp u' [] := (loopF_other 15 D0 D1 9 rfl (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) _ R10).trans ((tt_other M9 9 rfl).trans q9)
  have w10 : R11 10 = tr n := (loopF_other 15 D0 D1 10 rfl (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) _ R10).trans ((tt_other M9 10 rfl).trans q10)
  have p12 := pushes_run prog TT (X + 19) R11 s13
  let R12 := pushL TT R11
  have l13 := loop_run prog (X + 21) 9 D0 D1 (lpAt_of prog _ 9 D0 D1 s14)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp u' []) R12
    ((tt_other R11 9 rfl).trans w9)
  let R13 := loopF 9 D0 D1 (revApp u' []) R12
  have x16 : R13 16 = enc u' (enc [bitOut (resRM I m y)] p) := by
    show loopF 9 D0 D1 (revApp u' []) R12 16 = _
    rw [dbl16 9 rfl, revDbl_eq]
    show dbl u' ++ pushL TT R11 16 = _
    rw [tt_val, w16]
    rfl
  have x10 : R13 10 = tr n := (loopF_other 9 D0 D1 10 rfl (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) _ R12).trans ((tt_other R11 10 rfl).trans w10)
  have p14 := pushes_run prog TT (X + 28) R13 s15
  let R14 := pushL TT R13
  have l15 := loop_run prog (X + 30) 10 D0 D1 (lpAt_of prog _ 10 D0 D1 s16)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) R14
    ((tt_other R13 10 rfl).trans x10)
  have y16 : loopF 10 D0 D1 (tr n) R14 16 = enc (tr n) (enc u' (enc [bitOut (resRM I m y)] p)) := by
    rw [dbl16 10 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT R13 16 = _
    rw [tt_val, x16]
    rfl
  have all := runs_seq prog _ _ 0 (X + 30) (X + 37) _ R14 _
    (runs_seq prog _ _ 0 (X + 28) (X + 30) _ R13 R14
    (runs_seq prog _ _ 0 (X + 21) (X + 28) _ R12 R13
    (runs_seq prog _ _ 0 (X + 19) (X + 21) _ R11 R12
    (runs_seq prog _ _ 0 (X + 12) (X + 19) _ R10 R11
    (runs_seq prog _ _ 0 (X + 10) (X + 12) _ M9 R10
    (runs_seq prog _ _ 0 (X + 5) (X + 10) _ R8 M9
    (runs_seq prog _ _ 0 (26 + LQ + 16) (X + 5) _ R6 R8
    (runs_seq prog _ _ 0 (26 + LQ + 9) (26 + LQ + 16) _ R5 R6
    (runs_seq prog _ _ 0 (26 + LQ + 7) (26 + LQ + 9) _ R4 R5
    (runs_seq prog _ _ 0 (26 + LQ) (26 + LQ + 7) _ R3 R4
    (runs_seq prog _ _ 0 26 (26 + LQ) _ M1 R3
    (runs_seq prog _ _ 0 21 26 _ U3 M1
    (runs_seq prog _ _ 0 14 21 _ U2 U3
    (runs_seq prog _ _ 0 7 14 x0 U1 U2 u1 u2) u3) hM1.1) c4) l5) p6) l7) h8.2.1) hM9.1) p10) l11) p12) l13) p14) l15
  have elen : X + 37 = prog.length := by
    show X + 37 = (List.map (shift 0) (Found.Pnp71.unencP 13 2) ++ _).length
    rw [Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app,
      Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
      Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
      Found.Owf130.map_len, Found.Owf130.map_len, blkF_len]
    show 26 + LQ + 16 + (LR + LR) + 2 + 37 = 7 + (7 + (7 + (5 + (LQ + (7 + (2 + (7 + ((LR + LR + 2) +
      (5 + (5 + (2 + (7 + (2 + (7 + (2 + 7)))))))))))))))
    generalize LQ = a
    generalize LR = c
    lib_nat
  rw [elen] at all
  show resRM prog t (enc (tr n) (enc u (enc u' p))) = _
  rw [res_of_runs prog _ t _ _ all ?_, y16]
  refine Nat.le_trans ?_ ht
  have t1 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [tr_len])
  have kc5 : costL DU0 DU1 (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le DU0 DU1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have kc7 : costL DB0 DB1 (revApp u []) <= u.length * (2 + 2) + 1 := by
    have a := cost_le DB0 DB1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp u [])
    rw [len_revApp_nil] at a
    exact a
  have t10 : 3 * (revApp p []).length + 1 <= 3 * p.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
  have kc11 : costL D0 D1 [bitOut (resRM I m y)] <= 1 * (2 + 2) + 1 :=
    cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) [bitOut (resRM I m y)]
  have kc13 : costL D0 D1 (revApp u' []) <= u'.length * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp u' [])
    rw [len_revApp_nil] at a
    exact a
  have kc15 : costL D0 D1 (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have A2 := Nat.add_le_add t1 (Nat.le_refl (4 * u.length + 2))
  have A3 := Nat.add_le_add A2 (Nat.le_refl (4 * u'.length + 2))
  have A4 := Nat.add_le_add A3 (Nat.le_refl (3 * p.length + 1))
  have A5 := Nat.add_le_add A4 (Nat.le_refl (Found.Pnp36.ecost Q n))
  have A6 := Nat.add_le_add A5 kc5
  have A7 := Nat.add_le_add A6 (Nat.le_refl 2)
  have A8 := Nat.add_le_add A7 kc7
  have A9 := Nat.add_le_add A8 h8.1
  have A10 := Nat.add_le_add A9 t10
  have A11 := Nat.add_le_add A10 (Nat.le_refl 2)
  have A12 := Nat.add_le_add A11 kc11
  have A13 := Nat.add_le_add A12 (Nat.le_refl 2)
  have A14 := Nat.add_le_add A13 kc13
  have A15 := Nat.add_le_add A14 (Nat.le_refl 2)
  exact Nat.add_le_add A15 kc15

end Found.Owf165

#print axioms Found.Owf165.ble_le
#print axioms Found.Owf165.allNe_ge
#print axioms Found.Owf165.allNe_hi
#print axioms Found.Owf165.p33_val
#print axioms Found.Owf165.p33_other
#print axioms Found.Owf165.evg_res
