/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 166. found/Owf166 -- the first stage of the predictor (T332L, the prediction law, 4).

  PrepS b reads enc w (enc (1^n) (enc [b0] (enc [] adv))) and writes
    enc (1^n) (enc u0 (enc u1 (enc [b0] []))),   u_c = tk K (dbl w ++ (false :: c :: true :: true :: a')),
  with K = pe b n + 1 and a' = tk K adv (the first K bits of the advice, streamed once): u_c is
  the first K bits of enc (w ++ [c]) adv (pfx_eq, lb_eq).  Every run ends.
    * zb_frame4, tk_le_tk, tk_app_tk, pfx_eq, lb_eq: helpers;
    * prep_res: the result within prB steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf165

namespace Found.Owf166

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev revApp_len res_of_runs app_nil')
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL pushes_run loop_run loopF_other pushL_notin dup_val dbl_val revDbl_eq cost_le loopF_r)
open Found.Owf134 (loopP lpAt_of pushL_val)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr tr_len inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o dbl_app app_assoc')
open Found.Owf142 (STR c1_run)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR)
open Found.Owf158 (CMg cmg_run tk_eq)
open Found.Owf163 (allNe ZeroB an_cons zb_sub zb_frame1 zb_frame2 zb_frame3 zb_clear zb_at)
open Found.Owf165 (allNe_ge)
open Found.Owf37 (tk dp)

theorem zb_frame4 (x y : Nat -> List Bool) (r s t q : Nat) (l : List Nat) (hz : ZeroB x l)
    (hf : forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i t = false -> Nat.beq i q = false -> y i = x i) :
    ZeroB y (r :: s :: t :: q :: l) := fun i hi =>
  have c := an_cons i r _ hi
  have d := an_cons i s _ c.2
  have e := an_cons i t _ d.2
  have f := an_cons i q l e.2
  (hf i c.1 d.1 e.1 f.1).trans (hz i f.2)

theorem tk_zero : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem tk_le_tk : forall (k K : Nat) (l : List Bool), k <= K -> tk k (tk K l) = tk k l
  | 0, _, l, _ => (tk_zero _).trans (tk_zero l).symm
  | _ + 1, 0, _, h => by cases h
  | _ + 1, _ + 1, [], _ => rfl
  | k + 1, K + 1, b :: l, h => congrArg (b :: ·) (tk_le_tk k K l (Nat.le_of_succ_le_succ h))

theorem tk_app_tk (K : Nat) (adv : List Bool) :
    forall (X : List Bool) (k : Nat), k <= K + X.length -> tk k (X ++ tk K adv) = tk k (X ++ adv)
  | [], k, h => tk_le_tk k K adv h
  | _ :: _, 0, _ => (tk_zero _).trans (tk_zero _).symm
  | x :: X, j + 1, h => congrArg (x :: ·) (tk_app_tk K adv X j (Nat.le_of_succ_le_succ h))

theorem otk_len (k : Nat) (l : List Bool) : (tk k l).length <= k := by
  rw [← tk_eq k l]
  exact Found.Owf143.tk_len k l

/-- The first K bits of enc v (tk K adv) are those of enc v adv. -/
theorem pfx_eq (K : Nat) (adv v : List Bool) :
    tk K (enc v (Found.Owf141.tk K adv)) = tk K (enc v adv) := by
  show tk K (dbl v ++ ([true, true] ++ Found.Owf141.tk K adv)) = tk K (dbl v ++ ([true, true] ++ adv))
  rw [tk_eq K adv, ← app_assoc', ← app_assoc']
  exact tk_app_tk K adv _ K (Nat.le_add_right K _)

theorem lb_eq (w : List Bool) (c : Bool) (a : List Bool) :
    dbl w ++ (false :: c :: true :: true :: a) = enc (w ++ [c]) a := by
  show _ = dbl (w ++ [c]) ++ true :: true :: a
  rw [dbl_app, app_assoc']
  rfl

/-! ## The stage -/

def DW0 : List (Nat × Bool) := [(7, false), (8, false)]
def DW1 : List (Nat × Bool) := [(7, true), (8, true)]
def DA0 : List (Nat × Bool) := [(12, false), (17, false)]
def DA1 : List (Nat × Bool) := [(12, true), (17, true)]
def DX0 : List (Nat × Bool) := [(12, false), (12, false)]
def DX1 : List (Nat × Bool) := [(12, true), (12, false)]
def DY0 : List (Nat × Bool) := [(17, false), (17, false)]
def DY1 : List (Nat × Bool) := [(17, true), (17, false)]
def K3 : List (Nat × Bool) := [(3, true), (14, true), (15, true)]
def P12 : List (Nat × Bool) := [(12, true), (12, true), (12, false), (12, false)]
def P17 : List (Nat × Bool) := [(17, true), (17, true), (17, true), (17, false)]

def lA (b : PE) : Nat := (Found.Pnp36.comp 6 2 b 3 20).length
def lB (b : PE) : Nat := (Found.Pnp36.comp 6 2 b 14 20).length
def lC (b : PE) : Nat := (Found.Pnp36.comp 6 2 b 15 20).length
def oB (b : PE) : Nat := 28 + lA b + lB b + lC b

def PrepS (b : PE) : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((loopP 1 DW0 DW1).map (shift 7) ++
  ((Found.Pnp71.unencP 13 2).map (shift 14) ++ ((Found.Pnp71.unencP 13 11).map (shift 21) ++
  ((Found.Pnp36.comp 6 2 b 3 20).map (shift 28) ++ ((Found.Pnp36.comp 6 2 b 14 20).map (shift (28 + lA b)) ++
  ((Found.Pnp36.comp 6 2 b 15 20).map (shift (28 + lA b + lB b)) ++
  (pushI K3 ++ (STR.map (shift (oB b + 3)) ++ ((loopP 5 DA0 DA1).map (shift (oB b + 32)) ++
  (pushI P12 ++ (pushI P17 ++ ((move 7 9).map (shift (oB b + 47)) ++ ((loopP 9 DX0 DX1).map (shift (oB b + 52)) ++
  ((move 8 10).map (shift (oB b + 59)) ++ ((loopP 10 DY0 DY1).map (shift (oB b + 64)) ++
  ((CMg 14 12 18).map (shift (oB b + 71)) ++ ((CMg 15 17 19).map (shift (oB b + 77)) ++
  (pushI TT ++ ((loopP 11 D0 D1).map (shift (oB b + 85)) ++ (pushI TT ++ ((loopP 19 D0 D1).map (shift (oB b + 94)) ++
  (pushI TT ++ ((loopP 18 D0 D1).map (shift (oB b + 103)) ++
  (pushI TT ++ (loopP 2 D0 D1).map (shift (oB b + 112))))))))))))))))))))))))))

def prB (W n K E : Nat) : Nat :=
  (4 * W + 2) + (W * (2 + 2) + 1) + (4 * n + 2) + 6 + E + E + E + 3 + (10 * K + 7) + (K * (2 + 2) + 1) + 4 + 4 +
    (3 * W + 1) + (W * (2 + 2) + 1) + (3 * W + 1) + (W * (2 + 2) + 1) + (4 * K + 2) + (4 * K + 2) + 2 +
    (1 * (2 + 2) + 1) + 2 + (K * (2 + 2) + 1) + 2 + (K * (2 + 2) + 1) + 2 + (n * (2 + 2) + 1)

theorem ne2 (i a c : Nat) (h1 : Nat.beq i a = false) (h2 : Nat.beq i c = false) :
    Nat.beq i a = false /\ Nat.beq i c = false /\ True := And.intro h1 (And.intro h2 True.intro)

theorem an2 (r a c : Nat) (h1 : Nat.beq a r = false) (h2 : Nat.beq c r = false) :
    Nat.beq a r = false /\ Nat.beq c r = false /\ True := And.intro h1 (And.intro h2 True.intro)

theorem prep_res (b : PE) (n : Nat) (w adv : List Bool) (b0 : Bool) (t : Nat)
    (ht : prB w.length n (pe b n + 1) (Found.Pnp36.ecost b n) <= t) :
    resRM (PrepS b) t (enc w (enc (tr n) (enc [b0] (enc [] adv)))) =
      some (enc (tr n) (enc (tk (pe b n + 1) (dbl w ++ (false :: false :: true :: true :: Found.Owf141.tk (pe b n + 1) adv)))
        (enc (tk (pe b n + 1) (dbl w ++ (false :: true :: true :: true :: Found.Owf141.tk (pe b n + 1) adv))) (enc [b0] [])))) := by
  let Kb := pe b n + 1
  let a' := Found.Owf141.tk Kb adv
  let L0 := dbl w ++ (false :: false :: true :: true :: a')
  let L1 := dbl w ++ (false :: true :: true :: true :: a')
  let prog := PrepS b
  let LA := lA b
  let LB := lB b
  let LC := lC b
  let B := oB b
  let E3 := enc ([] : List Bool) adv
  let E2 := enc [b0] E3
  let E1 := enc (tr n) E2
  let x0 := inpR (enc w E1)
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub prog 28 ((Found.Pnp36.comp 6 2 b 3 20).map (shift 28)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  rw [Found.Owf130.map_len (shift 28) (Found.Pnp36.comp 6 2 b 3 20)] at r4
  have s5 : Sub prog (28 + LA) ((Found.Pnp36.comp 6 2 b 14 20).map (shift (28 + LA))) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  rw [Found.Owf130.map_len (shift (28 + LA)) (Found.Pnp36.comp 6 2 b 14 20)] at r5
  have s6 : Sub prog (28 + LA + LB) ((Found.Pnp36.comp 6 2 b 15 20).map (shift (28 + LA + LB))) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  rw [Found.Owf130.map_len (shift (28 + LA + LB)) (Found.Pnp36.comp 6 2 b 15 20)] at r6
  have s7 : Sub prog B (pushI K3) := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 : Sub prog (B + 3) (STR.map (shift (B + 3))) := sub_app_l _ _ _ _ r7
  have r8 := sub_app_r _ _ _ _ r7
  have s9 : Sub prog (B + 32) ((loopP 5 DA0 DA1).map (shift (B + 32))) := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 : Sub prog (B + 39) (pushI P12) := sub_app_l _ _ _ _ r9
  have r10 := sub_app_r _ _ _ _ r9
  have s11 : Sub prog (B + 43) (pushI P17) := sub_app_l _ _ _ _ r10
  have r11 := sub_app_r _ _ _ _ r10
  have s12 : Sub prog (B + 47) ((move 7 9).map (shift (B + 47))) := sub_app_l _ _ _ _ r11
  have r12 := sub_app_r _ _ _ _ r11
  have s13 : Sub prog (B + 52) ((loopP 9 DX0 DX1).map (shift (B + 52))) := sub_app_l _ _ _ _ r12
  have r13 := sub_app_r _ _ _ _ r12
  have s14 : Sub prog (B + 59) ((move 8 10).map (shift (B + 59))) := sub_app_l _ _ _ _ r13
  have r14 := sub_app_r _ _ _ _ r13
  have s15 : Sub prog (B + 64) ((loopP 10 DY0 DY1).map (shift (B + 64))) := sub_app_l _ _ _ _ r14
  have r15 := sub_app_r _ _ _ _ r14
  have s16 : Sub prog (B + 71) ((CMg 14 12 18).map (shift (B + 71))) := sub_app_l _ _ _ _ r15
  have r16 := sub_app_r _ _ _ _ r15
  have s17 : Sub prog (B + 77) ((CMg 15 17 19).map (shift (B + 77))) := sub_app_l _ _ _ _ r16
  have r17 := sub_app_r _ _ _ _ r16
  have s18 : Sub prog (B + 83) (pushI TT) := sub_app_l _ _ _ _ r17
  have r18 := sub_app_r _ _ _ _ r17
  have s19 : Sub prog (B + 85) ((loopP 11 D0 D1).map (shift (B + 85))) := sub_app_l _ _ _ _ r18
  have r19 := sub_app_r _ _ _ _ r18
  have s20 : Sub prog (B + 92) (pushI TT) := sub_app_l _ _ _ _ r19
  have r20 := sub_app_r _ _ _ _ r19
  have s21 : Sub prog (B + 94) ((loopP 19 D0 D1).map (shift (B + 94))) := sub_app_l _ _ _ _ r20
  have r21 := sub_app_r _ _ _ _ r20
  have s22 : Sub prog (B + 101) (pushI TT) := sub_app_l _ _ _ _ r21
  have r22 := sub_app_r _ _ _ _ r21
  have s23 : Sub prog (B + 103) ((loopP 18 D0 D1).map (shift (B + 103))) := sub_app_l _ _ _ _ r22
  have r23 := sub_app_r _ _ _ _ r22
  have s24 : Sub prog (B + 110) (pushI TT) := sub_app_l _ _ _ _ r23
  have s25 : Sub prog (B + 112) ((loopP 2 D0 D1).map (shift (B + 112))) := sub_app_r _ _ _ _ r23
  have AN : forall r a c : Nat, Nat.beq a r = false -> Nat.beq c r = false ->
      Found.Owf133.AllNe r [(a, false), (c, false)] /\ Found.Owf133.AllNe r [(a, true), (c, true)] :=
    fun r a c h1 h2 => And.intro (an2 r a c h1 h2) (an2 r a c h1 h2)
  have AD : forall r : Nat, Nat.beq 16 r = false -> Found.Owf133.AllNe r D0 /\ Found.Owf133.AllNe r D1 :=
    fun r h => And.intro (an2 r 16 16 h h) (an2 r 16 16 h h)
  -- unpack w and copy it to 7 and 8
  have u1 := unR prog 0 1 (sub_frag _ _ _ s0) rfl w E1 x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 1 x0 w E1
  have z0 : ZeroB x0 [13] := fun i hi => inp_other _ i (an_cons i 13 [] hi).1
  have z1 : ZeroB U1 [1, 13, 13] := zb_frame2 x0 U1 1 13 [13] z0 (fun i a c => uo_o 13 1 i a c x0 _ _)
  have e1 : U1 1 = revApp w [] := (uo_X 13 1 x0 w _).trans (congrArg (revApp w) (inp_other _ 1 rfl))
  have l2 := loop_run prog 7 1 DW0 DW1 (lpAt_of prog 7 1 DW0 DW1 s1) (AN 1 7 8 rfl rfl).1 (AN 1 7 8 rfl rfl).2 (revApp w []) U1 e1
  let R2 := loopF 1 DW0 DW1 (revApp w []) U1
  have dv2 := dup_val 1 7 8 rfl rfl rfl (revApp w []) U1
  have r2_7 : R2 7 = w := dv2.1.trans ((congrArg (revApp (revApp w [])) (zb_at U1 _ z1 7 rfl)).trans (rev_rev w))
  have r2_8 : R2 8 = w := dv2.2.trans ((congrArg (revApp (revApp w [])) (zb_at U1 _ z1 8 rfl)).trans (rev_rev w))
  have k2 : forall i, Nat.beq i 1 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false -> R2 i = U1 i :=
    fun i a c d => loopF_other 1 DW0 DW1 i a (ne2 i 7 8 c d) (ne2 i 7 8 c d) _ U1
  have r2_1 : R2 1 = [] := loopF_r 1 DW0 DW1 (AN 1 7 8 rfl rfl).1 (AN 1 7 8 rfl rfl).2 _ U1 e1
  have z2 : ZeroB R2 [7, 8, 13] := zb_clear R2 1 _ (zb_sub R2 _ [1, 7, 8, 13] (zb_frame3 U1 R2 1 7 8 _ z1 k2) rfl) r2_1
  have r2_13 : R2 13 = E1 := (k2 13 rfl rfl rfl).trans (uo_S 13 1 rfl x0 w _)
  -- 1^n onto 2, [b0] onto 11
  have u3 := unR prog 14 2 (sub_frag _ _ _ s2) rfl (tr n) E2 R2 r2_13
  let U3 := Found.Pnp71.unOut 13 2 R2 (tr n) E2
  have z3 : ZeroB U3 [2, 13, 7, 8, 13] := zb_frame2 R2 U3 2 13 _ z2 (fun i a c => uo_o 13 2 i a c R2 _ _)
  have e3_2 : U3 2 = tr n :=
    (uo_X 13 2 R2 _ _).trans ((congrArg (revApp (tr n)) (zb_at R2 _ z2 2 rfl)).trans (revApp_tr n))
  have u4 := unR prog 21 11 (sub_frag _ _ _ s3) rfl [b0] E3 U3 (uo_S 13 2 rfl R2 _ _)
  let U4 := Found.Pnp71.unOut 13 11 U3 [b0] E3
  have z4 : ZeroB U4 [2, 7, 8, 11, 13] :=
    zb_sub U4 _ _ (zb_frame2 U3 U4 11 13 _ z3 (fun i a c => uo_o 13 11 i a c U3 _ _)) rfl
  have e4_11 : U4 11 = [b0] := (uo_X 13 11 U3 _ _).trans (congrArg (revApp [b0]) (zb_at U3 _ z3 11 rfl))
  have e4_13 : U4 13 = E3 := uo_S 13 11 rfl U3 _ _
  have k4 : forall i, Nat.beq i 11 = false -> Nat.beq i 13 = false -> Nat.beq i 2 = false -> U4 i = R2 i :=
    fun i a c d => (uo_o 13 11 i a c U3 _ _).trans (uo_o 13 2 i d c R2 _ _)
  have e4_2 : U4 2 = tr n := (uo_o 13 11 2 rfl rfl U3 _ _).trans e3_2
  have e4_7 : U4 7 = w := (k4 7 rfl rfl rfl).trans r2_7
  have e4_8 : U4 8 = w := (k4 8 rfl rfl rfl).trans r2_8
  -- three counters
  have pre4 : Found.Pnp36.Pre 6 2 n 20 U4 :=
    And.intro (zb_at U4 _ z4 6 rfl) (And.intro e4_2 (fun i hi => zb_at U4 _ z4 i (allNe_ge i hi _ rfl)))
  have c5 := Found.Pnp36.comp_run 6 2 prog n rfl b 3 20 28 U4 (sub_frag _ _ _ s4) pre4
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zb_at U4 _ z4 3 rfl, app_nil'] at c5
  let R5 := upd U4 3 (tr (pe b n))
  have z5 : ZeroB R5 [3, 2, 7, 8, 11, 13] := zb_frame1 U4 R5 3 _ z4 (fun i h => upd_other U4 3 i _ h)
  have pre5 : Found.Pnp36.Pre 6 2 n 20 R5 :=
    And.intro (zb_at R5 _ z5 6 rfl) (And.intro ((upd_other U4 3 2 _ rfl).trans e4_2)
      (fun i hi => zb_at R5 _ z5 i (allNe_ge i hi _ rfl)))
  have c6 := Found.Pnp36.comp_run 6 2 prog n rfl b 14 20 (28 + LA) R5 (sub_frag _ _ _ s5) pre5
    (Nat.le_add_right 15 5) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zb_at R5 _ z5 14 rfl, app_nil'] at c6
  let R6 := upd R5 14 (tr (pe b n))
  have z6 : ZeroB R6 [14, 3, 2, 7, 8, 11, 13] := zb_frame1 R5 R6 14 _ z5 (fun i h => upd_other R5 14 i _ h)
  have pre6 : Found.Pnp36.Pre 6 2 n 20 R6 :=
    And.intro (zb_at R6 _ z6 6 rfl) (And.intro ((upd_other R5 14 2 _ rfl).trans ((upd_other U4 3 2 _ rfl).trans e4_2))
      (fun i hi => zb_at R6 _ z6 i (allNe_ge i hi _ rfl)))
  have c7 := Found.Pnp36.comp_run 6 2 prog n rfl b 15 20 (28 + LA + LB) R6 (sub_frag _ _ _ s6) pre6
    (Nat.le_add_right 16 4) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zb_at R6 _ z6 15 rfl, app_nil'] at c7
  let R7 := upd R6 15 (tr (pe b n))
  have z7 : ZeroB R7 [15, 14, 3, 2, 7, 8, 11, 13] := zb_frame1 R6 R7 15 _ z6 (fun i h => upd_other R6 15 i _ h)
  have k7 : forall i, Nat.beq i 3 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> R7 i = U4 i :=
    fun i a c d => (upd_other R6 15 i _ d).trans ((upd_other R5 14 i _ c).trans (upd_other U4 3 i _ a))
  have p8 := pushes_run prog K3 B R7 s7
  let R8 := pushL K3 R7
  have k8 : forall i, Nat.beq i 3 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> R8 i = R7 i :=
    fun i a c d => pushL_notin K3 R7 i (And.intro a (And.intro c (And.intro d True.intro)))
  have r8_3 : R8 3 = tr Kb := (pushL_val 3 K3 R7).trans (congrArg (true :: ·)
    ((upd_other R6 15 3 _ rfl).trans ((upd_other R5 14 3 _ rfl).trans (upd_same U4 3 _))))
  have r8_14 : R8 14 = tr Kb := (pushL_val 14 K3 R7).trans (congrArg (true :: ·)
    ((upd_other R6 15 14 _ rfl).trans (upd_same R5 14 _)))
  have r8_15 : R8 15 = tr Kb := (pushL_val 15 K3 R7).trans (congrArg (true :: ·) (upd_same R6 15 _))
  have z8 : ZeroB R8 [15, 14, 3, 2, 7, 8, 11, 13] := zb_sub R8 _ _ (zb_frame3 R7 R8 3 14 15 _ z7 k8) rfl
  have r8_13 : R8 13 = enc [] adv := (k8 13 rfl rfl rfl).trans ((k7 13 rfl rfl rfl).trans e4_13)
  -- stream the first Kb bits of the advice
  obtain ⟨NS, Y, hY⟩ := c1_run prog (B + 3) (sub_frag _ _ _ s8) [] adv [] Kb R8 r8_13 r8_3 (zb_at R8 _ z8 4 rfl)
  have y5 : Y 5 = revApp a' [] := hY.2.2.1.trans (congrArg (revApp a') (zb_at R8 _ z8 5 rfl))
  have kY : forall i, Nat.beq i 13 = false -> Nat.beq i 3 = false -> Nat.beq i 5 = false -> Nat.beq i 4 = false ->
      Y i = R8 i := hY.2.2.2
  have zY : ZeroB Y [5, 13, 3, 4, 15, 14, 2, 7, 8, 11] := zb_sub Y _ _ (zb_frame4 R8 Y 13 3 5 4 _ z8 kY) rfl
  -- two copies of a'
  have l9 := loop_run prog (B + 32) 5 DA0 DA1 (lpAt_of prog _ 5 DA0 DA1 s9) (AN 5 12 17 rfl rfl).1 (AN 5 12 17 rfl rfl).2
    (revApp a' []) Y y5
  let R9 := loopF 5 DA0 DA1 (revApp a' []) Y
  have dv9 := dup_val 5 12 17 rfl rfl rfl (revApp a' []) Y
  have r9_12 : R9 12 = a' := dv9.1.trans ((congrArg (revApp (revApp a' [])) (zb_at Y _ zY 12 rfl)).trans (rev_rev a'))
  have r9_17 : R9 17 = a' := dv9.2.trans ((congrArg (revApp (revApp a' [])) (zb_at Y _ zY 17 rfl)).trans (rev_rev a'))
  have k9 : forall i, Nat.beq i 5 = false -> Nat.beq i 12 = false -> Nat.beq i 17 = false -> R9 i = Y i :=
    fun i a c d => loopF_other 5 DA0 DA1 i a (ne2 i 12 17 c d) (ne2 i 12 17 c d) _ Y
  have r9_5 : R9 5 = [] := loopF_r 5 DA0 DA1 (AN 5 12 17 rfl rfl).1 (AN 5 12 17 rfl rfl).2 _ Y y5
  have z9 : ZeroB R9 [12, 17, 13, 3, 4, 15, 14, 2, 7, 8, 11] :=
    zb_clear R9 5 _ (zb_sub R9 _ [5, 12, 17, 13, 3, 4, 15, 14, 2, 7, 8, 11] (zb_frame3 Y R9 5 12 17 _ zY k9) rfl) r9_5
  -- the marks false c true true
  have p10 := pushes_run prog P12 (B + 39) R9 s10
  let R10 := pushL P12 R9
  have k10 : forall i, Nat.beq i 12 = false -> R10 i = R9 i := fun i h =>
    pushL_notin P12 R9 i (And.intro h (And.intro h (And.intro h (And.intro h True.intro))))
  have r10_12 : R10 12 = false :: false :: true :: true :: a' :=
    (pushL_val 12 P12 R9).trans (congrArg (fun l => false :: false :: true :: true :: l) r9_12)
  have p11 := pushes_run prog P17 (B + 43) R10 s11
  let R11 := pushL P17 R10
  have k11 : forall i, Nat.beq i 17 = false -> R11 i = R10 i := fun i h =>
    pushL_notin P17 R10 i (And.intro h (And.intro h (And.intro h (And.intro h True.intro))))
  have r11_17 : R11 17 = false :: true :: true :: true :: a' :=
    (pushL_val 17 P17 R10).trans (congrArg (fun l => false :: true :: true :: true :: l) ((k10 17 rfl).trans r9_17))
  have r11_12 : R11 12 = false :: false :: true :: true :: a' := (k11 12 rfl).trans r10_12
  have z11 : ZeroB R11 [12, 17, 13, 3, 4, 15, 14, 2, 7, 8, 11] :=
    zb_sub R11 _ _ (zb_frame1 R10 R11 17 _ (zb_frame1 R9 R10 12 _ z9 k10) k11) rfl
  have kA : forall i, Nat.beq i 17 = false -> Nat.beq i 12 = false -> Nat.beq i 5 = false -> Nat.beq i 13 = false ->
      Nat.beq i 3 = false -> Nat.beq i 4 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> R11 i = U4 i :=
    fun i a17 a12 a5 a13 a3 a4 a14 a15 => (k11 i a17).trans ((k10 i a12).trans ((k9 i a5 a12 a17).trans
      ((kY i a13 a3 a5 a4).trans ((k8 i a3 a14 a15).trans (k7 i a3 a14 a15)))))
  -- dbl w onto 12 and onto 17
  obtain ⟨M12, hM12⟩ := mvR prog (B + 47) 7 9 (sub_frag _ _ _ s12) rfl w R11
    ((kA 7 rfl rfl rfl rfl rfl rfl rfl rfl).trans e4_7) (zb_at R11 _ z11 9 rfl)
  have l13 := loop_run prog (B + 52) 9 DX0 DX1 (lpAt_of prog _ 9 DX0 DX1 s13) (an2 9 12 12 rfl rfl) (an2 9 12 12 rfl rfl)
    (revApp w []) M12 hM12.2.1
  let R13 := loopF 9 DX0 DX1 (revApp w []) M12
  have k13 : forall i, Nat.beq i 9 = false -> Nat.beq i 12 = false -> R13 i = M12 i :=
    fun i a c => loopF_other 9 DX0 DX1 i a (ne2 i 12 12 c c) (ne2 i 12 12 c c) _ M12
  have r13_12 : R13 12 = L0 := by
    show loopF 9 [(12, false), (12, false)] [(12, true), (12, false)] (revApp w []) M12 12 = _
    rw [dbl_val 9 12 rfl, revDbl_eq, (hM12.2.2.2 12 rfl rfl).trans r11_12]
  have kB : forall i, Nat.beq i 7 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> R13 i = R11 i :=
    fun i a c d => (k13 i c d).trans (hM12.2.2.2 i a c)
  obtain ⟨M14, hM14⟩ := mvR prog (B + 59) 8 10 (sub_frag _ _ _ s14) rfl w R13
    ((kB 8 rfl rfl rfl).trans ((kA 8 rfl rfl rfl rfl rfl rfl rfl rfl).trans e4_8))
    ((kB 10 rfl rfl rfl).trans (zb_at R11 _ z11 10 rfl))
  have l15 := loop_run prog (B + 64) 10 DY0 DY1 (lpAt_of prog _ 10 DY0 DY1 s15) (an2 10 17 17 rfl rfl) (an2 10 17 17 rfl rfl)
    (revApp w []) M14 hM14.2.1
  let R15 := loopF 10 DY0 DY1 (revApp w []) M14
  have k15 : forall i, Nat.beq i 10 = false -> Nat.beq i 17 = false -> R15 i = M14 i :=
    fun i a c => loopF_other 10 DY0 DY1 i a (ne2 i 17 17 c c) (ne2 i 17 17 c c) _ M14
  have r15_17 : R15 17 = L1 := by
    show loopF 10 [(17, false), (17, false)] [(17, true), (17, false)] (revApp w []) M14 17 = _
    rw [dbl_val 10 17 rfl, revDbl_eq, (hM14.2.2.2 17 rfl rfl).trans ((kB 17 rfl rfl rfl).trans r11_17)]
  have kC : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false ->
      Nat.beq i 12 = false -> Nat.beq i 17 = false -> R15 i = R11 i :=
    fun i a7 a8 a9 a10 a12 a17 => (k15 i a10 a17).trans ((hM14.2.2.2 i a8 a10).trans (kB i a7 a9 a12))
  have r15_12 : R15 12 = L0 := (k15 12 rfl rfl).trans ((hM14.2.2.2 12 rfl rfl).trans r13_12)
  have kA8 : forall i, Nat.beq i 17 = false -> Nat.beq i 12 = false -> Nat.beq i 5 = false -> Nat.beq i 13 = false ->
      Nat.beq i 3 = false -> Nat.beq i 4 = false -> R11 i = R8 i :=
    fun i a17 a12 a5 a13 a3 a4 => (k11 i a17).trans ((k10 i a12).trans ((k9 i a5 a12 a17).trans (kY i a13 a3 a5 a4)))
  have r15_14 : R15 14 = tr Kb := (kC 14 rfl rfl rfl rfl rfl rfl).trans ((kA8 14 rfl rfl rfl rfl rfl rfl).trans r8_14)
  have r15_15 : R15 15 = tr Kb := (kC 15 rfl rfl rfl rfl rfl rfl).trans ((kA8 15 rfl rfl rfl rfl rfl rfl).trans r8_15)
  have r15_18 : R15 18 = [] := (kC 18 rfl rfl rfl rfl rfl rfl).trans (zb_at R11 _ z11 18 rfl)
  have r15_19 : R15 19 = [] := (kC 19 rfl rfl rfl rfl rfl rfl).trans (zb_at R11 _ z11 19 rfl)
  have r15_16 : R15 16 = [] := (kC 16 rfl rfl rfl rfl rfl rfl).trans (zb_at R11 _ z11 16 rfl)
  have r15_11 : R15 11 = [b0] := (kC 11 rfl rfl rfl rfl rfl rfl).trans ((kA 11 rfl rfl rfl rfl rfl rfl rfl rfl).trans e4_11)
  have r15_2 : R15 2 = tr n := (kC 2 rfl rfl rfl rfl rfl rfl).trans ((kA 2 rfl rfl rfl rfl rfl rfl rfl rfl).trans e4_2)
  -- the first Kb bits of L0 and L1
  obtain ⟨N16, R16, h16⟩ := cmg_run prog (B + 71) 14 12 18 (sub_frag _ _ _ s16) rfl rfl rfl Kb L0 R15 r15_14 r15_12
  have k16 : forall i, Nat.beq i 14 = false -> Nat.beq i 12 = false -> Nat.beq i 18 = false -> R16 i = R15 i :=
    h16.2.2.2.2
  obtain ⟨N17, R17, h17⟩ := cmg_run prog (B + 77) 15 17 19 (sub_frag _ _ _ s17) rfl rfl rfl Kb L1 R16
    ((k16 15 rfl rfl rfl).trans r15_15) ((k16 17 rfl rfl rfl).trans r15_17)
  have k17 : forall i, Nat.beq i 15 = false -> Nat.beq i 17 = false -> Nat.beq i 19 = false -> R17 i = R16 i :=
    h17.2.2.2.2
  have q18 : R17 18 = revApp (tk Kb L0) [] :=
    (k17 18 rfl rfl rfl).trans (h16.2.2.1.trans (congrArg (revApp (tk Kb L0)) r15_18))
  have q19 : R17 19 = revApp (tk Kb L1) [] :=
    h17.2.2.1.trans (congrArg (revApp (tk Kb L1)) ((k16 19 rfl rfl rfl).trans r15_19))
  have q16 : R17 16 = [] := (k17 16 rfl rfl rfl).trans ((k16 16 rfl rfl rfl).trans r15_16)
  have q11 : R17 11 = [b0] := (k17 11 rfl rfl rfl).trans ((k16 11 rfl rfl rfl).trans r15_11)
  have q2 : R17 2 = tr n := (k17 2 rfl rfl rfl).trans ((k16 2 rfl rfl rfl).trans r15_2)
  -- the output
  have nd : forall i, Nat.beq i 16 = false -> Found.Owf133.NotIn i D0 /\ Found.Owf133.NotIn i D1 :=
    fun i h => And.intro (ne2 i 16 16 h h) (ne2 i 16 16 h h)
  have p18 := pushes_run prog TT (B + 83) R17 s18
  let R18 := pushL TT R17
  have l19 := loop_run prog (B + 85) 11 D0 D1 (lpAt_of prog _ 11 D0 D1 s19) (AD 11 rfl).1 (AD 11 rfl).2 [b0] R18
    ((tt_other R17 11 rfl).trans q11)
  let R19 := loopF 11 D0 D1 [b0] R18
  have g19 : R19 16 = enc [b0] [] := by
    show loopF 11 D0 D1 [b0] R18 16 = _
    rw [dbl16 11 rfl]
    refine (revDbl_eq [b0] (R18 16)).trans ?_
    show dbl [b0] ++ pushL TT R17 16 = _
    rw [tt_val, q16]
    rfl
  have p20 := pushes_run prog TT (B + 92) R19 s20
  let R20 := pushL TT R19
  have w19 : R20 19 = revApp (tk Kb L1) [] := (tt_other R19 19 rfl).trans
    ((loopF_other 11 D0 D1 19 rfl (nd 19 rfl).1 (nd 19 rfl).2 _ R18).trans ((tt_other R17 19 rfl).trans q19))
  have l21 := loop_run prog (B + 94) 19 D0 D1 (lpAt_of prog _ 19 D0 D1 s21) (AD 19 rfl).1 (AD 19 rfl).2
    (revApp (tk Kb L1) []) R20 w19
  let R21 := loopF 19 D0 D1 (revApp (tk Kb L1) []) R20
  have g21 : R21 16 = enc (tk Kb L1) (enc [b0] []) := by
    show loopF 19 D0 D1 (revApp (tk Kb L1) []) R20 16 = _
    rw [dbl16 19 rfl, revDbl_eq]
    show dbl _ ++ pushL TT R19 16 = _
    rw [tt_val, g19]
    rfl
  have p22 := pushes_run prog TT (B + 101) R21 s22
  let R22 := pushL TT R21
  have w18 : R22 18 = revApp (tk Kb L0) [] := (tt_other R21 18 rfl).trans
    ((loopF_other 19 D0 D1 18 rfl (nd 18 rfl).1 (nd 18 rfl).2 _ R20).trans ((tt_other R19 18 rfl).trans
    ((loopF_other 11 D0 D1 18 rfl (nd 18 rfl).1 (nd 18 rfl).2 _ R18).trans ((tt_other R17 18 rfl).trans q18))))
  have l23 := loop_run prog (B + 103) 18 D0 D1 (lpAt_of prog _ 18 D0 D1 s23) (AD 18 rfl).1 (AD 18 rfl).2
    (revApp (tk Kb L0) []) R22 w18
  let R23 := loopF 18 D0 D1 (revApp (tk Kb L0) []) R22
  have g23 : R23 16 = enc (tk Kb L0) (enc (tk Kb L1) (enc [b0] [])) := by
    show loopF 18 D0 D1 (revApp (tk Kb L0) []) R22 16 = _
    rw [dbl16 18 rfl, revDbl_eq]
    show dbl _ ++ pushL TT R21 16 = _
    rw [tt_val, g21]
    rfl
  have p24 := pushes_run prog TT (B + 110) R23 s24
  let R24 := pushL TT R23
  have w2 : R24 2 = tr n := (tt_other R23 2 rfl).trans
    ((loopF_other 18 D0 D1 2 rfl (nd 2 rfl).1 (nd 2 rfl).2 _ R22).trans ((tt_other R21 2 rfl).trans
    ((loopF_other 19 D0 D1 2 rfl (nd 2 rfl).1 (nd 2 rfl).2 _ R20).trans ((tt_other R19 2 rfl).trans
    ((loopF_other 11 D0 D1 2 rfl (nd 2 rfl).1 (nd 2 rfl).2 _ R18).trans ((tt_other R17 2 rfl).trans q2))))))
  have l25 := loop_run prog (B + 112) 2 D0 D1 (lpAt_of prog _ 2 D0 D1 s25) (AD 2 rfl).1 (AD 2 rfl).2 (tr n) R24 w2
  have g25 : loopF 2 D0 D1 (tr n) R24 16 = enc (tr n) (enc (tk Kb L0) (enc (tk Kb L1) (enc [b0] []))) := by
    rw [dbl16 2 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT R23 16 = _
    rw [tt_val, g23]
    rfl
  have all := runs_seq prog _ _ 0 (B + 112) (B + 119) _ R24 _
    (runs_seq prog _ _ 0 (B + 110) (B + 112) _ R23 R24
    (runs_seq prog _ _ 0 (B + 103) (B + 110) _ R22 R23
    (runs_seq prog _ _ 0 (B + 101) (B + 103) _ R21 R22
    (runs_seq prog _ _ 0 (B + 94) (B + 101) _ R20 R21
    (runs_seq prog _ _ 0 (B + 92) (B + 94) _ R19 R20
    (runs_seq prog _ _ 0 (B + 85) (B + 92) _ R18 R19
    (runs_seq prog _ _ 0 (B + 83) (B + 85) _ R17 R18
    (runs_seq prog _ _ 0 (B + 77) (B + 83) _ R16 R17
    (runs_seq prog _ _ 0 (B + 71) (B + 77) _ R15 R16
    (runs_seq prog _ _ 0 (B + 64) (B + 71) _ M14 R15
    (runs_seq prog _ _ 0 (B + 59) (B + 64) _ R13 M14
    (runs_seq prog _ _ 0 (B + 52) (B + 59) _ M12 R13
    (runs_seq prog _ _ 0 (B + 47) (B + 52) _ R11 M12
    (runs_seq prog _ _ 0 (B + 43) (B + 47) _ R10 R11
    (runs_seq prog _ _ 0 (B + 39) (B + 43) _ R9 R10
    (runs_seq prog _ _ 0 (B + 32) (B + 39) _ Y R9
    (runs_seq prog _ _ 0 (B + 3) (B + 32) _ R8 Y
    (runs_seq prog _ _ 0 B (B + 3) _ R7 R8
    (runs_seq prog _ _ 0 (28 + LA + LB) B _ R6 R7
    (runs_seq prog _ _ 0 (28 + LA) (28 + LA + LB) _ R5 R6
    (runs_seq prog _ _ 0 28 (28 + LA) _ U4 R5
    (runs_seq prog _ _ 0 21 28 _ U3 U4
    (runs_seq prog _ _ 0 14 21 _ R2 U3
    (runs_seq prog _ _ 0 7 14 x0 U1 R2 u1 l2) u3) u4) c5) c6) c7) p8) hY.2.1) l9) p10) p11) hM12.1) l13) hM14.1) l15)
      h16.2.1) h17.2.1) p18) l19) p20) l21) p22) l23) p24) l25
  have elen : B + 119 = prog.length := by
    show B + 119 = (List.map (shift 0) (Found.Pnp71.unencP 13 1) ++ _).length
    rw [Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
      Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
      Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
      Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
      Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len]
    show 28 + LA + LB + LC + 119 = 7 + (7 + (7 + (7 + (LA + (LB + (LC + (3 + (29 + (7 + (4 + (4 + (5 + (7 + (5 + (7 +
      (6 + (6 + (2 + (7 + (2 + (7 + (2 + (7 + (2 + 7))))))))))))))))))))))))
    generalize LA = a
    generalize LB = c
    generalize LC = d
    lib_nat
  rw [elen] at all
  show resRM prog t (enc w E1) = _
  rw [res_of_runs prog _ t _ _ all ?_, g25]
  refine Nat.le_trans ?_ ht
  have cw : forall (a0 a1 : List (Nat × Bool)), a0.length <= 2 -> a1.length <= 2 ->
      costL a0 a1 (revApp w []) <= w.length * (2 + 2) + 1 := fun a0 a1 h0 h1 => by
    have a := cost_le a0 a1 2 h0 h1 (revApp w [])
    rw [len_revApp_nil] at a
    exact a
  have cK : forall l : List Bool, l.length <= Kb -> costL D0 D1 (revApp l []) <= Kb * (2 + 2) + 1 := fun l hl => by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp l [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  have b9 : costL DA0 DA1 (revApp a' []) <= Kb * (2 + 2) + 1 := by
    have a := cost_le DA0 DA1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp a' [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Found.Owf143.tk_len Kb adv)) 1)
  have b3 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [tr_len])
  have b25 : costL D0 D1 (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have A2 := Nat.add_le_add (Nat.le_refl (4 * w.length + 2)) (cw DW0 DW1 (Nat.le_refl 2) (Nat.le_refl 2))
  have A3 := Nat.add_le_add A2 b3
  have A4 := Nat.add_le_add A3 (Nat.le_refl 6)
  have A5 := Nat.add_le_add A4 (Nat.le_refl (Found.Pnp36.ecost b n))
  have A6 := Nat.add_le_add A5 (Nat.le_refl (Found.Pnp36.ecost b n))
  have A7 := Nat.add_le_add A6 (Nat.le_refl (Found.Pnp36.ecost b n))
  have A8 := Nat.add_le_add A7 (Nat.le_refl 3)
  have A9 := Nat.add_le_add A8 hY.1
  have A10 := Nat.add_le_add A9 b9
  have A11 := Nat.add_le_add A10 (Nat.le_refl 4)
  have A12 := Nat.add_le_add A11 (Nat.le_refl 4)
  have A13 := Nat.add_le_add A12 (Nat.le_refl (3 * w.length + 1))
  have A14 := Nat.add_le_add A13 (cw DX0 DX1 (Nat.le_refl 2) (Nat.le_refl 2))
  have A15 := Nat.add_le_add A14 (Nat.le_refl (3 * w.length + 1))
  have A16 := Nat.add_le_add A15 (cw DY0 DY1 (Nat.le_refl 2) (Nat.le_refl 2))
  have A17 := Nat.add_le_add A16 h16.1
  have A18 := Nat.add_le_add A17 h17.1
  have A19 := Nat.add_le_add A18 (Nat.le_refl 2)
  have A20 := Nat.add_le_add A19 (cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) [b0])
  have A21 := Nat.add_le_add A20 (Nat.le_refl 2)
  have A22 := Nat.add_le_add A21 (cK (tk Kb L1) (otk_len Kb L1))
  have A23 := Nat.add_le_add A22 (Nat.le_refl 2)
  have A24 := Nat.add_le_add A23 (cK (tk Kb L0) (otk_len Kb L0))
  have A25 := Nat.add_le_add A24 (Nat.le_refl 2)
  exact Nat.add_le_add A25 b25

end Found.Owf166

#print axioms Found.Owf166.zb_frame4
#print axioms Found.Owf166.tk_zero
#print axioms Found.Owf166.tk_le_tk
#print axioms Found.Owf166.tk_app_tk
#print axioms Found.Owf166.otk_len
#print axioms Found.Owf166.pfx_eq
#print axioms Found.Owf166.lb_eq
#print axioms Found.Owf166.ne2
#print axioms Found.Owf166.an2
#print axioms Found.Owf166.prep_res
