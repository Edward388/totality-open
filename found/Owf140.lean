/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 140. found/Owf140 -- the copy law in the register model (T332L, the
  rearrangement laws, 2).

    * CopyR: one stage mapping enc w (enc p (enc q (enc (1^n) a))) to
      enc (enc (p ++ (w ++ q)) a) (1^n) (copyR_res);
    * CopyLawB: the bounded copy law (advice encPQn n p q a carries 1^n; |p|, |q|, |w|, |a|
      <= pe c n; D1 at budget pe b1 n equals D at budget pe b n);
    * copy_law_rmf: CopyLawB holds in RMF (by Owf139.pre_acc).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf139

namespace Found.Owf140

open Found.Pnp3 (OM PE pe pe_mono)
open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (frun RMF rev_rev revApp_len res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (regs_of)
open Found.Owf133 (pushI pushL loopF costL revDbl)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other revApp_tr)

/-! ## List facts -/

theorem app_assoc' : forall (x y z : List Bool), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | b :: x, y, z => congrArg (b :: ·) (app_assoc' x y z)

theorem dbl_app : forall (x y : List Bool), dbl (x ++ y) = dbl x ++ dbl y
  | [], _ => rfl
  | b :: x, y => congrArg (fun l => false :: b :: l) (dbl_app x y)

theorem lenB_app : forall (x y : List Bool), (x ++ y).length = x.length + y.length
  | [], y => (Nat.zero_add _).symm
  | _ :: x, y => by
    show (x ++ y).length + 1 = x.length + 1 + y.length
    rw [lenB_app x y, Nat.add_assoc, Nat.add_comm y.length 1, ← Nat.add_assoc]

theorem dbl_len : forall x : List Bool, (dbl x).length = x.length + x.length
  | [] => rfl
  | _ :: x => by
    show (dbl x).length + 1 + 1 = x.length + 1 + (x.length + 1)
    rw [dbl_len x]
    generalize x.length = k
    lib_nat

theorem enc_len (x y : List Bool) : (enc x y).length = x.length + x.length + 2 + y.length := by
  show (dbl x ++ true :: true :: y).length = _
  rw [lenB_app, dbl_len]
  show x.length + x.length + (y.length + 1 + 1) = _
  generalize x.length = k
  generalize y.length = m
  lib_nat

/-! ## unOut facts -/

theorem uo_X (S X : Nat) (r : Nat -> List Bool) (x w : List Bool) :
    Found.Pnp71.unOut S X r x w X = revApp x (r X) := upd_same _ X _

theorem uo_S (S X : Nat) (h : Nat.beq S X = false) (r : Nat -> List Bool) (x w : List Bool) :
    Found.Pnp71.unOut S X r x w S = w := (upd_other _ X S _ h).trans (upd_same _ S _)

theorem uo_o (S X i : Nat) (h1 : Nat.beq i X = false) (h2 : Nat.beq i S = false) (r : Nat -> List Bool) (x w : List Bool) :
    Found.Pnp71.unOut S X r x w i = r i := (upd_other _ X i _ h1).trans (upd_other _ S i _ h2)

/-! ## The stage -/

def E0 : List (Nat × Bool) := [(13, false), (13, false)]
def E1 : List (Nat × Bool) := [(13, true), (13, false)]
def T13 : List (Nat × Bool) := [(13, true), (13, true)]

def CopyR : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
  ((Found.Pnp71.unencP 13 3).map (shift 14) ++ ((Found.Pnp71.unencP 13 4).map (shift 21) ++
  (pushI T13 ++ ((loopP 3 E0 E1).map (shift 30) ++ ((loopP 1 E0 E1).map (shift 37) ++
  ((loopP 2 E0 E1).map (shift 44) ++ ((Found.Pnp20.move 13 5).map (shift 51) ++
  ((Found.Pnp20.move 4 16).map (shift 56) ++ (pushI TT ++ (loopP 5 D0 D1).map (shift 63)))))))))))

def copyRB (W P Q N Y : Nat) : Nat :=
  (4 * W + 2) + (4 * P + 2) + (4 * Q + 2) + (4 * N + 2) + 2 + (Q * (2 + 2) + 1) + (W * (2 + 2) + 1) +
    (P * (2 + 2) + 1) + (3 * Y + 1) + (3 * N + 1) + 2 + (Y * (2 + 2) + 1)

theorem dbl13 (r : Nat) (h : Nat.beq 13 r = false) (l : List Bool) (x : Nat -> List Bool) :
    loopF r E0 E1 l x 13 = revDbl l (x 13) := Found.Owf133.dbl_val r 13 h l x

theorem lo13 (r i : Nat) (h1 : Nat.beq i r = false) (h2 : Nat.beq i 13 = false) (l : List Bool) (x : Nat -> List Bool) :
    loopF r E0 E1 l x i = x i :=
  Found.Owf133.loopF_other r E0 E1 i h1 (And.intro h2 (And.intro h2 True.intro)) (And.intro h2 (And.intro h2 True.intro)) l x

theorem t13_val (x : Nat -> List Bool) : pushL T13 x 13 = true :: true :: x 13 := by
  show upd (upd x 13 (true :: x 13)) 13 (true :: upd x 13 (true :: x 13) 13) 13 = _
  rw [upd_same, upd_same]

theorem t13_other (x : Nat -> List Bool) (i : Nat) (h : Nat.beq i 13 = false) : pushL T13 x i = x i :=
  Found.Owf133.pushL_notin T13 x i (And.intro h (And.intro h True.intro))

theorem copyR_res (n : Nat) (p q a w : List Bool) (t : Nat)
    (ht : copyRB w.length p.length q.length n (enc (p ++ (w ++ q)) a).length <= t) :
    resRM CopyR t (enc w (enc p (enc q (enc (tr n) a)))) = some (enc (enc (p ++ (w ++ q)) a) (tr n)) := by
  let x0 := inpR (enc w (enc p (enc q (enc (tr n) a))))
  let Y := enc (p ++ (w ++ q)) a
  have h0 : Sub CopyR 0 CopyR := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 := sub_app_l _ _ _ _ r7
  have r8 := sub_app_r _ _ _ _ r7
  have s9 := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 := sub_app_l _ _ _ _ r9
  have s11 := sub_app_r _ _ _ _ r9
  -- four UNENCs
  have u1 := Found.Pnp71.unenc_run CopyR 0 13 1 (Found.Pnp71.unAt_of_frag CopyR 0 13 1 (sub_frag _ _ _ s0)) rfl _ w x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 1 x0 w (enc p (enc q (enc (tr n) a)))
  have u2 := Found.Pnp71.unenc_run CopyR 7 13 2 (Found.Pnp71.unAt_of_frag CopyR 7 13 2 (sub_frag _ _ _ s1)) rfl _ p U1
    (uo_S 13 1 rfl x0 w _)
  let U2 := Found.Pnp71.unOut 13 2 U1 p (enc q (enc (tr n) a))
  have u3 := Found.Pnp71.unenc_run CopyR 14 13 3 (Found.Pnp71.unAt_of_frag CopyR 14 13 3 (sub_frag _ _ _ s2)) rfl _ q U2
    (uo_S 13 2 rfl U1 p _)
  let U3 := Found.Pnp71.unOut 13 3 U2 q (enc (tr n) a)
  have u4 := Found.Pnp71.unenc_run CopyR 21 13 4 (Found.Pnp71.unAt_of_frag CopyR 21 13 4 (sub_frag _ _ _ s3)) rfl _ (tr n) U3
    (uo_S 13 3 rfl U2 q _)
  let U4 := Found.Pnp71.unOut 13 4 U3 (tr n) a
  have v13 : U4 13 = a := uo_S 13 4 rfl U3 (tr n) a
  have v4 : U4 4 = tr n := (uo_X 13 4 U3 (tr n) a).trans (by
    have e : U3 4 = [] := (uo_o 13 3 4 rfl rfl U2 q _).trans ((uo_o 13 2 4 rfl rfl U1 p _).trans
      ((uo_o 13 1 4 rfl rfl x0 w _).trans (inp_other _ 4 rfl)))
    rw [e]
    exact revApp_tr n)
  have v3 : U4 3 = revApp q [] := (uo_o 13 4 3 rfl rfl U3 (tr n) a).trans (uo_X 13 3 U2 q _)
  have v2 : U4 2 = revApp p [] := (uo_o 13 4 2 rfl rfl U3 (tr n) a).trans ((uo_o 13 3 2 rfl rfl U2 q _).trans (uo_X 13 2 U1 p _))
  have v1 : U4 1 = revApp w [] := (uo_o 13 4 1 rfl rfl U3 (tr n) a).trans ((uo_o 13 3 1 rfl rfl U2 q _).trans
    ((uo_o 13 2 1 rfl rfl U1 p _).trans (uo_X 13 1 x0 w _)))
  have vO : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 13 = false -> U4 i = [] := fun i h1 h2 h3 h4 h13 =>
    (uo_o 13 4 i h4 h13 U3 (tr n) a).trans ((uo_o 13 3 i h3 h13 U2 q _).trans ((uo_o 13 2 i h2 h13 U1 p _).trans
      ((uo_o 13 1 i h1 h13 x0 w _).trans (inp_other _ i h13))))
  -- push 1 1 on 13
  have p5 : Runs CopyR 2 28 U4 30 (pushL T13 U4) := Found.Owf133.pushes_run CopyR T13 28 U4 s4
  let R5 := pushL T13 U4
  -- DBL 3, 1, 2 into 13
  have l6 : Runs CopyR (costL E0 E1 (revApp q [])) 30 R5 37 (loopF 3 E0 E1 (revApp q []) R5) :=
    Found.Owf133.loop_run CopyR 30 3 E0 E1 (lpAt_of CopyR 30 3 E0 E1 s5)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R5
      ((t13_other U4 3 rfl).trans v3)
  let R6 := loopF 3 E0 E1 (revApp q []) R5
  have l7 : Runs CopyR (costL E0 E1 (revApp w [])) 37 R6 44 (loopF 1 E0 E1 (revApp w []) R6) :=
    Found.Owf133.loop_run CopyR 37 1 E0 E1 (lpAt_of CopyR 37 1 E0 E1 s6)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R6
      ((lo13 3 1 rfl rfl _ R5).trans ((t13_other U4 1 rfl).trans v1))
  let R7 := loopF 1 E0 E1 (revApp w []) R6
  have l8 : Runs CopyR (costL E0 E1 (revApp p [])) 44 R7 51 (loopF 2 E0 E1 (revApp p []) R7) :=
    Found.Owf133.loop_run CopyR 44 2 E0 E1 (lpAt_of CopyR 44 2 E0 E1 s7)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R7
      ((lo13 1 2 rfl rfl _ R6).trans ((lo13 3 2 rfl rfl _ R5).trans ((t13_other U4 2 rfl).trans v2)))
  let R8 := loopF 2 E0 E1 (revApp p []) R7
  have w13 : R8 13 = Y := by
    show loopF 2 E0 E1 (revApp p []) R7 13 = _
    rw [dbl13 2 rfl, Found.Owf133.revDbl_eq]
    show dbl p ++ loopF 1 E0 E1 (revApp w []) R6 13 = _
    rw [dbl13 1 rfl, Found.Owf133.revDbl_eq]
    show dbl p ++ (dbl w ++ loopF 3 E0 E1 (revApp q []) R5 13) = _
    have r513 : R5 13 = true :: true :: a := by
      show pushL T13 U4 13 = _
      rw [t13_val, v13]
    rw [dbl13 3 rfl, Found.Owf133.revDbl_eq, r513]
    show _ = dbl (p ++ (w ++ q)) ++ true :: true :: a
    rw [dbl_app, dbl_app, app_assoc', app_assoc']
  have w4 : R8 4 = tr n :=
    (lo13 2 4 rfl rfl _ R7).trans ((lo13 1 4 rfl rfl _ R6).trans ((lo13 3 4 rfl rfl _ R5).trans ((t13_other U4 4 rfl).trans v4)))
  have wO : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 13 = false -> R8 i = [] := fun i h1 h2 h3 h4 h13 =>
    (lo13 2 i h2 h13 _ R7).trans ((lo13 1 i h1 h13 _ R6).trans ((lo13 3 i h3 h13 _ R5).trans
      ((t13_other U4 i h13).trans (vO i h1 h2 h3 h4 h13))))
  -- MOVE 13 5
  have m9 := frag_move_run CopyR 51 13 5 (sub_frag _ _ _ s8) rfl Y [] R8 w13 (wO 5 rfl rfl rfl rfl rfl)
  let R9 := fun i => (run CopyR (3 * Y.length + 1) (Cfg.mk 51 R8)).regs i
  have q9 : Runs CopyR (3 * Y.length + 1) 51 R8 56 R9 := regs_of CopyR _ _ _ R8 m9.1
  have x5 : R9 5 = revApp Y [] := m9.2.2.1
  have x4 : R9 4 = tr n := (m9.2.2.2 4 rfl rfl).trans w4
  have x16 : R9 16 = [] := (m9.2.2.2 16 rfl rfl).trans (wO 16 rfl rfl rfl rfl rfl)
  -- MOVE 4 16
  have m10 := frag_move_run CopyR 56 4 16 (sub_frag _ _ _ s9) rfl (tr n) [] R9 x4 x16
  let R10 := fun i => (run CopyR (3 * (tr n).length + 1) (Cfg.mk 56 R9)).regs i
  have q10 : Runs CopyR (3 * (tr n).length + 1) 56 R9 61 R10 := regs_of CopyR _ _ _ R9 m10.1
  have y16 : R10 16 = tr n := m10.2.2.1.trans (revApp_tr n)
  have y5 : R10 5 = revApp Y [] := (m10.2.2.2 5 rfl rfl).trans x5
  -- push 1 1 on 16
  have p11 : Runs CopyR 2 61 R10 63 (pushL TT R10) := Found.Owf133.pushes_run CopyR TT 61 R10 s10
  let R11 := pushL TT R10
  -- DBL 5 16
  have l12 : Runs CopyR (costL D0 D1 (revApp Y [])) 63 R11 70 (loopF 5 D0 D1 (revApp Y []) R11) :=
    Found.Owf133.loop_run CopyR 63 5 D0 D1 (lpAt_of CopyR 63 5 D0 D1 s11)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R11
      ((tt_other R10 5 rfl).trans y5)
  have z16 : loopF 5 D0 D1 (revApp Y []) R11 16 = enc Y (tr n) := by
    rw [dbl16 5 rfl, Found.Owf133.revDbl_eq]
    show dbl Y ++ pushL TT R10 16 = _
    rw [tt_val, y16]
    rfl
  have all := runs_seq CopyR _ _ 0 63 70 _ R11 _
    (runs_seq CopyR _ _ 0 61 63 _ R10 R11
      (runs_seq CopyR _ _ 0 56 61 _ R9 R10
        (runs_seq CopyR _ _ 0 51 56 _ R8 R9
          (runs_seq CopyR _ _ 0 44 51 _ R7 R8
            (runs_seq CopyR _ _ 0 37 44 _ R6 R7
              (runs_seq CopyR _ _ 0 30 37 _ R5 R6
                (runs_seq CopyR _ _ 0 28 30 _ U4 R5
                  (runs_seq CopyR _ _ 0 21 28 _ U3 U4
                    (runs_seq CopyR _ _ 0 14 21 _ U2 U3
                      (runs_seq CopyR _ _ 0 7 14 x0 U1 U2 u1 u2) u3) u4) p5) l6) l7) l8) q9) q10) p11) l12
  rw [res_of_runs CopyR _ t _ _ all ?_, z16]
  refine Nat.le_trans ?_ ht
  have k1 := Found.Owf133.cost_le E0 E1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp q [])
  have k2 := Found.Owf133.cost_le E0 E1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp w [])
  have k3 := Found.Owf133.cost_le E0 E1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp p [])
  have k4 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp Y [])
  rw [revApp_len] at k1 k2 k3 k4
  rw [Found.Owf137.tr_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl 2)) k1) k2) k3)
    (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl 2)) k4

/-! ## The bounded copy law -/

def CopyLawB (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D1 : M.Prog => Exists fun b1 : PE =>
    forall n p q a w, p.length <= pe c n -> q.length <= pe c n -> a.length <= pe c n -> w.length <= pe c n ->
      Found.Owf3.acc M D1 (pe b1 n) (encA (encPQn n p q a) w) = Found.Owf3.acc M D (pe b n) (encA a (p ++ (w ++ q)))

def encPQn (n : Nat) (p q a : List Bool) : List Bool := enc p (enc q (enc (tr n) a))

def ad (u v : PE) : PE := .add u v
def mu (u v : PE) : PE := .mul u v
def K (k : Nat) : PE := .c k

def yP (c : PE) : PE := ad (ad (ad (ad c (ad c c)) (ad c (ad c c))) (K 2)) c

def rP (c : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (mu (K 4) c) (K 2)) (ad (mu (K 4) c) (K 2))) (ad (mu (K 4) c) (K 2)))
    (ad (mu (K 4) .x) (K 2))) (K 2)) (ad (mu c (ad (K 2) (K 2))) (K 1))) (ad (mu c (ad (K 2) (K 2))) (K 1)))
    (ad (mu c (ad (K 2) (K 2))) (K 1))) (ad (mu (K 3) (yP c)) (K 1))) (ad (mu (K 3) .x) (K 1))) (K 2))
    (ad (mu (yP c) (ad (K 2) (K 2))) (K 1))

theorem rP_pe (c : PE) (n : Nat) : pe (rP c) n = copyRB (pe c n) (pe c n) (pe c n) n (pe (yP c) n) := rfl

theorem copyRB_mono (W P Q N Y W' P' Q' Y' : Nat) (h1 : W <= W') (h2 : P <= P') (h3 : Q <= Q') (h5 : Y <= Y') :
    copyRB W P Q N Y <= copyRB W' P' Q' N Y' := by
  unfold copyRB
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h1) 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h2) 2))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h3) 2)) (Nat.le_refl _)) (Nat.le_refl 2))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) 1)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h5) 1))
    (Nat.le_refl _)) (Nat.le_refl 2)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h5) 1)

theorem y_len (c : PE) (n : Nat) (p q a w : List Bool) (hp : p.length <= pe c n) (hq : q.length <= pe c n)
    (ha : a.length <= pe c n) (hw : w.length <= pe c n) : (enc (p ++ (w ++ q)) a).length <= pe (yP c) n := by
  rw [enc_len, lenB_app, lenB_app]
  have x3 := Nat.add_le_add hp (Nat.add_le_add hw hq)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add x3 x3) 2) ha

theorem copy_law_rmf (c : PE) : CopyLawB RMF (fun a u => enc u a) encPQn c := by
  intro D b
  refine Exists.intro ([CopyR] ++ [Found.Owf132.CompN D b])
    (Exists.intro (Found.Owf139.preB (rP c) (yP c) b D.length) ?_)
  intro n p q a w hp hq ha hw
  have yl := y_len c n p q a w hp hq ha hw
  exact Found.Owf139.pre_acc [CopyR] (rP c) (yP c) (fun _ => enc (p ++ (w ++ q)) a)
    (fun n' z => n' = n /\ z = enc w (encPQn n p q a))
    (fun n' z hz => by
      cases hz with
      | intro e1 e2 =>
        rw [e1, e2]
        have hres := copyR_res n p q a w (pe (rP c) n) (by
          rw [rP_pe]
          exact copyRB_mono _ _ _ _ _ _ _ _ _ hw hp hq yl)
        show Found.Owf124.pick (resRM CopyR (pe (rP c) n) (enc w (enc p (enc q (enc (tr n) a))))) (frun [] _) none = _
        rw [hres]
        rfl)
    (fun n' z hz => by cases hz with | intro e1 _ => rw [e1]; exact yl)
    D b n (enc w (encPQn n p q a)) (And.intro rfl rfl)

end Found.Owf140

#print axioms Found.Owf140.app_assoc'
#print axioms Found.Owf140.dbl_app
#print axioms Found.Owf140.lenB_app
#print axioms Found.Owf140.dbl_len
#print axioms Found.Owf140.enc_len
#print axioms Found.Owf140.uo_X
#print axioms Found.Owf140.uo_S
#print axioms Found.Owf140.uo_o
#print axioms Found.Owf140.dbl13
#print axioms Found.Owf140.lo13
#print axioms Found.Owf140.t13_val
#print axioms Found.Owf140.t13_other
#print axioms Found.Owf140.copyR_res
#print axioms Found.Owf140.rP_pe
#print axioms Found.Owf140.copyRB_mono
#print axioms Found.Owf140.y_len
#print axioms Found.Owf140.copy_law_rmf
