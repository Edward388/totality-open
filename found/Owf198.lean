/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 198. found/Owf198 -- the stage computing the padded hash hG (T332L, computing FG, 14).

  HT (151 instructions) reads enc (1^k) (enc x (enc (1^n) (enc s []))) with k <= n + 1 and writes
  enc x (enc (1^n) (enc s (enc h []))), h = padTo (n + 1) (rT k x s): UNENC four times, copies of
  1^k (one turned into 0^k), of x and of s, the hash program HX (Owf147) giving A = rT k x s, A
  moved out reversed while 1^|A| is counted, the remaining n + 1 - |A| zeros, and the output
  encoded from the end.
    * app_nil', zs_snoc, revApp_zs, zs_val, cnt_val, padTo_nil, padTo_eq: helpers;
    * sub_run: the loop "pop both" leaves 1^d from 1^(a+d);
    * ht_res: the result within 64 (Z+1)^2 steps;
    * compR_ht: the stage with k = kfG lgC n s, writing hG (kfG lgC) n x s.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf197

namespace Found.Owf198

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins nthI upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf4 (resRM)
open Found.Owf20 (zs rT)
open Found.Owf81 (padTo len_padTo)
open Found.Owf91 (hG)
open Found.Owf110 (kfG kfG_le)
open Found.Owf123 (lgC)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL selA loopF costL loop_run pushes_run cost_le revDbl_eq dup_val loopF_r loopF_other)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf146 (len_zs len_rT_le hF_rT)
open Found.Owf147 (HX hx_run len_revApp_nil tr_len tr_snoc)
open Found.Owf148 (mvR unR byR)
open Found.Owf187 (CompR compR_stage)
open Found.Owf195 (cost_tr)

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (app_nil' l)

theorem zs_snoc : forall (c : Nat) (m : List Bool), zs c ++ false :: m = false :: (zs c ++ m)
  | 0, _ => rfl
  | c + 1, m => congrArg (false :: ·) (zs_snoc c m)

theorem revApp_zs : forall (c : Nat) (m : List Bool), revApp (zs c) m = zs c ++ m
  | 0, _ => rfl
  | c + 1, m => by
    show revApp (zs c) (false :: m) = false :: (zs c ++ m)
    rw [revApp_zs c, zs_snoc]

theorem zs_val (r s : Nat) (hsr : Nat.beq s r = false) :
    forall (c : Nat) (x : Nat -> List Bool), loopF r [(s, false)] [(s, false)] (tr c) x s = zs c ++ x s
  | 0, _ => rfl
  | c + 1, x => by
    show loopF r [(s, false)] [(s, false)] (tr c) (pushL [(s, false)] (upd x r (tr c))) s = false :: (zs c ++ x s)
    rw [zs_val r s hsr c]
    show zs c ++ upd (upd x r (tr c)) s (false :: upd x r (tr c) s) s = _
    rw [upd_same, upd_other x r s _ hsr, zs_snoc]

theorem cnt_val (r s t : Nat) (hsr : Nat.beq s r = false) (htr : Nat.beq t r = false) (hst : Nat.beq s t = false) :
    forall (l : List Bool) (x : Nat -> List Bool),
      loopF r [(s, false), (t, true)] [(s, true), (t, true)] l x s = revApp l (x s) /\
      loopF r [(s, false), (t, true)] [(s, true), (t, true)] l x t = tr l.length ++ x t := by
  have hts := Found.Pnp70.nsym s t hst
  intro l
  induction l with
  | nil => intro x; exact And.intro rfl rfl
  | cons b l ih =>
    intro x
    have a := ih (pushL (selA b [(s, true), (t, true)] [(s, false), (t, true)]) (upd x r l))
    refine And.intro (a.1.trans ?_) (a.2.trans ?_)
    · cases b with
      | false =>
        show revApp l (upd (upd (upd x r l) s (false :: upd x r l s)) t _ s) = revApp l (false :: x s)
        rw [upd_other _ t s _ hst, upd_same, upd_other x r s l hsr]
      | true =>
        show revApp l (upd (upd (upd x r l) s (true :: upd x r l s)) t _ s) = revApp l (true :: x s)
        rw [upd_other _ t s _ hst, upd_same, upd_other x r s l hsr]
    · cases b with
      | false =>
        show tr l.length ++ upd (upd (upd x r l) s _) t (true :: upd (upd x r l) s _ t) t = true :: (tr l.length ++ x t)
        rw [upd_same, upd_other _ s t _ hts, upd_other x r t l htr, tr_snoc]
      | true =>
        show tr l.length ++ upd (upd (upd x r l) s _) t (true :: upd (upd x r l) s _ t) t = true :: (tr l.length ++ x t)
        rw [upd_same, upd_other _ s t _ hts, upd_other x r t l htr, tr_snoc]

theorem padTo_nil : forall m : Nat, padTo m [] = zs m
  | 0 => rfl
  | m + 1 => congrArg (false :: ·) (padTo_nil m)

theorem padTo_eq : forall (l : List Bool) (m d : Nat), l.length + d = m -> padTo m l = l ++ zs d
  | [], m, d, h => by
    rw [padTo_nil m]
    have e : d = m := (Nat.zero_add d).symm.trans h
    rw [e]
    rfl
  | b :: l, m, d, h => by
    have e : l.length + d + 1 = m := (show l.length + d + 1 = l.length + 1 + d by lib_nat).trans h
    cases m with
    | zero => exact Nat.noConfusion e
    | succ m =>
      have e' : l.length + d = m := Nat.succ.inj e
      show b :: padTo m l = b :: (l ++ zs d)
      rw [padTo_eq l m d e']

theorem sub_run (prog : List Ins) (p E : Nat)
    (h0 : nthI prog p = some (.pop 22 E (p + 1) (p + 1)))
    (h1 : nthI prog (p + 1) = some (.pop 20 E (p + 2) (p + 2)))
    (h2 : nthI prog (p + 2) = some (.jmp p)) :
    forall (a d : Nat) (x : Nat -> List Bool), x 22 = tr a -> x 20 = tr (a + d) ->
      Exists fun y => Runs prog (3 * a + 1) p x E y /\ y 20 = tr d /\
        (forall i, Nat.beq i 20 = false -> Nat.beq i 22 = false -> y i = x i)
  | 0, d, x, h22, h20 => by
    refine Exists.intro x (And.intro (run1_pop_nil prog p 22 E _ _ h0 x h22) (And.intro ?_ (fun _ _ _ => rfl)))
    rw [h20, Nat.zero_add d]
  | a + 1, d, x, h22, h20 => by
    have s0 := run1_pop_cons prog p 22 E (p + 1) (p + 1) h0 x true (tr a) h22
    let x1 := upd x 22 (tr a)
    have e20 : x1 20 = true :: tr (a + d) := by
      show upd x 22 (tr a) 20 = _
      rw [upd_other x 22 20 _ rfl, h20]
      exact congrArg tr (show a + 1 + d = a + d + 1 by lib_nat)
    have s1 := run1_pop_cons prog (p + 1) 20 E (p + 2) (p + 2) h1 x1 true (tr (a + d)) e20
    let x2 := upd x1 20 (tr (a + d))
    have s2 := run1_jmp prog (p + 2) p h2 x2
    have ⟨y, hy⟩ := sub_run prog p E h0 h1 h2 a d x2
      ((upd_other x1 20 22 _ rfl).trans (upd_same x 22 _)) (upd_same x1 20 _)
    refine Exists.intro y (And.intro ?_ (And.intro hy.2.1 ?_))
    · have r := runs_seq prog _ _ _ _ _ x x2 y (runs_seq prog _ _ _ _ _ x x2 x2 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s2) hy.1
      have e : 1 + 1 + 1 + (3 * a + 1) = 3 * (a + 1) + 1 := by lib_nat
      rw [e] at r
      exact r
    · intro i i20 i22
      rw [hy.2.2 i i20 i22]
      show upd x1 20 _ i = x i
      rw [upd_other x1 20 i _ i20]
      exact upd_other x 22 i _ i22

def G0 : List (Nat × Bool) := [(12, false), (5, false)]
def G1 : List (Nat × Bool) := [(12, true), (5, true)]
def Z0 : List (Nat × Bool) := [(9, false)]
def X0 : List (Nat × Bool) := [(7, false), (15, false)]
def X1 : List (Nat × Bool) := [(7, true), (15, true)]
def Y0 : List (Nat × Bool) := [(8, false), (17, false)]
def Y1 : List (Nat × Bool) := [(8, true), (17, true)]
def N0 : List (Nat × Bool) := [(19, false), (20, false)]
def N1 : List (Nat × Bool) := [(19, true), (20, true)]
def P0 : List (Nat × Bool) := [(21, false), (22, true)]
def P1 : List (Nat × Bool) := [(21, true), (22, true)]
def Q0 : List (Nat × Bool) := [(21, false)]

def HT : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++
  ((Found.Pnp71.unencP 13 2).map (shift 7) ++
  ((Found.Pnp71.unencP 13 3).map (shift 14) ++
  ((Found.Pnp71.unencP 13 4).map (shift 21) ++
  ((loopP 1 G0 G1).map (shift 28) ++
  ((loopP 5 Z0 Z0).map (shift 35) ++
  ((loopP 2 X0 X1).map (shift 40) ++
  ((move 15 2).map (shift 47) ++
  ((loopP 4 Y0 Y1).map (shift 52) ++
  ((move 17 4).map (shift 59) ++
  (HX.map (shift 64) ++
  ((loopP 3 N0 N1).map (shift 92) ++
  ([.push 20 true] ++
  ((loopP 9 P0 P1).map (shift 100) ++
  ([.pop 22 110 108 108] ++
  ([.pop 20 110 109 109] ++
  ([.jmp 107] ++
  ((loopP 20 Q0 Q0).map (shift 110) ++
  (pushI TT ++
  ((loopP 21 D0 D1).map (shift 117) ++
  (pushI TT ++
  ((loopP 4 D0 D1).map (shift 126) ++
  (pushI TT ++
  ((loopP 19 D0 D1).map (shift 135) ++
  (pushI TT ++
  ((loopP 2 D0 D1).map (shift 144))))))))))))))))))))))))))
theorem ht_sum (Z : Nat) :
    (4 * Z + 2) + (4 * Z + 2) + (4 * Z + 2) + (4 * Z + 2) + (Z * (2 + 2) + 1) + (Z * (1 + 2) + 1) + (Z * (2 + 2) + 1) +
      (3 * Z + 1) + (Z * (2 + 2) + 1) + (3 * Z + 1) + (Z + 1) * (13 * Z + 4 * Z + 8) + (Z * (2 + 2) + 1) + 1 +
      (Z * (2 + 2) + 1) + (3 * Z + 1) + ((Z + 1) * (1 + 2) + 1) + 2 + ((Z + 1) * (2 + 2) + 1) + 2 + (Z * (2 + 2) + 1) +
      2 + (Z * (2 + 2) + 1) + 2 + (Z * (2 + 2) + 1) <= 64 * ((Z + 1) * (Z + 1)) :=
  Nat.le.intro (k := 47 * (Z * Z) + 36 * Z + 18) (by lib_nat)

theorem ht_res (k : Nat) (x : List Bool) (n : Nat) (s : List Bool) (hk : k <= n + 1) (Z t : Nat)
    (hK : k <= Z) (hX : x.length <= Z) (hN : n + 1 <= Z + 1) (hS : s.length <= Z)
    (ht : 64 * ((Z + 1) * (Z + 1)) <= t) :
    resRM HT t (enc (tr k) (enc x (enc (tr n) (enc s [])))) =
      some (enc x (enc (tr n) (enc s (enc (padTo (n + 1) (rT k x s)) [])))) := by
  let prog := HT
  have r0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 : Sub prog 0 ((Found.Pnp71.unencP 13 1).map (shift 0)) := sub_app_l _ _ _ _ r0
  have r7 := sub_app_r _ _ _ _ r0
  have s7 : Sub prog 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r7
  have r14 := sub_app_r _ _ _ _ r7
  have s14 : Sub prog 14 ((Found.Pnp71.unencP 13 3).map (shift 14)) := sub_app_l _ _ _ _ r14
  have r21 := sub_app_r _ _ _ _ r14
  have s21 : Sub prog 21 ((Found.Pnp71.unencP 13 4).map (shift 21)) := sub_app_l _ _ _ _ r21
  have r28 := sub_app_r _ _ _ _ r21
  have s28 : Sub prog 28 ((loopP 1 G0 G1).map (shift 28)) := sub_app_l _ _ _ _ r28
  have r35 := sub_app_r _ _ _ _ r28
  have s35 : Sub prog 35 ((loopP 5 Z0 Z0).map (shift 35)) := sub_app_l _ _ _ _ r35
  have r40 := sub_app_r _ _ _ _ r35
  have s40 : Sub prog 40 ((loopP 2 X0 X1).map (shift 40)) := sub_app_l _ _ _ _ r40
  have r47 := sub_app_r _ _ _ _ r40
  have s47 : Sub prog 47 ((move 15 2).map (shift 47)) := sub_app_l _ _ _ _ r47
  have r52 := sub_app_r _ _ _ _ r47
  have s52 : Sub prog 52 ((loopP 4 Y0 Y1).map (shift 52)) := sub_app_l _ _ _ _ r52
  have r59 := sub_app_r _ _ _ _ r52
  have s59 : Sub prog 59 ((move 17 4).map (shift 59)) := sub_app_l _ _ _ _ r59
  have r64 := sub_app_r _ _ _ _ r59
  have s64 : Sub prog 64 (HX.map (shift 64)) := sub_app_l _ _ _ _ r64
  have r92 := sub_app_r _ _ _ _ r64
  have s92 : Sub prog 92 ((loopP 3 N0 N1).map (shift 92)) := sub_app_l _ _ _ _ r92
  have r99 := sub_app_r _ _ _ _ r92
  have s99 : Sub prog 99 ([.push 20 true]) := sub_app_l _ _ _ _ r99
  have r100 := sub_app_r _ _ _ _ r99
  have s100 : Sub prog 100 ((loopP 9 P0 P1).map (shift 100)) := sub_app_l _ _ _ _ r100
  have r107 := sub_app_r _ _ _ _ r100
  have s107 : Sub prog 107 ([.pop 22 110 108 108]) := sub_app_l _ _ _ _ r107
  have r108 := sub_app_r _ _ _ _ r107
  have s108 : Sub prog 108 ([.pop 20 110 109 109]) := sub_app_l _ _ _ _ r108
  have r109 := sub_app_r _ _ _ _ r108
  have s109 : Sub prog 109 ([.jmp 107]) := sub_app_l _ _ _ _ r109
  have r110 := sub_app_r _ _ _ _ r109
  have s110 : Sub prog 110 ((loopP 20 Q0 Q0).map (shift 110)) := sub_app_l _ _ _ _ r110
  have r115 := sub_app_r _ _ _ _ r110
  have s115 : Sub prog 115 (pushI TT) := sub_app_l _ _ _ _ r115
  have r117 := sub_app_r _ _ _ _ r115
  have s117 : Sub prog 117 ((loopP 21 D0 D1).map (shift 117)) := sub_app_l _ _ _ _ r117
  have r124 := sub_app_r _ _ _ _ r117
  have s124 : Sub prog 124 (pushI TT) := sub_app_l _ _ _ _ r124
  have r126 := sub_app_r _ _ _ _ r124
  have s126 : Sub prog 126 ((loopP 4 D0 D1).map (shift 126)) := sub_app_l _ _ _ _ r126
  have r133 := sub_app_r _ _ _ _ r126
  have s133 : Sub prog 133 (pushI TT) := sub_app_l _ _ _ _ r133
  have r135 := sub_app_r _ _ _ _ r133
  have s135 : Sub prog 135 ((loopP 19 D0 D1).map (shift 135)) := sub_app_l _ _ _ _ r135
  have r142 := sub_app_r _ _ _ _ r135
  have s142 : Sub prog 142 (pushI TT) := sub_app_l _ _ _ _ r142
  have r144 := sub_app_r _ _ _ _ r142
  have s144 : Sub prog 144 ((loopP 2 D0 D1).map (shift 144)) := r144

  -- unpack
  let x0 := inpR (enc (tr k) (enc x (enc (tr n) (enc s []))))
  have u1 := unR prog 0 1 (sub_frag _ _ _ s0) rfl (tr k) (enc x (enc (tr n) (enc s []))) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 (tr k) (enc x (enc (tr n) (enc s [])))
  have u2 := unR prog 7 2 (sub_frag _ _ _ s7) rfl x (enc (tr n) (enc s [])) x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 x (enc (tr n) (enc s []))
  have u3 := unR prog 14 3 (sub_frag _ _ _ s14) rfl (tr n) (enc s []) x2 (uo_S 13 2 rfl x1 _ _)
  let x3 := Found.Pnp71.unOut 13 3 x2 (tr n) (enc s [])
  have u4 := unR prog 21 4 (sub_frag _ _ _ s21) rfl s [] x3 (uo_S 13 3 rfl x2 _ _)
  let x4 := Found.Pnp71.unOut 13 4 x3 s []
  have Z4 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      x4 i = [] := fun i a b c d => byR x4 13 (uo_S 13 4 rfl x3 _ _) i (fun e =>
    (uo_o 13 4 i d e x3 _ _).trans ((uo_o 13 3 i c e x2 _ _).trans ((uo_o 13 2 i b e x1 _ _).trans
      ((uo_o 13 1 i a e x0 _ _).trans (inp_other _ i e)))))
  have x4_1 : x4 1 = tr k := (uo_o 13 4 1 rfl rfl x3 _ _).trans ((uo_o 13 3 1 rfl rfl x2 _ _).trans
    ((uo_o 13 2 1 rfl rfl x1 _ _).trans ((uo_X 13 1 x0 (tr k) _).trans
    ((congrArg (revApp (tr k)) (inp_other _ 1 rfl)).trans (revApp_tr k)))))
  have x4_2 : x4 2 = revApp x [] := (uo_o 13 4 2 rfl rfl x3 _ _).trans ((uo_o 13 3 2 rfl rfl x2 _ _).trans
    ((uo_X 13 2 x1 x _).trans (congrArg (revApp x) ((uo_o 13 1 2 rfl rfl x0 _ _).trans (inp_other _ 2 rfl)))))
  have x4_3 : x4 3 = tr n := (uo_o 13 4 3 rfl rfl x3 _ _).trans ((uo_X 13 3 x2 (tr n) _).trans
    ((congrArg (revApp (tr n)) ((uo_o 13 2 3 rfl rfl x1 _ _).trans ((uo_o 13 1 3 rfl rfl x0 _ _).trans
    (inp_other _ 3 rfl)))).trans (revApp_tr n)))
  have x4_4 : x4 4 = revApp s [] := (uo_X 13 4 x3 s []).trans (congrArg (revApp s) ((uo_o 13 3 4 rfl rfl x2 _ _).trans
    ((uo_o 13 2 4 rfl rfl x1 _ _).trans ((uo_o 13 1 4 rfl rfl x0 _ _).trans (inp_other _ 4 rfl)))))
  -- 1^k on 12 and 5, 0^k on 9
  have l28 := loop_run prog 28 1 G0 G1 (lpAt_of prog _ 1 G0 G1 s28)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr k) x4 x4_1
  let m1 := loopF 1 G0 G1 (tr k) x4
  have dv1 := dup_val 1 12 5 rfl rfl rfl (tr k) x4
  have f1 : forall i, Nat.beq i 1 = false -> Nat.beq i 12 = false -> Nat.beq i 5 = false -> m1 i = x4 i :=
    fun i a b c => loopF_other 1 G0 G1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ x4
  have m1_5 : m1 5 = tr k := dv1.2.trans ((congrArg (revApp (tr k)) (Z4 5 rfl rfl rfl rfl)).trans (revApp_tr k))
  have m1_12 : m1 12 = tr k := dv1.1.trans ((congrArg (revApp (tr k)) (Z4 12 rfl rfl rfl rfl)).trans (revApp_tr k))
  have l35 := loop_run prog 35 5 Z0 Z0 (lpAt_of prog _ 5 Z0 Z0 s35)
    (And.intro rfl True.intro) (And.intro rfl True.intro) (tr k) m1 m1_5
  let m2 := loopF 5 Z0 Z0 (tr k) m1
  have f2 : forall i, Nat.beq i 5 = false -> Nat.beq i 9 = false -> m2 i = m1 i :=
    fun i a b => loopF_other 5 Z0 Z0 i a (And.intro b True.intro) (And.intro b True.intro) _ m1
  have m2_9 : m2 9 = zs k := (zs_val 5 9 rfl k m1).trans ((congrArg (zs k ++ ·) ((f1 9 rfl rfl rfl).trans
    (Z4 9 rfl rfl rfl rfl))).trans (app_nil' _))
  -- x on 7, rev x on 2
  have l40 := loop_run prog 40 2 X0 X1 (lpAt_of prog _ 2 X0 X1 s40)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp x []) m2
    ((f2 2 rfl rfl).trans ((f1 2 rfl rfl rfl).trans x4_2))
  let m3 := loopF 2 X0 X1 (revApp x []) m2
  have dv3 := dup_val 2 7 15 rfl rfl rfl (revApp x []) m2
  have f3 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false -> m3 i = m2 i :=
    fun i a b c => loopF_other 2 X0 X1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ m2
  have z12 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> m2 i = [] := fun i a b c d e f g =>
    (f2 i e f).trans ((f1 i a g e).trans (Z4 i a b c d))
  have m3_7 : m3 7 = x := dv3.1.trans ((congrArg (revApp (revApp x [])) (z12 7 rfl rfl rfl rfl rfl rfl rfl)).trans (rev_rev x))
  have m3_15 : m3 15 = x := dv3.2.trans ((congrArg (revApp (revApp x [])) (z12 15 rfl rfl rfl rfl rfl rfl rfl)).trans (rev_rev x))
  have m3_2 : m3 2 = [] := loopF_r 2 X0 X1 (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
    (revApp x []) m2 ((f2 2 rfl rfl).trans ((f1 2 rfl rfl rfl).trans x4_2))
  have ⟨w1, hw1⟩ := mvR prog 47 15 2 (sub_frag _ _ _ s47) rfl x m3 m3_15 m3_2
  have F3 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false -> w1 i = m2 i :=
    fun i a b c => (hw1.2.2.2 i c a).trans (f3 i a b c)
  -- s on 8, rev s on 4
  have l52 := loop_run prog 52 4 Y0 Y1 (lpAt_of prog _ 4 Y0 Y1 s52)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp s []) w1
    ((F3 4 rfl rfl rfl).trans ((f2 4 rfl rfl).trans ((f1 4 rfl rfl rfl).trans x4_4)))
  let m4 := loopF 4 Y0 Y1 (revApp s []) w1
  have dv4 := dup_val 4 8 17 rfl rfl rfl (revApp s []) w1
  have f4 : forall i, Nat.beq i 4 = false -> Nat.beq i 8 = false -> Nat.beq i 17 = false -> m4 i = w1 i :=
    fun i a b c => loopF_other 4 Y0 Y1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ w1
  have m4_8 : m4 8 = s := dv4.1.trans ((congrArg (revApp (revApp s [])) ((F3 8 rfl rfl rfl).trans
    (z12 8 rfl rfl rfl rfl rfl rfl rfl))).trans (rev_rev s))
  have m4_17 : m4 17 = s := dv4.2.trans ((congrArg (revApp (revApp s [])) ((F3 17 rfl rfl rfl).trans
    (z12 17 rfl rfl rfl rfl rfl rfl rfl))).trans (rev_rev s))
  have m4_4 : m4 4 = [] := loopF_r 4 Y0 Y1 (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
    (revApp s []) w1 ((F3 4 rfl rfl rfl).trans ((f2 4 rfl rfl).trans ((f1 4 rfl rfl rfl).trans x4_4)))
  have ⟨w2, hw2⟩ := mvR prog 59 17 4 (sub_frag _ _ _ s59) rfl s m4 m4_17 m4_4
  have F4 : forall i, Nat.beq i 4 = false -> Nat.beq i 8 = false -> Nat.beq i 17 = false -> w2 i = w1 i :=
    fun i a b c => (hw2.2.2.2 i c a).trans (f4 i a b c)
  -- the hash
  have hQ : 13 * k + 4 * (zs k).length + 8 <= 13 * k + 4 * k + 8 := Nat.le_of_eq (by rw [len_zs])
  have wz : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false ->
      Nat.beq i 8 = false -> Nat.beq i 17 = false -> w2 i = [] := fun i a b c d e f g h j l m =>
    (F4 i d l m).trans ((F3 i b h j).trans (z12 i a b c d e f g))
  have ⟨NX, y1, hy1⟩ := hx_run prog 64 (sub_frag _ _ _ s64) k x s (zs k) w2 (13 * k + 4 * k + 8) hQ
    ((F4 7 rfl rfl rfl).trans ((hw1.2.2.2 7 rfl rfl).trans m3_7))
    ((hw2.2.2.2 8 rfl rfl).trans m4_8)
    ((F4 9 rfl rfl rfl).trans ((F3 9 rfl rfl rfl).trans m2_9))
    (wz 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (wz 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    ((F4 12 rfl rfl rfl).trans ((F3 12 rfl rfl rfl).trans ((f2 12 rfl rfl).trans m1_12)))
    (wz 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [hF_rT] at hy1
  let A := rT k x s
  have Yk : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false ->
      Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> y1 i = w2 i := hy1.2.2.2
  -- 1^n on 19 and 20, one more mark on 20
  have l92 := loop_run prog 92 3 N0 N1 (lpAt_of prog _ 3 N0 N1 s92)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) y1
    ((Yk 3 rfl rfl rfl rfl rfl rfl rfl).trans ((F4 3 rfl rfl rfl).trans ((F3 3 rfl rfl rfl).trans ((f2 3 rfl rfl).trans
      ((f1 3 rfl rfl rfl).trans x4_3)))))
  let m5 := loopF 3 N0 N1 (tr n) y1
  have dv5 := dup_val 3 19 20 rfl rfl rfl (tr n) y1
  have f5 : forall i, Nat.beq i 3 = false -> Nat.beq i 19 = false -> Nat.beq i 20 = false -> m5 i = y1 i :=
    fun i a b c => loopF_other 3 N0 N1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ y1
  have yz : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false ->
      Nat.beq i 8 = false -> Nat.beq i 17 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false ->
      Nat.beq i 14 = false -> y1 i = [] := fun i a b c d e f g h j l m o q u =>
    (Yk i h l f o q g u).trans (wz i a b c d e f g h j l m)
  have m5_19 : m5 19 = tr n := dv5.1.trans ((congrArg (revApp (tr n))
    (yz 19 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)).trans (revApp_tr n))
  have q99 := run1_push prog (99 + 0) 20 true (s99 0 _ rfl) m5
  let m6 := upd m5 20 (true :: m5 20)
  have m6_20 : m6 20 = tr (n + 1) := by
    show upd m5 20 (true :: m5 20) 20 = true :: tr n
    rw [upd_same]
    exact congrArg (true :: ·) (dv5.2.trans ((congrArg (revApp (tr n))
      (yz 20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)).trans (revApp_tr n)))
  have f6 : forall i, Nat.beq i 20 = false -> m6 i = m5 i := fun i a => upd_other m5 20 i _ a
  -- A reversed onto 21, 1^|A| on 22
  have m6_9 : m6 9 = A := (f6 9 rfl).trans ((f5 9 rfl rfl rfl).trans hy1.2.2.1)
  have l100 := loop_run prog 100 9 P0 P1 (lpAt_of prog _ 9 P0 P1 s100)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) A m6 m6_9
  let m7 := loopF 9 P0 P1 A m6
  have cv := cnt_val 9 21 22 rfl rfl rfl A m6
  have f7 : forall i, Nat.beq i 9 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> m7 i = m6 i :=
    fun i a b c => loopF_other 9 P0 P1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ m6
  have mz : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> Nat.beq i 7 = false -> Nat.beq i 15 = false ->
      Nat.beq i 8 = false -> Nat.beq i 17 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false ->
      Nat.beq i 14 = false -> Nat.beq i 19 = false -> Nat.beq i 20 = false -> m6 i = [] := fun i a b c d e f g h j l m o q u v w =>
    (f6 i w).trans ((f5 i c v w).trans (yz i a b c d e f g h j l m o q u))
  have m7_21 : m7 21 = revApp A [] := cv.1.trans (congrArg (revApp A)
    (mz 21 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  have m7_22 : m7 22 = tr A.length := cv.2.trans ((congrArg (tr A.length ++ ·)
    (mz 22 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)).trans (app_nil' _))
  -- the zeros
  have hA : A.length <= n + 1 := Nat.le_trans (len_rT_le k x s) hk
  have ⟨d, hd⟩ := Found.Pnp85.le_dest hA
  have ⟨y2, hy2⟩ := sub_run prog 107 110 (s107 0 _ rfl) (s108 0 _ rfl) (s109 0 _ rfl) A.length d m7 m7_22
    ((f7 20 rfl rfl rfl).trans (m6_20.trans (congrArg tr hd.symm)))
  have l110 := loop_run prog 110 20 Q0 Q0 (lpAt_of prog _ 20 Q0 Q0 s110)
    (And.intro rfl True.intro) (And.intro rfl True.intro) (tr d) y2 hy2.2.1
  let m8 := loopF 20 Q0 Q0 (tr d) y2
  have f8 : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> m8 i = y2 i :=
    fun i a b => loopF_other 20 Q0 Q0 i a (And.intro b True.intro) (And.intro b True.intro) _ y2
  let h := padTo (n + 1) A
  have m8_21 : m8 21 = revApp h [] := by
    show loopF 20 [(21, false)] [(21, false)] (tr d) y2 21 = revApp h []
    rw [zs_val 20 21 rfl d y2, hy2.2.2 21 rfl rfl]
    show zs d ++ m7 21 = _
    rw [m7_21]
    show zs d ++ revApp A [] = revApp (padTo (n + 1) A) []
    rw [padTo_eq A (n + 1) d hd, Found.Owf134.revApp_app, revApp_zs]
  have Kf : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 9 = false ->
      m8 i = m6 i := fun i a b c e => (f8 i a b).trans ((hy2.2.2 i a c).trans (f7 i e b c))
  have k8_4 : m8 4 = revApp s [] := (Kf 4 rfl rfl rfl rfl).trans ((f6 4 rfl).trans ((f5 4 rfl rfl rfl).trans
    ((Yk 4 rfl rfl rfl rfl rfl rfl rfl).trans hw2.2.1)))
  have k8_19 : m8 19 = tr n := (Kf 19 rfl rfl rfl rfl).trans ((f6 19 rfl).trans m5_19)
  have k8_2 : m8 2 = revApp x [] := (Kf 2 rfl rfl rfl rfl).trans ((f6 2 rfl).trans ((f5 2 rfl rfl rfl).trans
    ((Yk 2 rfl rfl rfl rfl rfl rfl rfl).trans ((F4 2 rfl rfl rfl).trans hw1.2.1))))
  have k8_16 : m8 16 = [] := (Kf 16 rfl rfl rfl rfl).trans (mz 16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  -- encode h
  have p115 := pushes_run prog TT 115 m8 s115
  let e1 := pushL TT m8
  have l117 := loop_run prog 117 21 D0 D1 (lpAt_of prog _ 21 D0 D1 s117)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp h []) e1
    ((tt_other m8 21 rfl).trans m8_21)
  let e2 := loopF 21 D0 D1 (revApp h []) e1
  have v2 : e2 16 = enc h [] := by
    show loopF 21 D0 D1 (revApp h []) e1 16 = _
    rw [dbl16 21 rfl, revDbl_eq]
    show dbl h ++ pushL TT m8 16 = _
    rw [tt_val, k8_16]
    rfl
  have o2 : forall i, Nat.beq i 21 = false -> Nat.beq i 16 = false -> e2 i = m8 i := fun i a b =>
    (loopF_other 21 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ e1).trans
      (tt_other m8 i b)
  -- encode s
  have p124 := pushes_run prog TT 124 e2 s124
  let e3 := pushL TT e2
  have l126 := loop_run prog 126 4 D0 D1 (lpAt_of prog _ 4 D0 D1 s126)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp s []) e3
    ((tt_other e2 4 rfl).trans ((o2 4 rfl rfl).trans k8_4))
  let e4 := loopF 4 D0 D1 (revApp s []) e3
  have v4 : e4 16 = enc s (enc h []) := by
    show loopF 4 D0 D1 (revApp s []) e3 16 = _
    rw [dbl16 4 rfl, revDbl_eq]
    show dbl s ++ pushL TT e2 16 = _
    rw [tt_val, v2]
    rfl
  have o4 : forall i, Nat.beq i 4 = false -> Nat.beq i 16 = false -> e4 i = e2 i := fun i a b =>
    (loopF_other 4 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ e3).trans
      (tt_other e2 i b)
  -- encode 1^n
  have p133 := pushes_run prog TT 133 e4 s133
  let e5 := pushL TT e4
  have l135 := loop_run prog 135 19 D0 D1 (lpAt_of prog _ 19 D0 D1 s135)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) e5
    ((tt_other e4 19 rfl).trans ((o4 19 rfl rfl).trans ((o2 19 rfl rfl).trans k8_19)))
  let e6 := loopF 19 D0 D1 (tr n) e5
  have v6 : e6 16 = enc (tr n) (enc s (enc h [])) := by
    show loopF 19 D0 D1 (tr n) e5 16 = _
    rw [dbl16 19 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT e4 16 = _
    rw [tt_val, v4]
    rfl
  have o6 : forall i, Nat.beq i 19 = false -> Nat.beq i 16 = false -> e6 i = e4 i := fun i a b =>
    (loopF_other 19 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ e5).trans
      (tt_other e4 i b)
  -- encode x
  have p142 := pushes_run prog TT 142 e6 s142
  let e7 := pushL TT e6
  have l144 := loop_run prog 144 2 D0 D1 (lpAt_of prog _ 2 D0 D1 s144)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp x []) e7
    ((tt_other e6 2 rfl).trans ((o6 2 rfl rfl).trans ((o4 2 rfl rfl).trans ((o2 2 rfl rfl).trans k8_2))))
  have out : loopF 2 D0 D1 (revApp x []) e7 16 = enc x (enc (tr n) (enc s (enc h []))) := by
    rw [dbl16 2 rfl, revDbl_eq]
    show dbl x ++ pushL TT e6 16 = _
    rw [tt_val, v6]
    rfl
  have all := runs_seq prog _ _ 0 144 151 _ e7 _
    (runs_seq prog _ _ 0 142 144 _ e6 e7
    (runs_seq prog _ _ 0 135 142 _ e5 e6
    (runs_seq prog _ _ 0 133 135 _ e4 e5
    (runs_seq prog _ _ 0 126 133 _ e3 e4
    (runs_seq prog _ _ 0 124 126 _ e2 e3
    (runs_seq prog _ _ 0 117 124 _ e1 e2
    (runs_seq prog _ _ 0 115 117 _ m8 e1
    (runs_seq prog _ _ 0 110 115 _ y2 m8
    (runs_seq prog _ _ 0 107 110 _ m7 y2
    (runs_seq prog _ _ 0 100 107 _ m6 m7
    (runs_seq prog _ _ 0 99 100 _ m5 m6
    (runs_seq prog _ _ 0 92 99 _ y1 m5
    (runs_seq prog _ _ 0 64 92 _ w2 y1
    (runs_seq prog _ _ 0 59 64 _ m4 w2
    (runs_seq prog _ _ 0 52 59 _ w1 m4
    (runs_seq prog _ _ 0 47 52 _ m3 w1
    (runs_seq prog _ _ 0 40 47 _ m2 m3
    (runs_seq prog _ _ 0 35 40 _ m1 m2
    (runs_seq prog _ _ 0 28 35 _ x4 m1
    (runs_seq prog _ _ 0 21 28 _ x3 x4
    (runs_seq prog _ _ 0 14 21 _ x2 x3
    (runs_seq prog _ _ 0 7 14 x0 x1 x2 u1 u2) u3) u4) l28) l35) l40) hw1.1) l52) hw2.1) hy1.2.1) l92) q99) l100)
      hy2.1) l110) p115) l117) p124) l126) p133) l135) p142) l144
  have e151 : 151 = prog.length := rfl
  rw [e151] at all
  rw [res_of_runs prog _ t _ _ all ?_, out]
  refine Nat.le_trans ?_ ht
  refine Nat.le_trans ?_ (ht_sum Z)
  have hn : n <= Z := Nat.le_of_succ_le_succ hN
  have hAZ : A.length <= Z := Nat.le_trans (len_rT_le k x s) hK
  have hdZ : d <= Z + 1 := Nat.le_trans (Nat.le.intro (k := A.length) ((Nat.add_comm d A.length).trans hd)) hN
  have c1 : 4 * (tr k).length + 2 <= 4 * Z + 2 := by rw [tr_len]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hK) 2
  have c2 : 4 * x.length + 2 <= 4 * Z + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hX) 2
  have c3 : 4 * (tr n).length + 2 <= 4 * Z + 2 := by rw [tr_len]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hn) 2
  have c4 : 4 * s.length + 2 <= 4 * Z + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hS) 2
  have c5 : costL G0 G1 (tr k) <= Z * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 1
  have c6 : costL Z0 Z0 (tr k) <= Z * (1 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 1
  have c7 : costL X0 X1 (revApp x []) <= Z * (2 + 2) + 1 := by
    have a := cost_le X0 X1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp x [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) 1)
  have c8 : 3 * x.length + 1 <= 3 * Z + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hX) 1
  have c9 : costL Y0 Y1 (revApp s []) <= Z * (2 + 2) + 1 := by
    have a := cost_le Y0 Y1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp s [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hS) 1)
  have c10 : 3 * s.length + 1 <= 3 * Z + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hS) 1
  have c11 : NX <= (Z + 1) * (13 * Z + 4 * Z + 8) := Nat.le_trans hy1.1 (Nat.mul_le_mul (Nat.add_le_add_right hX 1)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 13 hK) (Nat.mul_le_mul_left 4 hK)) 8))
  have c12 : costL N0 N1 (tr n) <= Z * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  have c13 : costL P0 P1 A <= Z * (2 + 2) + 1 :=
    Nat.le_trans (cost_le P0 P1 2 (Nat.le_refl 2) (Nat.le_refl 2) A) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hAZ) 1)
  have c14 : 3 * A.length + 1 <= 3 * Z + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hAZ) 1
  have c15 : costL Q0 Q0 (tr d) <= (Z + 1) * (1 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hdZ) 1
  have c16 : costL D0 D1 (revApp h []) <= (Z + 1) * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp h [])
    rw [len_revApp_nil, len_padTo (n + 1) A hA] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hN) 1)
  have c17 : costL D0 D1 (revApp s []) <= Z * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp s [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hS) 1)
  have c18 : costL D0 D1 (tr n) <= Z * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  have c19 : costL D0 D1 (revApp x []) <= Z * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp x [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) 1)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) (Nat.le_refl 1)) c13) c14) c15)
    (Nat.le_refl 2)) c16) (Nat.le_refl 2)) c17) (Nat.le_refl 2)) c18) (Nat.le_refl 2)) c19

def cHT : PE := .mul (.c 64) (.mul (.add .x (.c 1)) (.add .x (.c 1)))

theorem compR_ht : CompR (fun z y => Exists fun x => Exists fun n => Exists fun s =>
    z = enc (tr (kfG lgC n s)) (enc x (enc (tr n) (enc s []))) /\
      y = enc x (enc (tr n) (enc s (enc (hG (kfG lgC) n x s) [])))) := by
  refine compR_stage HT cHT _ ?_
  intro z y hzy t ht
  have ⟨x, n, s, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  have hZ : (enc (tr (kfG lgC n s)) (enc x (enc (tr n) (enc s [])))).length =
      (kfG lgC n s) + (kfG lgC n s) + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0))) := by
    rw [enc_len, enc_len, enc_len, enc_len, tr_len, tr_len]
    rfl
  rw [hZ] at ht
  exact ht_res (kfG lgC n s) x n s (kfG_le lgC n s)
    ((kfG lgC n s) + (kfG lgC n s) + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0)))) t
    (Nat.le.intro (k := (kfG lgC n s) + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0)))) (by
      show (kfG lgC n s) + _ = (kfG lgC n s) + (kfG lgC n s) + 2 + _
      generalize kfG lgC n s = A
      generalize x.length = B
      generalize s.length = C
      lib_nat))
    (Nat.le.intro (k := (kfG lgC n s) + (kfG lgC n s) + 2 + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0))) (by
      show x.length + _ = _
      generalize kfG lgC n s = A
      generalize x.length = B
      generalize s.length = C
      lib_nat))
    (Nat.add_le_add_right (Nat.le.intro (k := (kfG lgC n s) + (kfG lgC n s) + 2 + (x.length + x.length + 2 + (n + 2 + (s.length + s.length + 2 + 0)))) (by
      show n + _ = _
      generalize kfG lgC n s = A
      generalize x.length = B
      generalize s.length = C
      lib_nat)) 1)
    (Nat.le.intro (k := (kfG lgC n s) + (kfG lgC n s) + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + 2 + 0)))) (by
      show s.length + _ = _
      generalize kfG lgC n s = A
      generalize x.length = B
      generalize s.length = C
      lib_nat))
    ht

end Found.Owf198

#print axioms Found.Owf198.app_nil'
#print axioms Found.Owf198.zs_snoc
#print axioms Found.Owf198.revApp_zs
#print axioms Found.Owf198.zs_val
#print axioms Found.Owf198.cnt_val
#print axioms Found.Owf198.padTo_nil
#print axioms Found.Owf198.padTo_eq
#print axioms Found.Owf198.sub_run
#print axioms Found.Owf198.ht_sum
#print axioms Found.Owf198.ht_res
#print axioms Found.Owf198.compR_ht
