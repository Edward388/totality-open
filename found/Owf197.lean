/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 197. found/Owf197 -- the stage computing the hash length kfG lgC n s (T332L,
  computing FG, 13).

  KV (150 instructions) reads enc (1^L) (enc x (enc (1^n) (enc s []))) and writes
  enc (1^k) (enc x (enc (1^n) (enc s []))) with k = cl (valB (tk L (dp ((n+1) n) s))) (n+1):
  UNENC four times, copies of 1^n, the multiplication loop (Owf195) for M = (n+1) n, two copies
  of s, the counted moves CMg (Owf158) dropping M bits and taking L bits, the Horner loop
  (Owf196) reading them to 1^(valB g), the minimum loop for cl, and the output encoded from
  the end.
    * len_tk_n: |tk n w| <= n;
    * kv_res: the result within 64 (Z+1)^2 steps for any Z bounding L, |x|, n, |s| with
      2^L <= 2 Z + 4;
    * compR_kv: the stage with L = lgC n, as a staged computation (k = kfG lgC n s).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf196

namespace Found.Owf197

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push)
open Found.Owf4 (resRM)
open Found.Owf37 (tk dp)
open Found.Owf99 (valB cl cl_le)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le revDbl_eq dup_val loopF_r loopF_other)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR unR byR)
open Found.Owf158 (CMg cmg_run)
open Found.Owf187 (CompR compR_stage)
open Found.Owf195 (MA0 MA1 mul_run cost_tr)
open Found.Owf196 (DD0 DD1 horner horner_val valB_lt hn_run mn_run)

def E0 : List (Nat × Bool) := [(2, false), (3, false)]
def E1 : List (Nat × Bool) := [(2, true), (3, true)]
def F0 : List (Nat × Bool) := [(5, false), (18, false)]
def F1 : List (Nat × Bool) := [(5, true), (18, true)]
def S0 : List (Nat × Bool) := [(9, false), (10, false)]
def S1 : List (Nat × Bool) := [(9, true), (10, true)]

theorem len_tk_n : forall (n : Nat) (w : List Bool), (tk n w).length <= n
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: w => Nat.succ_le_succ (len_tk_n n w)

theorem len_dp_le : forall (n : Nat) (w : List Bool), (dp n w).length <= w.length
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: w => Nat.le_trans (len_dp_le n w) (Nat.le_succ _)

def KV : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++
  ((Found.Pnp71.unencP 13 6).map (shift 7) ++
  ((Found.Pnp71.unencP 13 7).map (shift 14) ++
  ((Found.Pnp71.unencP 13 8).map (shift 21) ++
  ((loopP 7 E0 E1).map (shift 28) ++
  ([.push 2 true] ++
  ([.pop 2 50 37 37] ++
  ((loopP 3 MA0 MA1).map (shift 37) ++
  ((move 4 3).map (shift 44) ++
  ([.jmp 36] ++
  ((loopP 3 F0 F1).map (shift 50) ++
  ([.push 18 true] ++
  ((loopP 8 S0 S1).map (shift 58) ++
  ((move 10 8).map (shift 65) ++
  ((CMg 11 9 12).map (shift 70) ++
  ((CMg 1 9 14).map (shift 76) ++
  ([.pop 14 110 83 96] ++
  ((move 15 17).map (shift 83) ++
  ((loopP 17 DD0 DD1).map (shift 88) ++
  ([.jmp 82] ++
  ((move 15 17).map (shift 96) ++
  ((loopP 17 DD0 DD1).map (shift 101) ++
  ([.push 15 true] ++
  ([.jmp 82] ++
  ([.pop 15 114 111 111] ++
  ([.pop 18 114 112 112] ++
  ([.push 19 true] ++
  ([.jmp 110] ++
  (pushI TT ++
  ((loopP 8 D0 D1).map (shift 116) ++
  (pushI TT ++
  ((loopP 5 D0 D1).map (shift 125) ++
  (pushI TT ++
  ((loopP 6 D0 D1).map (shift 134) ++
  (pushI TT ++
  ((loopP 19 D0 D1).map (shift 143))))))))))))))))))))))))))))))))))))
theorem kv_sum (Z : Nat) :
    (4 * Z + 2) + (4 * Z + 2) + (4 * Z + 2) + (4 * Z + 2) + (Z * (2 + 2) + 1) + 1 + ((Z + 1) * (7 * Z + 4) + 1) +
      (Z * (2 + 2) + 1) + 1 + (Z * (2 + 2) + 1) + (3 * Z + 1) + (4 * ((Z + 1) * Z) + 2) + (4 * Z + 2) +
      (Z * (7 * (2 * Z + 4) + 6) + 1) + (4 * (Z + 1) + 2) + 2 + (Z * (2 + 2) + 1) + 2 + (Z * (2 + 2) + 1) + 2 +
      (Z * (2 + 2) + 1) + 2 + ((Z + 1) * (2 + 2) + 1) <= 64 * ((Z + 1) * (Z + 1)) :=
  Nat.le.intro (k := 39 * (Z * Z) + 24 * Z + 18) (by lib_nat)

theorem kv_res (L : Nat) (x : List Bool) (n : Nat) (s : List Bool) (Z t : Nat)
    (hL : L <= Z) (hX : x.length <= Z) (hN : n + 1 <= Z + 1) (hS : s.length <= Z) (hP : pow2 L <= 2 * Z + 4)
    (ht : 64 * ((Z + 1) * (Z + 1)) <= t) :
    resRM KV t (enc (tr L) (enc x (enc (tr n) (enc s [])))) =
      some (enc (tr (cl (valB (tk L (dp ((n + 1) * n) s))) (n + 1))) (enc x (enc (tr n) (enc s [])))) := by
  let prog := KV
  have r0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 : Sub prog 0 ((Found.Pnp71.unencP 13 1).map (shift 0)) := sub_app_l _ _ _ _ r0
  have r7 := sub_app_r _ _ _ _ r0
  have s7 : Sub prog 7 ((Found.Pnp71.unencP 13 6).map (shift 7)) := sub_app_l _ _ _ _ r7
  have r14 := sub_app_r _ _ _ _ r7
  have s14 : Sub prog 14 ((Found.Pnp71.unencP 13 7).map (shift 14)) := sub_app_l _ _ _ _ r14
  have r21 := sub_app_r _ _ _ _ r14
  have s21 : Sub prog 21 ((Found.Pnp71.unencP 13 8).map (shift 21)) := sub_app_l _ _ _ _ r21
  have r28 := sub_app_r _ _ _ _ r21
  have s28 : Sub prog 28 ((loopP 7 E0 E1).map (shift 28)) := sub_app_l _ _ _ _ r28
  have r35 := sub_app_r _ _ _ _ r28
  have s35 : Sub prog 35 ([.push 2 true]) := sub_app_l _ _ _ _ r35
  have r36 := sub_app_r _ _ _ _ r35
  have s36 : Sub prog 36 ([.pop 2 50 37 37]) := sub_app_l _ _ _ _ r36
  have r37 := sub_app_r _ _ _ _ r36
  have s37 : Sub prog 37 ((loopP 3 MA0 MA1).map (shift 37)) := sub_app_l _ _ _ _ r37
  have r44 := sub_app_r _ _ _ _ r37
  have s44 : Sub prog 44 ((move 4 3).map (shift 44)) := sub_app_l _ _ _ _ r44
  have r49 := sub_app_r _ _ _ _ r44
  have s49 : Sub prog 49 ([.jmp 36]) := sub_app_l _ _ _ _ r49
  have r50 := sub_app_r _ _ _ _ r49
  have s50 : Sub prog 50 ((loopP 3 F0 F1).map (shift 50)) := sub_app_l _ _ _ _ r50
  have r57 := sub_app_r _ _ _ _ r50
  have s57 : Sub prog 57 ([.push 18 true]) := sub_app_l _ _ _ _ r57
  have r58 := sub_app_r _ _ _ _ r57
  have s58 : Sub prog 58 ((loopP 8 S0 S1).map (shift 58)) := sub_app_l _ _ _ _ r58
  have r65 := sub_app_r _ _ _ _ r58
  have s65 : Sub prog 65 ((move 10 8).map (shift 65)) := sub_app_l _ _ _ _ r65
  have r70 := sub_app_r _ _ _ _ r65
  have s70 : Sub prog 70 ((CMg 11 9 12).map (shift 70)) := sub_app_l _ _ _ _ r70
  have r76 := sub_app_r _ _ _ _ r70
  have s76 : Sub prog 76 ((CMg 1 9 14).map (shift 76)) := sub_app_l _ _ _ _ r76
  have r82 := sub_app_r _ _ _ _ r76
  have s82 : Sub prog 82 ([.pop 14 110 83 96]) := sub_app_l _ _ _ _ r82
  have r83 := sub_app_r _ _ _ _ r82
  have s83 : Sub prog 83 ((move 15 17).map (shift 83)) := sub_app_l _ _ _ _ r83
  have r88 := sub_app_r _ _ _ _ r83
  have s88 : Sub prog 88 ((loopP 17 DD0 DD1).map (shift 88)) := sub_app_l _ _ _ _ r88
  have r95 := sub_app_r _ _ _ _ r88
  have s95 : Sub prog 95 ([.jmp 82]) := sub_app_l _ _ _ _ r95
  have r96 := sub_app_r _ _ _ _ r95
  have s96 : Sub prog 96 ((move 15 17).map (shift 96)) := sub_app_l _ _ _ _ r96
  have r101 := sub_app_r _ _ _ _ r96
  have s101 : Sub prog 101 ((loopP 17 DD0 DD1).map (shift 101)) := sub_app_l _ _ _ _ r101
  have r108 := sub_app_r _ _ _ _ r101
  have s108 : Sub prog 108 ([.push 15 true]) := sub_app_l _ _ _ _ r108
  have r109 := sub_app_r _ _ _ _ r108
  have s109 : Sub prog 109 ([.jmp 82]) := sub_app_l _ _ _ _ r109
  have r110 := sub_app_r _ _ _ _ r109
  have s110 : Sub prog 110 ([.pop 15 114 111 111]) := sub_app_l _ _ _ _ r110
  have r111 := sub_app_r _ _ _ _ r110
  have s111 : Sub prog 111 ([.pop 18 114 112 112]) := sub_app_l _ _ _ _ r111
  have r112 := sub_app_r _ _ _ _ r111
  have s112 : Sub prog 112 ([.push 19 true]) := sub_app_l _ _ _ _ r112
  have r113 := sub_app_r _ _ _ _ r112
  have s113 : Sub prog 113 ([.jmp 110]) := sub_app_l _ _ _ _ r113
  have r114 := sub_app_r _ _ _ _ r113
  have s114 : Sub prog 114 (pushI TT) := sub_app_l _ _ _ _ r114
  have r116 := sub_app_r _ _ _ _ r114
  have s116 : Sub prog 116 ((loopP 8 D0 D1).map (shift 116)) := sub_app_l _ _ _ _ r116
  have r123 := sub_app_r _ _ _ _ r116
  have s123 : Sub prog 123 (pushI TT) := sub_app_l _ _ _ _ r123
  have r125 := sub_app_r _ _ _ _ r123
  have s125 : Sub prog 125 ((loopP 5 D0 D1).map (shift 125)) := sub_app_l _ _ _ _ r125
  have r132 := sub_app_r _ _ _ _ r125
  have s132 : Sub prog 132 (pushI TT) := sub_app_l _ _ _ _ r132
  have r134 := sub_app_r _ _ _ _ r132
  have s134 : Sub prog 134 ((loopP 6 D0 D1).map (shift 134)) := sub_app_l _ _ _ _ r134
  have r141 := sub_app_r _ _ _ _ r134
  have s141 : Sub prog 141 (pushI TT) := sub_app_l _ _ _ _ r141
  have r143 := sub_app_r _ _ _ _ r141
  have s143 : Sub prog 143 ((loopP 19 D0 D1).map (shift 143)) := r143

  -- unpack
  let x0 := inpR (enc (tr L) (enc x (enc (tr n) (enc s []))))
  have u1 := unR prog 0 1 (sub_frag _ _ _ s0) rfl (tr L) (enc x (enc (tr n) (enc s []))) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 (tr L) (enc x (enc (tr n) (enc s [])))
  have u2 := unR prog 7 6 (sub_frag _ _ _ s7) rfl x (enc (tr n) (enc s [])) x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 6 x1 x (enc (tr n) (enc s []))
  have u3 := unR prog 14 7 (sub_frag _ _ _ s14) rfl (tr n) (enc s []) x2 (uo_S 13 6 rfl x1 _ _)
  let x3 := Found.Pnp71.unOut 13 7 x2 (tr n) (enc s [])
  have u4 := unR prog 21 8 (sub_frag _ _ _ s21) rfl s [] x3 (uo_S 13 7 rfl x2 _ _)
  let x4 := Found.Pnp71.unOut 13 8 x3 s []
  have Z4 : forall i, Nat.beq i 1 = false -> Nat.beq i 6 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false ->
      x4 i = [] := fun i a b c d => byR x4 13 (uo_S 13 8 rfl x3 _ _) i (fun e =>
    (uo_o 13 8 i d e x3 _ _).trans ((uo_o 13 7 i c e x2 _ _).trans ((uo_o 13 6 i b e x1 _ _).trans
      ((uo_o 13 1 i a e x0 _ _).trans (inp_other _ i e)))))
  have x4_1 : x4 1 = tr L := (uo_o 13 8 1 rfl rfl x3 _ _).trans ((uo_o 13 7 1 rfl rfl x2 _ _).trans
    ((uo_o 13 6 1 rfl rfl x1 _ _).trans ((uo_X 13 1 x0 (tr L) _).trans
    ((congrArg (revApp (tr L)) (inp_other _ 1 rfl)).trans (revApp_tr L)))))
  have x4_6 : x4 6 = revApp x [] := (uo_o 13 8 6 rfl rfl x3 _ _).trans ((uo_o 13 7 6 rfl rfl x2 _ _).trans
    ((uo_X 13 6 x1 x _).trans (congrArg (revApp x) ((uo_o 13 1 6 rfl rfl x0 _ _).trans (inp_other _ 6 rfl)))))
  have x4_7 : x4 7 = tr n := (uo_o 13 8 7 rfl rfl x3 _ _).trans ((uo_X 13 7 x2 (tr n) _).trans
    ((congrArg (revApp (tr n)) ((uo_o 13 6 7 rfl rfl x1 _ _).trans ((uo_o 13 1 7 rfl rfl x0 _ _).trans
    (inp_other _ 7 rfl)))).trans (revApp_tr n)))
  have x4_8 : x4 8 = revApp s [] := (uo_X 13 8 x3 s []).trans (congrArg (revApp s) ((uo_o 13 7 8 rfl rfl x2 _ _).trans
    ((uo_o 13 6 8 rfl rfl x1 _ _).trans ((uo_o 13 1 8 rfl rfl x0 _ _).trans (inp_other _ 8 rfl)))))
  -- copies of 1^n on 2 and 3, one more mark on 2
  have l28 := loop_run prog 28 7 E0 E1 (lpAt_of prog _ 7 E0 E1 s28)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) x4 x4_7
  let m1 := loopF 7 E0 E1 (tr n) x4
  have dv1 := dup_val 7 2 3 rfl rfl rfl (tr n) x4
  have f1 : forall i, Nat.beq i 7 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> m1 i = x4 i :=
    fun i a b c => loopF_other 7 E0 E1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ x4
  have q35 := run1_push prog (35 + 0) 2 true (s35 0 _ rfl) m1
  let m2 := upd m1 2 (true :: m1 2)
  have m2_2 : m2 2 = tr (n + 1) := by
    show upd m1 2 (true :: m1 2) 2 = true :: tr n
    rw [upd_same]
    exact congrArg (true :: ·) (dv1.1.trans ((congrArg (revApp (tr n)) (Z4 2 rfl rfl rfl rfl)).trans (revApp_tr n)))
  have f2 : forall i, Nat.beq i 2 = false -> m2 i = m1 i := fun i a => upd_other m1 2 i _ a
  -- M = (n + 1) n on 11
  have ⟨NM, y1, hy1⟩ := mul_run prog 36 50 n (s36 0 _ rfl) s37 s44 (s49 0 _ rfl) (n + 1) 0 m2 m2_2
    ((f2 3 rfl).trans (dv1.2.trans ((congrArg (revApp (tr n)) (Z4 3 rfl rfl rfl rfl)).trans (revApp_tr n))))
    ((f2 4 rfl).trans ((f1 4 rfl rfl rfl).trans (Z4 4 rfl rfl rfl rfl)))
    ((f2 11 rfl).trans ((f1 11 rfl rfl rfl).trans (Z4 11 rfl rfl rfl rfl)))
  have g1 : forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> Nat.beq i 11 = false ->
      Nat.beq i 7 = false -> y1 i = x4 i := fun i a b c d e =>
    (hy1.2.2.2.2.2 i a b c d).trans ((f2 i a).trans (f1 i e a b))
  -- copies of 1^n on 5 and 18, one more mark on 18
  have l50 := loop_run prog 50 3 F0 F1 (lpAt_of prog _ 3 F0 F1 s50)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) y1 hy1.2.2.2.1
  let m3 := loopF 3 F0 F1 (tr n) y1
  have dv3 := dup_val 3 5 18 rfl rfl rfl (tr n) y1
  have f3 : forall i, Nat.beq i 3 = false -> Nat.beq i 5 = false -> Nat.beq i 18 = false -> m3 i = y1 i :=
    fun i a b c => loopF_other 3 F0 F1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ y1
  have m3_5 : m3 5 = tr n :=
    dv3.1.trans ((congrArg (revApp (tr n)) ((g1 5 rfl rfl rfl rfl rfl).trans (Z4 5 rfl rfl rfl rfl))).trans (revApp_tr n))
  have q57 := run1_push prog (57 + 0) 18 true (s57 0 _ rfl) m3
  let m4 := upd m3 18 (true :: m3 18)
  have m4_18 : m4 18 = tr (n + 1) := by
    show upd m3 18 (true :: m3 18) 18 = true :: tr n
    rw [upd_same]
    exact congrArg (true :: ·) (dv3.2.trans ((congrArg (revApp (tr n)) ((g1 18 rfl rfl rfl rfl rfl).trans
      (Z4 18 rfl rfl rfl rfl))).trans (revApp_tr n)))
  have f4 : forall i, Nat.beq i 18 = false -> m4 i = m3 i := fun i a => upd_other m3 18 i _ a
  have g4 : forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> Nat.beq i 11 = false ->
      Nat.beq i 7 = false -> Nat.beq i 5 = false -> Nat.beq i 18 = false -> m4 i = x4 i := fun i a b c d e f g =>
    (f4 i g).trans ((f3 i b f g).trans (g1 i a b c d e))
  -- two copies of s on 9 and 10, rev s back on 8
  have l58 := loop_run prog 58 8 S0 S1 (lpAt_of prog _ 8 S0 S1 s58)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp s []) m4
    ((g4 8 rfl rfl rfl rfl rfl rfl rfl).trans x4_8)
  let m5 := loopF 8 S0 S1 (revApp s []) m4
  have dv5 := dup_val 8 9 10 rfl rfl rfl (revApp s []) m4
  have f5 : forall i, Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false -> m5 i = m4 i :=
    fun i a b c => loopF_other 8 S0 S1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ m4
  have m5_9 : m5 9 = s := dv5.1.trans ((congrArg (revApp (revApp s [])) ((g4 9 rfl rfl rfl rfl rfl rfl rfl).trans
    (Z4 9 rfl rfl rfl rfl))).trans (rev_rev s))
  have m5_10 : m5 10 = s := dv5.2.trans ((congrArg (revApp (revApp s [])) ((g4 10 rfl rfl rfl rfl rfl rfl rfl).trans
    (Z4 10 rfl rfl rfl rfl))).trans (rev_rev s))
  have m5_8 : m5 8 = [] := loopF_r 8 S0 S1 (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
    (revApp s []) m4 ((g4 8 rfl rfl rfl rfl rfl rfl rfl).trans x4_8)
  have ⟨w1, hw1⟩ := mvR prog 65 10 8 (sub_frag _ _ _ s65) rfl s m5 m5_10 m5_8
  have h1w : forall i, Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false -> w1 i = m4 i :=
    fun i a b c => (hw1.2.2.2 i c a).trans (f5 i a b c)
  -- drop M bits, take L bits
  have ⟨NC1, R1, hR1⟩ := cmg_run prog 70 11 9 12 (sub_frag _ _ _ s70) rfl rfl rfl ((n + 1) * n + 0) s w1
    ((h1w 11 rfl rfl rfl).trans ((f4 11 rfl).trans ((f3 11 rfl rfl rfl).trans hy1.2.2.1)))
    ((hw1.2.2.2 9 rfl rfl).trans m5_9)
  have ⟨NC2, R2, hR2⟩ := cmg_run prog 76 1 9 14 (sub_frag _ _ _ s76) rfl rfl rfl L (dp ((n + 1) * n + 0) s) R1
    ((hR1.2.2.2.2 1 rfl rfl rfl).trans ((h1w 1 rfl rfl rfl).trans ((g4 1 rfl rfl rfl rfl rfl rfl rfl).trans x4_1)))
    hR1.2.2.2.1
  let gg := tk L (dp ((n + 1) * n + 0) s)
  have R2_14 : R2 14 = revApp gg [] := hR2.2.2.1.trans (congrArg (revApp gg) ((hR1.2.2.2.2 14 rfl rfl rfl).trans
    ((h1w 14 rfl rfl rfl).trans ((g4 14 rfl rfl rfl rfl rfl rfl rfl).trans (Z4 14 rfl rfl rfl rfl)))))
  have hR : forall i, Nat.beq i 1 = false -> Nat.beq i 9 = false -> Nat.beq i 14 = false -> Nat.beq i 11 = false ->
      Nat.beq i 12 = false -> R2 i = w1 i := fun i a b c d e =>
    (hR2.2.2.2.2 i a b c).trans (hR1.2.2.2.2 i d b e)
  have R2z : forall i, Nat.beq i 1 = false -> Nat.beq i 9 = false -> Nat.beq i 14 = false -> Nat.beq i 11 = false ->
      Nat.beq i 12 = false -> Nat.beq i 8 = false -> Nat.beq i 10 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false ->
      Nat.beq i 4 = false -> Nat.beq i 7 = false -> Nat.beq i 5 = false -> Nat.beq i 18 = false -> Nat.beq i 6 = false ->
      R2 i = [] := fun i a b c d e f g h j k l m o p =>
    (hR i a b c d e).trans ((h1w i f b g).trans ((g4 i h j k d l m o).trans (Z4 i a p l f)))
  -- read the bits to 1^(valB gg)
  have ⟨NH, y2, hy2⟩ := hn_run prog 82 110 (s82 0 _ rfl) s83 s88 (s95 0 _ rfl) s96 s101 (s108 0 _ rfl) (s109 0 _ rfl)
    (revApp gg []) 0 R2 R2_14 (R2z 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (R2z 17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [horner_val] at hy2
  -- the minimum
  have ⟨NN, y3, hy3⟩ := mn_run prog 110 114 (s110 0 _ rfl) (s111 0 _ rfl) (s112 0 _ rfl) (s113 0 _ rfl)
    (valB gg) (n + 1) 0 y2 hy2.2.2.1
    ((hy2.2.2.2.2.2 18 rfl rfl rfl).trans ((hR 18 rfl rfl rfl rfl rfl).trans ((h1w 18 rfl rfl rfl).trans m4_18)))
    ((hy2.2.2.2.2.2 19 rfl rfl rfl).trans (R2z 19 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  have K : forall i, Nat.beq i 15 = false -> Nat.beq i 18 = false -> Nat.beq i 19 = false -> Nat.beq i 14 = false ->
      Nat.beq i 17 = false -> y3 i = R2 i := fun i a b c d e =>
    (hy3.2.2.2 i a b c).trans (hy2.2.2.2.2.2 i d a e)
  have y3_8 : y3 8 = revApp s [] := (K 8 rfl rfl rfl rfl rfl).trans ((hR 8 rfl rfl rfl rfl rfl).trans hw1.2.1)
  have y3_5 : y3 5 = tr n := (K 5 rfl rfl rfl rfl rfl).trans ((hR 5 rfl rfl rfl rfl rfl).trans ((h1w 5 rfl rfl rfl).trans
    ((f4 5 rfl).trans m3_5)))
  have y3_6 : y3 6 = revApp x [] := (K 6 rfl rfl rfl rfl rfl).trans ((hR 6 rfl rfl rfl rfl rfl).trans ((h1w 6 rfl rfl rfl).trans
    ((g4 6 rfl rfl rfl rfl rfl rfl rfl).trans x4_6)))
  have y3_16 : y3 16 = [] := (K 16 rfl rfl rfl rfl rfl).trans (R2z 16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  let k := cl (valB gg) (n + 1)
  have y3_19 : y3 19 = tr k := hy3.2.2.1
  -- encode s
  have p114 := pushes_run prog TT 114 y3 s114
  let e1 := pushL TT y3
  have l116 := loop_run prog 116 8 D0 D1 (lpAt_of prog _ 8 D0 D1 s116)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp s []) e1
    ((tt_other y3 8 rfl).trans y3_8)
  let e2 := loopF 8 D0 D1 (revApp s []) e1
  have v2 : e2 16 = enc s [] := by
    show loopF 8 D0 D1 (revApp s []) e1 16 = _
    rw [dbl16 8 rfl, revDbl_eq]
    show dbl s ++ pushL TT y3 16 = _
    rw [tt_val, y3_16]
    rfl
  have o2 : forall i, Nat.beq i 8 = false -> Nat.beq i 16 = false -> e2 i = y3 i := fun i a b =>
    (loopF_other 8 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ e1).trans
      (tt_other y3 i b)
  -- encode 1^n
  have p123 := pushes_run prog TT 123 e2 s123
  let e3 := pushL TT e2
  have l125 := loop_run prog 125 5 D0 D1 (lpAt_of prog _ 5 D0 D1 s125)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) e3
    ((tt_other e2 5 rfl).trans ((o2 5 rfl rfl).trans y3_5))
  let e4 := loopF 5 D0 D1 (tr n) e3
  have v4 : e4 16 = enc (tr n) (enc s []) := by
    show loopF 5 D0 D1 (tr n) e3 16 = _
    rw [dbl16 5 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT e2 16 = _
    rw [tt_val, v2]
    rfl
  have o4 : forall i, Nat.beq i 5 = false -> Nat.beq i 16 = false -> e4 i = e2 i := fun i a b =>
    (loopF_other 5 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ e3).trans
      (tt_other e2 i b)
  -- encode x
  have p132 := pushes_run prog TT 132 e4 s132
  let e5 := pushL TT e4
  have l134 := loop_run prog 134 6 D0 D1 (lpAt_of prog _ 6 D0 D1 s134)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp x []) e5
    ((tt_other e4 6 rfl).trans ((o4 6 rfl rfl).trans ((o2 6 rfl rfl).trans y3_6)))
  let e6 := loopF 6 D0 D1 (revApp x []) e5
  have v6 : e6 16 = enc x (enc (tr n) (enc s [])) := by
    show loopF 6 D0 D1 (revApp x []) e5 16 = _
    rw [dbl16 6 rfl, revDbl_eq]
    show dbl x ++ pushL TT e4 16 = _
    rw [tt_val, v4]
    rfl
  have o6 : forall i, Nat.beq i 6 = false -> Nat.beq i 16 = false -> e6 i = e4 i := fun i a b =>
    (loopF_other 6 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ e5).trans
      (tt_other e4 i b)
  -- encode 1^k
  have p141 := pushes_run prog TT 141 e6 s141
  let e7 := pushL TT e6
  have l143 := loop_run prog 143 19 D0 D1 (lpAt_of prog _ 19 D0 D1 s143)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr k) e7
    ((tt_other e6 19 rfl).trans ((o6 19 rfl rfl).trans ((o4 19 rfl rfl).trans ((o2 19 rfl rfl).trans y3_19))))
  have out : loopF 19 D0 D1 (tr k) e7 16 = enc (tr k) (enc x (enc (tr n) (enc s []))) := by
    rw [dbl16 19 rfl, revDbl_tr]
    show dbl (tr k) ++ pushL TT e6 16 = _
    rw [tt_val, v6]
    rfl
  have all := runs_seq prog _ _ 0 143 150 _ e7 _
    (runs_seq prog _ _ 0 141 143 _ e6 e7
    (runs_seq prog _ _ 0 134 141 _ e5 e6
    (runs_seq prog _ _ 0 132 134 _ e4 e5
    (runs_seq prog _ _ 0 125 132 _ e3 e4
    (runs_seq prog _ _ 0 123 125 _ e2 e3
    (runs_seq prog _ _ 0 116 123 _ e1 e2
    (runs_seq prog _ _ 0 114 116 _ y3 e1
    (runs_seq prog _ _ 0 110 114 _ y2 y3
    (runs_seq prog _ _ 0 82 110 _ R2 y2
    (runs_seq prog _ _ 0 76 82 _ R1 R2
    (runs_seq prog _ _ 0 70 76 _ w1 R1
    (runs_seq prog _ _ 0 65 70 _ m5 w1
    (runs_seq prog _ _ 0 58 65 _ m4 m5
    (runs_seq prog _ _ 0 57 58 _ m3 m4
    (runs_seq prog _ _ 0 50 57 _ y1 m3
    (runs_seq prog _ _ 0 36 50 _ m2 y1
    (runs_seq prog _ _ 0 35 36 _ m1 m2
    (runs_seq prog _ _ 0 28 35 _ x4 m1
    (runs_seq prog _ _ 0 21 28 _ x3 x4
    (runs_seq prog _ _ 0 14 21 _ x2 x3
    (runs_seq prog _ _ 0 7 14 x0 x1 x2 u1 u2) u3) u4) l28) q35) hy1.2.1) l50) q57) l58) hw1.1) hR1.2.1) hR2.2.1)
      hy2.2.1) hy3.2.1) p114) l116) p123) l125) p132) l134) p141) l143
  have e150 : 150 = prog.length := rfl
  rw [e150] at all
  rw [res_of_runs prog _ t _ _ all ?_, out]
  · rfl
  refine Nat.le_trans ?_ ht
  refine Nat.le_trans ?_ (kv_sum Z)
  -- the parts
  have hn : n <= Z := Nat.le_of_succ_le_succ hN
  have hg : gg.length <= Z := Nat.le_trans (len_tk_n L _) hL
  have hv : valB gg <= 2 * Z + 4 := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (valB_lt gg))
    (Nat.le_trans (Found.Owf95.pow2_le _ _ (len_tk_n L _)) hP)
  have c1 : 4 * (tr L).length + 2 <= 4 * Z + 2 := by rw [tr_len]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hL) 2
  have c2 : 4 * x.length + 2 <= 4 * Z + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hX) 2
  have c3 : 4 * (tr n).length + 2 <= 4 * Z + 2 := by rw [tr_len]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hn) 2
  have c4 : 4 * s.length + 2 <= 4 * Z + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hS) 2
  have c5 : costL E0 E1 (tr n) <= Z * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  have c6 : NM <= (Z + 1) * (7 * Z + 4) + 1 := Nat.le_trans hy1.1
    (Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hn) 4)) 1)
  have c7 : costL F0 F1 (tr n) <= Z * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  have c8 : costL S0 S1 (revApp s []) <= Z * (2 + 2) + 1 := by
    have a := cost_le S0 S1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp s [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hS) 1)
  have c9 : 3 * s.length + 1 <= 3 * Z + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hS) 1
  have c10 : NC1 <= 4 * ((Z + 1) * Z) + 2 := Nat.le_trans hR1.1
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hN hn)) 2)
  have c11 : NC2 <= 4 * Z + 2 := Nat.le_trans hR2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hL) 2)
  have c12 : NH <= Z * (7 * (2 * Z + 4) + 6) + 1 := by
    refine Nat.le_trans hy2.1 ?_
    rw [len_revApp_nil]
    exact Nat.add_le_add_right (Nat.mul_le_mul hg (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hv) 6)) 1
  have c13 : NN <= 4 * (Z + 1) + 2 := Nat.le_trans hy3.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hN) 2)
  have c14 : costL D0 D1 (revApp s []) <= Z * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp s [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hS) 1)
  have c15 : costL D0 D1 (tr n) <= Z * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  have c16 : costL D0 D1 (revApp x []) <= Z * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp x [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) 1)
  have c17 : costL D0 D1 (tr k) <= (Z + 1) * (2 + 2) + 1 := by
    rw [cost_tr]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans (cl_le _ _) hN)) 1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c1 c2) c3) c4) c5) (Nat.le_refl 1)) c6) c7) (Nat.le_refl 1)) c8)
    c9) c10) c11) c12) c13) (Nat.le_refl 2)) c14) (Nat.le_refl 2)) c15) (Nat.le_refl 2)) c16) (Nat.le_refl 2)) c17

def cKV : PE := .mul (.c 64) (.mul (.add .x (.c 1)) (.add .x (.c 1)))

theorem compR_kv : CompR (fun z y => Exists fun x => Exists fun n => Exists fun s =>
    z = enc (tr (lgC n)) (enc x (enc (tr n) (enc s []))) /\ y = enc (tr (kfG lgC n s)) (enc x (enc (tr n) (enc s [])))) := by
  refine compR_stage KV cKV _ ?_
  intro z y hzy t ht
  have ⟨x, n, s, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  have hZ : (enc (tr (lgC n)) (enc x (enc (tr n) (enc s [])))).length =
      lgC n + lgC n + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0))) := by
    rw [enc_len, enc_len, enc_len, enc_len, tr_len, tr_len]
    rfl
  rw [hZ] at ht
  let Z := lgC n + lgC n + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0)))
  have hP : pow2 (lgC n) <= 2 * Z + 4 := by
    refine Nat.le_trans (Found.Owf73.clog_dn (n + 2) (Nat.le_add_left 1 _)) ?_
    exact Nat.le.intro (k := 4 * lgC n + 4 * x.length + 2 * n + 4 * s.length + 16) (by
      show n + 2 + (n + 2) + _ = 2 * (lgC n + lgC n + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0)))) + 4
      generalize lgC n = A
      generalize x.length = B
      generalize s.length = C
      lib_nat)
  exact kv_res (lgC n) x n s Z t
    (Nat.le.intro (k := lgC n + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0)))) (by
      show lgC n + _ = lgC n + lgC n + 2 + _
      generalize lgC n = A
      generalize x.length = B
      generalize s.length = C
      lib_nat))
    (Nat.le.intro (k := lgC n + lgC n + 2 + x.length + 2 + (n + n + 2 + (s.length + s.length + 2 + 0))) (by
      show x.length + _ = lgC n + lgC n + 2 + _
      generalize lgC n = A
      generalize x.length = B
      generalize s.length = C
      lib_nat))
    (Nat.add_le_add_right (Nat.le.intro (k := lgC n + lgC n + 2 + (x.length + x.length + 2 + (n + 2 + (s.length + s.length + 2 + 0)))) (by
      show n + _ = lgC n + lgC n + 2 + _
      generalize lgC n = A
      generalize x.length = B
      generalize s.length = C
      lib_nat)) 1)
    (Nat.le.intro (k := lgC n + lgC n + 2 + (x.length + x.length + 2 + (n + n + 2 + (s.length + 2 + 0)))) (by
      show s.length + _ = lgC n + lgC n + 2 + _
      generalize lgC n = A
      generalize x.length = B
      generalize s.length = C
      lib_nat))
    hP ht

end Found.Owf197

#print axioms Found.Owf197.len_tk_n
#print axioms Found.Owf197.len_dp_le
#print axioms Found.Owf197.kv_sum
#print axioms Found.Owf197.kv_res
#print axioms Found.Owf197.compR_kv
