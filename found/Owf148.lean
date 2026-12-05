/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 148. found/Owf148 -- the hash law with unbounded advice, proved in RMF (T332L, the
  hash law, 3).

  The advice of D2 is encSu n m s a = enc 1^n (enc 1^m (enc 0^m (enc s (enc s (enc [] a))))): the
  seed s is stored twice, once for the hash program HX (Owf147) and once for the stream STR.
    * HS b: one stage reading enc w (encSu n m s a): it unpacks w, 1^n, 1^m, 0^m and s, runs HX
      (register 9 becomes hF m 0^m w s = rT m w s), moves the hash onto register 4, builds the
      counter 1^(pe b n + 1) and streams enc (s ++ rT m w s) a through STR, so it writes
      enc (tk (pe b n + 1) (enc (s ++ rT m w s) a)) (1^n) within hsB steps (hs_res);
    * HashLawU: the hash law where |s|, m, |w| <= pe c n (the advice a is arbitrary);
    * hash_law_u: HashLawU holds in RMF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf147

namespace Found.Owf148

open Found.Pnp3 (OM PE pe pe_mono)
open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf19 (xorL)
open Found.Owf20 (zs rT)
open Found.Owf125 (frun RMF rev_rev revApp_len res_of_runs app_nil')
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (regs_of)
open Found.Owf133 (pushI pushL loopF costL revDbl)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o)
open Found.Owf141 (tk)
open Found.Owf142 (STR c1_run)
open Found.Owf143 (CB s_eq tk_len tk_tk)
open Found.Owf146 (hF hF_rT len_zs len_rT_le)
open Found.Owf147 (HX hx_run tr_len len_revApp_nil)

/-! ## Helpers -/

theorem mvR (prog : List Ins) (o r s : Nat) (hf : Frag prog o (move r s)) (hrs : Nat.beq r s = false)
    (l : List Bool) (x : Nat -> List Bool) (hr : x r = l) (hs : x s = []) :
    Exists fun y => Runs prog (3 * l.length + 1) o x (o + 5) y /\ y s = revApp l [] /\ y r = [] /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i) :=
  have m := frag_move_run prog o r s hf hrs l [] x hr hs
  Exists.intro (fun i => (run prog (3 * l.length + 1) (Cfg.mk o x)).regs i)
    (And.intro (regs_of prog _ _ _ x m.1) (And.intro m.2.2.1 (And.intro m.2.1 m.2.2.2)))

theorem unR (prog : List Ins) (o X : Nat) (hf : Frag prog o (Found.Pnp71.unencP 13 X)) (hX : Nat.beq 13 X = false)
    (u rest : List Bool) (x : Nat -> List Bool) (h : x 13 = enc u rest) :
    Runs prog (4 * u.length + 2) o x (o + 7) (Found.Pnp71.unOut 13 X x u rest) :=
  Found.Pnp71.unenc_run prog o 13 X (Found.Pnp71.unAt_of_frag prog o 13 X hf) hX rest u x h

theorem byR (x : Nat -> List Bool) (r : Nat) (hr : x r = []) (i : Nat) (h : Nat.beq i r = false -> x i = []) : x i = [] := by
  cases e : Nat.beq i r with
  | true => rw [Found.Pnp2.beq_eq i r e]; exact hr
  | false => exact h e

/-! ## The stage -/

def encSu (n m : Nat) (s a : List Bool) : List Bool :=
  enc (tr n) (enc (tr m) (enc (zs m) (enc s (enc s (enc [] a)))))

def HS (b : PE) : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((move 1 7).map (shift 7) ++
  ((Found.Pnp71.unencP 13 2).map (shift 12) ++ ((Found.Pnp71.unencP 13 12).map (shift 19) ++
  ((Found.Pnp71.unencP 13 1).map (shift 26) ++ ((move 1 9).map (shift 33) ++
  ((Found.Pnp71.unencP 13 1).map (shift 38) ++ ((move 1 8).map (shift 45) ++ (HX.map (shift 50) ++
  ((move 9 15).map (shift 78) ++ ((move 15 4).map (shift 83) ++ ((CB b).map (shift 88) ++ ([Ins.push 3 true] ++
  (STR.map (shift (89 + (CB b).length)) ++ ((move 2 16).map (shift (89 + (CB b).length + 29)) ++
  (pushI TT ++ (loopP 5 D0 D1).map (shift (89 + (CB b).length + 36)))))))))))))))))

def hsB (W S m n K E : Nat) : Nat :=
  (4 * W + 2) + (3 * W + 1) + (4 * n + 2) + (4 * m + 2) + (4 * m + 2) + (3 * m + 1) + (4 * S + 2) + (3 * S + 1) +
    (W + 1) * (13 * m + 4 * m + 8) + (3 * m + 1) + (3 * m + 1) + E + 1 + (10 * K + 7) + (3 * n + 1) + 2 +
    (K * (2 + 2) + 1)

theorem hs_res (b : PE) (n m : Nat) (s a w : List Bool) (t : Nat)
    (ht : hsB w.length s.length m n (pe b n + 1) (Found.Pnp36.ecost b n) <= t) :
    resRM (HS b) t (enc w (encSu n m s a)) =
      some (enc (tk (pe b n + 1) (enc (s ++ rT m w s) a)) (tr n)) := by
  let K := pe b n + 1
  let H := rT m w s
  let S := enc (s ++ H) a
  let prog := HS b
  let L := (CB b).length
  let E5 := enc s (enc [] a)
  let x0 := inpR (enc w (encSu n m s a))
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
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
  have r10 : Sub prog 88 ((CB b).map (shift 88) ++ ([Ins.push 3 true] ++
    (STR.map (shift (89 + L)) ++ ((move 2 16).map (shift (89 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (89 + L + 36))))))) := sub_app_r _ _ _ _ r9
  have f0 : Frag prog 0 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s0
  have f1 : Frag prog 7 (move 1 7) := sub_frag _ _ _ s1
  have f2 : Frag prog 12 (Found.Pnp71.unencP 13 2) := sub_frag _ _ _ s2
  have f3 : Frag prog 19 (Found.Pnp71.unencP 13 12) := sub_frag _ _ _ s3
  have f4 : Frag prog 26 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s4
  have f5 : Frag prog 33 (move 1 9) := sub_frag _ _ _ s5
  have f6 : Frag prog 38 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s6
  have f7 : Frag prog 45 (move 1 8) := sub_frag _ _ _ s7
  have f8 : Frag prog 50 HX := sub_frag _ _ _ s8
  have f9 : Frag prog 78 (move 9 15) := sub_frag _ _ _ s9
  have f10 : Frag prog 83 (move 15 4) := sub_frag _ _ _ s10
  have s11 : Sub prog 88 ((CB b).map (shift 88)) := sub_app_l _ _ _ _ r10
  have r11 : Sub prog (88 + L) ([Ins.push 3 true] ++
    (STR.map (shift (89 + L)) ++ ((move 2 16).map (shift (89 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (89 + L + 36)))))) := by
    have a := sub_app_r _ _ _ _ r10
    have e : (List.map (shift 88) (CB b)).length = L := Found.Owf130.map_len _ _
    rw [e] at a
    exact a
  have s12 := sub_app_l _ _ _ _ r11
  have r12 : Sub prog (89 + L) (STR.map (shift (89 + L)) ++ ((move 2 16).map (shift (89 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (89 + L + 36))))) := by
    have a := sub_app_r prog (88 + L) [Ins.push 3 true] _ r11
    have e : 88 + L + [Ins.push 3 true].length = 89 + L := Nat.add_right_comm 88 L 1
    rw [e] at a
    exact a
  have s13 := sub_app_l _ _ _ _ r12
  have r13 : Sub prog (89 + L + 29) ((move 2 16).map (shift (89 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (89 + L + 36)))) := sub_app_r prog (89 + L) (STR.map (shift (89 + L))) _ r12
  have s14 := sub_app_l _ _ _ _ r13
  have r14 : Sub prog (89 + L + 34) (pushI TT ++ (loopP 5 D0 D1).map (shift (89 + L + 36))) :=
    sub_app_r prog (89 + L + 29) ((move 2 16).map (shift (89 + L + 29))) _ r13
  have s15 := sub_app_l _ _ _ _ r14
  have s16 : Sub prog (89 + L + 36) ((loopP 5 D0 D1).map (shift (89 + L + 36))) := sub_app_r prog (89 + L + 34) (pushI TT) _ r14
  -- unpack w
  have u1 := unR prog 0 1 f0 rfl w (encSu n m s a) x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 1 x0 w (encSu n m s a)
  have a1 : U1 1 = revApp w [] := (uo_X 13 1 x0 w _).trans (congrArg (revApp w) (inp_other _ 1 rfl))
  have a13 : U1 13 = encSu n m s a := uo_S 13 1 rfl x0 w _
  have z1 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> U1 i = [] := fun i h1 h13 =>
    (uo_o 13 1 i h1 h13 x0 w _).trans (inp_other _ i h13)
  obtain ⟨M1, hM1⟩ := mvR prog 7 1 7 f1 rfl (revApp w []) U1 a1 (z1 7 rfl rfl)
  have b7 : M1 7 = w := hM1.2.1.trans (rev_rev w)
  have b13 : M1 13 = encSu n m s a := (hM1.2.2.2 13 rfl rfl).trans a13
  have zM1 : forall i, Nat.beq i 7 = false -> Nat.beq i 13 = false -> M1 i = [] := fun i h7 h13 =>
    byR M1 1 hM1.2.2.1 i (fun h1 => (hM1.2.2.2 i h1 h7).trans (z1 i h1 h13))
  -- unpack 1^n
  have u2 := unR prog 12 2 f2 rfl (tr n) (enc (tr m) (enc (zs m) (enc s E5))) M1 b13
  let U2 := Found.Pnp71.unOut 13 2 M1 (tr n) (enc (tr m) (enc (zs m) (enc s E5)))
  have c2 : U2 2 = tr n := (uo_X 13 2 M1 (tr n) _).trans (by rw [zM1 2 rfl rfl]; exact revApp_tr n)
  have c13 : U2 13 = enc (tr m) (enc (zs m) (enc s E5)) := uo_S 13 2 rfl M1 _ _
  have c7 : U2 7 = w := (uo_o 13 2 7 rfl rfl M1 _ _).trans b7
  have zU2 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 13 = false -> U2 i = [] :=
    fun i h2 h7 h13 => (uo_o 13 2 i h2 h13 M1 _ _).trans (zM1 i h7 h13)
  -- unpack 1^m
  have u3 := unR prog 19 12 f3 rfl (tr m) (enc (zs m) (enc s E5)) U2 c13
  let U3 := Found.Pnp71.unOut 13 12 U2 (tr m) (enc (zs m) (enc s E5))
  have d12 : U3 12 = tr m := (uo_X 13 12 U2 (tr m) _).trans (by rw [zU2 12 rfl rfl rfl]; exact revApp_tr m)
  have d13 : U3 13 = enc (zs m) (enc s E5) := uo_S 13 12 rfl U2 _ _
  have d2 : U3 2 = tr n := (uo_o 13 12 2 rfl rfl U2 _ _).trans c2
  have d7 : U3 7 = w := (uo_o 13 12 7 rfl rfl U2 _ _).trans c7
  have zU3 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false ->
      U3 i = [] := fun i h2 h7 h12 h13 => (uo_o 13 12 i h12 h13 U2 _ _).trans (zU2 i h2 h7 h13)
  -- unpack 0^m and move it onto 9
  have u4 := unR prog 26 1 f4 rfl (zs m) (enc s E5) U3 d13
  let U4 := Found.Pnp71.unOut 13 1 U3 (zs m) (enc s E5)
  have e1 : U4 1 = revApp (zs m) [] := (uo_X 13 1 U3 (zs m) _).trans (congrArg (revApp (zs m)) (zU3 1 rfl rfl rfl rfl))
  have e13 : U4 13 = enc s E5 := uo_S 13 1 rfl U3 _ _
  have zU4 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 12 = false ->
      Nat.beq i 13 = false -> U4 i = [] := fun i h1 h2 h7 h12 h13 => (uo_o 13 1 i h1 h13 U3 _ _).trans (zU3 i h2 h7 h12 h13)
  have kU4 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> U4 i = U3 i := fun i h1 h13 => uo_o 13 1 i h1 h13 U3 _ _
  obtain ⟨M2, hM2⟩ := mvR prog 33 1 9 f5 rfl (revApp (zs m) []) U4 e1 (zU4 9 rfl rfl rfl rfl rfl)
  have g9 : M2 9 = zs m := hM2.2.1.trans (rev_rev (zs m))
  have kM2 : forall i, Nat.beq i 1 = false -> Nat.beq i 9 = false -> Nat.beq i 13 = false -> M2 i = U3 i :=
    fun i h1 h9 h13 => (hM2.2.2.2 i h1 h9).trans (kU4 i h1 h13)
  have zM2 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false ->
      Nat.beq i 13 = false -> M2 i = [] := fun i h2 h7 h9 h12 h13 =>
    byR M2 1 hM2.2.2.1 i (fun h1 => (hM2.2.2.2 i h1 h9).trans (zU4 i h1 h2 h7 h12 h13))
  have g13 : M2 13 = enc s E5 := (hM2.2.2.2 13 rfl rfl).trans e13
  -- unpack s and move it onto 8
  have u5 := unR prog 38 1 f6 rfl s E5 M2 g13
  let U5 := Found.Pnp71.unOut 13 1 M2 s E5
  have h1' : U5 1 = revApp s [] := (uo_X 13 1 M2 s _).trans (congrArg (revApp s) hM2.2.2.1)
  have h13' : U5 13 = E5 := uo_S 13 1 rfl M2 _ _
  have kU5 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> U5 i = M2 i := fun i h1 h13 => uo_o 13 1 i h1 h13 M2 _ _
  obtain ⟨M3, hM3⟩ := mvR prog 45 1 8 f7 rfl (revApp s []) U5 h1' ((kU5 8 rfl rfl).trans (zM2 8 rfl rfl rfl rfl rfl))
  have kM3 : forall i, Nat.beq i 1 = false -> Nat.beq i 8 = false -> Nat.beq i 13 = false -> M3 i = M2 i :=
    fun i h1 h8 h13 => (hM3.2.2.2 i h1 h8).trans (kU5 i h1 h13)
  have zM3 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false ->
      Nat.beq i 12 = false -> Nat.beq i 13 = false -> M3 i = [] := fun i h2 h7 h8 h9 h12 h13 =>
    byR M3 1 hM3.2.2.1 i (fun h1 => (kM3 i h1 h8 h13).trans (zM2 i h2 h7 h9 h12 h13))
  have m8 : M3 8 = s := hM3.2.1.trans (rev_rev s)
  have m9 : M3 9 = zs m := (kM3 9 rfl rfl rfl).trans g9
  have m7 : M3 7 = w := (kM3 7 rfl rfl rfl).trans ((kM2 7 rfl rfl rfl).trans d7)
  have m12 : M3 12 = tr m := (kM3 12 rfl rfl rfl).trans ((kM2 12 rfl rfl rfl).trans d12)
  have m2 : M3 2 = tr n := (kM3 2 rfl rfl rfl).trans ((kM2 2 rfl rfl rfl).trans d2)
  have m13 : M3 13 = E5 := (hM3.2.2.2 13 rfl rfl).trans h13'
  -- the hash
  obtain ⟨Nx, Y, hY⟩ := hx_run prog 50 f8 m w s (zs m) M3 (13 * m + 4 * (zs m).length + 8) (Nat.le_refl _) m7 m8 m9
      (zM3 10 rfl rfl rfl rfl rfl rfl) (zM3 11 rfl rfl rfl rfl rfl rfl) m12 (zM3 14 rfl rfl rfl rfl rfl rfl)
  have y9 : Y 9 = H := hY.2.2.1.trans (hF_rT m w s)
  have kY : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false ->
      Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 14 = false -> Y i = M3 i := hY.2.2.2
  have zY : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false ->
      Nat.beq i 10 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false ->
      Nat.beq i 14 = false -> Y i = [] := fun i h2 h7 h8 h9 h10 h11 h12 h13 h14 =>
    (kY i h7 h8 h9 h10 h11 h12 h14).trans (zM3 i h2 h7 h8 h9 h12 h13)
  -- the hash onto register 4
  obtain ⟨M4, hM4⟩ := mvR prog 78 9 15 f9 rfl H Y y9 (zY 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  obtain ⟨R3, hR3⟩ := mvR prog 83 15 4 f10 rfl (revApp H []) M4 hM4.2.1
    ((hM4.2.2.2 4 rfl rfl).trans (zY 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  have kR : forall i, Nat.beq i 4 = false -> Nat.beq i 9 = false -> Nat.beq i 15 = false -> R3 i = Y i :=
    fun i h4 h9 h15 => (hR3.2.2.2 i h15 h4).trans (hM4.2.2.2 i h9 h15)
  have x4 : R3 4 = H := hR3.2.1.trans (rev_rev H)
  have x13 : R3 13 = E5 := (kR 13 rfl rfl rfl).trans ((kY 13 rfl rfl rfl rfl rfl rfl rfl).trans m13)
  have x2 : R3 2 = tr n := (kR 2 rfl rfl rfl).trans ((kY 2 rfl rfl rfl rfl rfl rfl rfl).trans m2)
  have xO : forall i, Nat.beq i 2 = false -> Nat.beq i 4 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false ->
      Nat.beq i 9 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false ->
      Nat.beq i 13 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> R3 i = [] :=
    fun i h2 h4 h7 h8 h9 h10 h11 h12 h13 h14 h15 => (kR i h4 h9 h15).trans (zY i h2 h7 h8 h9 h10 h11 h12 h13 h14)
  -- the counter: pe b n ones on 3
  have hpre : Found.Pnp36.Pre 6 2 n 20 R3 := by
    refine And.intro (xO 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (And.intro x2 (fun i hi => ?_))
    have g : forall j, j < 20 -> Nat.beq i j = false := fun j hj => Found.Pnp56.beq_gt _ _ (Nat.lt_of_lt_of_le hj hi)
    exact xO i (g 2 (Nat.le_add_right 3 17)) (g 4 (Nat.le_add_right 5 15)) (g 7 (Nat.le_add_right 8 12))
      (g 8 (Nat.le_add_right 9 11)) (g 9 (Nat.le_add_right 10 10)) (g 10 (Nat.le_add_right 11 9))
      (g 11 (Nat.le_add_right 12 8)) (g 12 (Nat.le_add_right 13 7)) (g 13 (Nat.le_add_right 14 6))
      (g 14 (Nat.le_add_right 15 5)) (g 15 (Nat.le_add_right 16 4))
  have c4 := Found.Pnp36.comp_run 6 2 prog n rfl b 3 20 88 R3 (sub_frag _ _ _ s11) hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [xO 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, app_nil'] at c4
  let R4 := upd R3 3 (tr (pe b n))
  have p5 := Found.Pnp70.run1_push prog (88 + L) 3 true (s12 0 _ rfl) R4
  have e5 : 88 + L + 1 = 89 + L := Nat.add_right_comm 88 L 1
  rw [e5] at p5
  let R5 := upd R4 3 (true :: R4 3)
  have y3 : R5 3 = tr K := by
    show upd R4 3 (true :: upd R3 3 (tr (pe b n)) 3) 3 = _
    rw [upd_same, upd_same]
    rfl
  have y13 : R5 13 = enc s (enc [] a) := x13
  have y4 : R5 4 = H := x4
  have y5 : R5 5 = [] := xO 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have y2 : R5 2 = tr n := x2
  have y16 : R5 16 = [] := xO 16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  -- the stream
  cases c1_run prog (89 + L) (sub_frag _ _ _ s13) H (enc [] a) s K R5 y13 y3 y4 with
  | intro N hN =>
    cases hN with
    | intro Y2 hY2 =>
      have z5 : Y2 5 = revApp (tk K S) [] := by
        rw [hY2.2.2.1, y5, s_eq, app_nil']
      have z2 : Y2 2 = tr n := (hY2.2.2.2 2 rfl rfl rfl rfl).trans y2
      have z16 : Y2 16 = [] := (hY2.2.2.2 16 rfl rfl rfl rfl).trans y16
      have m6 := frag_move_run prog (89 + L + 29) 2 16 (sub_frag _ _ _ s14) rfl (tr n) [] Y2 z2 z16
      let R6 := fun i => (run prog (3 * (tr n).length + 1) (Cfg.mk (89 + L + 29) Y2)).regs i
      have q6 : Runs prog (3 * (tr n).length + 1) (89 + L + 29) Y2 (89 + L + 34) R6 := regs_of prog _ _ _ Y2 m6.1
      have w16 : R6 16 = tr n := m6.2.2.1.trans (revApp_tr n)
      have w5 : R6 5 = revApp (tk K S) [] := (m6.2.2.2 5 rfl rfl).trans z5
      have p7 : Runs prog 2 (89 + L + 34) R6 (89 + L + 36) (pushL TT R6) := Found.Owf133.pushes_run prog TT _ R6 s15
      let R7 := pushL TT R6
      have l8 : Runs prog (costL D0 D1 (revApp (tk K S) [])) (89 + L + 36) R7 (89 + L + 43)
          (loopF 5 D0 D1 (revApp (tk K S) []) R7) :=
        Found.Owf133.loop_run prog (89 + L + 36) 5 D0 D1 (lpAt_of prog _ 5 D0 D1 s16)
          (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R7
          ((tt_other R6 5 rfl).trans w5)
      have f16 : loopF 5 D0 D1 (revApp (tk K S) []) R7 16 = enc (tk K S) (tr n) := by
        rw [dbl16 5 rfl, Found.Owf133.revDbl_eq]
        show dbl (tk K S) ++ pushL TT R6 16 = _
        rw [tt_val, w16]
        rfl
      have all := runs_seq prog _ _ 0 (89 + L + 36) (89 + L + 43) _ R7 _
        (runs_seq prog _ _ 0 (89 + L + 34) (89 + L + 36) _ R6 R7
          (runs_seq prog _ _ 0 (89 + L + 29) (89 + L + 34) _ Y2 R6
            (runs_seq prog _ _ 0 (89 + L) (89 + L + 29) _ R5 Y2
              (runs_seq prog _ _ 0 (88 + L) (89 + L) _ R4 R5
                (runs_seq prog _ _ 0 88 (88 + L) _ R3 R4
                  (runs_seq prog _ _ 0 83 88 _ M4 R3
                    (runs_seq prog _ _ 0 78 83 _ Y M4
                      (runs_seq prog _ _ 0 50 78 _ M3 Y
                        (runs_seq prog _ _ 0 45 50 _ U5 M3
                          (runs_seq prog _ _ 0 38 45 _ M2 U5
                            (runs_seq prog _ _ 0 33 38 _ U4 M2
                              (runs_seq prog _ _ 0 26 33 _ U3 U4
                                (runs_seq prog _ _ 0 19 26 _ U2 U3
                                  (runs_seq prog _ _ 0 12 19 _ M1 U2
                                    (runs_seq prog _ _ 0 7 12 x0 U1 M1 u1 hM1.1) u2) u3) u4) hM2.1) u5) hM3.1) hY.2.1)
                      hM4.1) hR3.1) c4) p5) hY2.2.1) q6) p7) l8
      have elen : 89 + L + 43 = prog.length := by
        show 89 + L + 43 = (List.map (shift 0) (Found.Pnp71.unencP 13 1) ++ _).length
        rw [Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len]
        show 89 + L + 43 = 7 + (5 + (7 + (7 + (7 + (5 + (7 + (5 + (28 + (5 + (5 + (L + (1 + (29 + (5 + (2 + 7)))))))))))))))
        generalize L = l
        lib_nat
      rw [elen] at all
      rw [res_of_runs prog _ t _ _ all ?_, f16]
      refine Nat.le_trans ?_ ht
      have k8 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp (tk K S) [])
      rw [revApp_len] at k8
      have k8' : costL D0 D1 (revApp (tk K S) []) <= K * (2 + 2) + 1 :=
        Nat.le_trans k8 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (tk_len K S)) 1)
      have lH : H.length <= m := len_rT_le m w s
      have t9 : Nx <= (w.length + 1) * (13 * m + 4 * m + 8) := by
        have a := hY.1
        rw [len_zs] at a
        exact a
      have t2 : 3 * (revApp w []).length + 1 <= 3 * w.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
      have t3 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [tr_len])
      have t4 : 4 * (tr m).length + 2 <= 4 * m + 2 := Nat.le_of_eq (by rw [tr_len])
      have t5 : 4 * (zs m).length + 2 <= 4 * m + 2 := Nat.le_of_eq (by rw [len_zs])
      have t6 : 3 * (revApp (zs m) []).length + 1 <= 3 * m + 1 := Nat.le_of_eq (by rw [len_revApp_nil, len_zs])
      have t8 : 3 * (revApp s []).length + 1 <= 3 * s.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
      have t10 : 3 * H.length + 1 <= 3 * m + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 lH) 1
      have t11 : 3 * (revApp H []).length + 1 <= 3 * m + 1 := by rw [len_revApp_nil]; exact t10
      have t15 : 3 * (tr n).length + 1 <= 3 * n + 1 := Nat.le_of_eq (by rw [tr_len])
      have A2 := Nat.add_le_add (Nat.le_refl (4 * w.length + 2)) t2
      have A3 := Nat.add_le_add A2 t3
      have A4 := Nat.add_le_add A3 t4
      have A5 := Nat.add_le_add A4 t5
      have A6 := Nat.add_le_add A5 t6
      have A7 := Nat.add_le_add A6 (Nat.le_refl (4 * s.length + 2))
      have A8 := Nat.add_le_add A7 t8
      have A9 := Nat.add_le_add A8 t9
      have A10 := Nat.add_le_add A9 t10
      have A11 := Nat.add_le_add A10 t11
      have A12 := Nat.add_le_add A11 (Nat.le_refl (Found.Pnp36.ecost b n))
      have A13 := Nat.add_le_add A12 (Nat.le_refl 1)
      have A14 := Nat.add_le_add A13 hY2.1
      have A15 := Nat.add_le_add A14 t15
      have A16 := Nat.add_le_add A15 (Nat.le_refl 2)
      exact Nat.add_le_add A16 k8'

/-! ## The hash law with unbounded advice -/

def HashLawU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D2 : M.Prog => Exists fun b2 : PE =>
    forall n m s a w, s.length <= pe c n -> m <= pe c n -> w.length <= pe c n ->
      Found.Owf3.acc M D2 (pe b2 n) (encA (encSn n m s a) w) = Found.Owf3.acc M D (pe b n) (encA a (s ++ rT m w s))

def ad (u v : PE) : PE := .add u v
def mu (u v : PE) : PE := .mul u v
def K (k : Nat) : PE := .c k

def rH (c b : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad
    (ad (mu (K 4) c) (K 2)) (ad (mu (K 3) c) (K 1))) (ad (mu (K 4) .x) (K 2))) (ad (mu (K 4) c) (K 2)))
    (ad (mu (K 4) c) (K 2))) (ad (mu (K 3) c) (K 1))) (ad (mu (K 4) c) (K 2))) (ad (mu (K 3) c) (K 1)))
    (mu (ad c (K 1)) (ad (ad (mu (K 13) c) (mu (K 4) c)) (K 8)))) (ad (mu (K 3) c) (K 1))) (ad (mu (K 3) c) (K 1)))
    (Found.Pnp42.ecP b)) (K 1)) (ad (mu (K 10) (ad b (K 1))) (K 7))) (ad (mu (K 3) .x) (K 1))) (K 2))
    (ad (mu (ad b (K 1)) (ad (K 2) (K 2))) (K 1))

theorem rH_pe (c b : PE) (n : Nat) :
    pe (rH c b) n = hsB (pe c n) (pe c n) (pe c n) n (pe b n + 1) (Found.Pnp36.ecost b n) := by
  unfold hsB
  rw [← Found.Pnp42.ecP_pe n b]
  rfl

theorem hsB_mono (W W' S S' m m' n K E : Nat) (hW : W <= W') (hS : S <= S') (hm : m <= m') :
    hsB W S m n K E <= hsB W' S' m' n K E := by
  unfold hsB
  have l4 : forall u v : Nat, u <= v -> 4 * u + 2 <= 4 * v + 2 := fun u v h => Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 2
  have l3 : forall u v : Nat, u <= v -> 3 * u + 1 <= 3 * v + 1 := fun u v h => Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (l4 W W' hW) (l3 W W' hW))
    (Nat.le_refl _)) (l4 m m' hm)) (l4 m m' hm)) (l3 m m' hm)) (l4 S S' hS)) (l3 S S' hS))
    (Nat.mul_le_mul (Nat.add_le_add_right hW 1) (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 13 hm)
      (Nat.mul_le_mul_left 4 hm)) 8))) (l3 m m' hm)) (l3 m m' hm)) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _))
    (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)

theorem hash_law_u (c : PE) : HashLawU RMF (fun a u => enc u a) encSu c := by
  intro D b
  refine Exists.intro ([HS b] ++ [Found.Owf132.CompN D b])
    (Exists.intro (Found.Owf139.preB (rH c b) (.add b (.c 1)) b D.length) ?_)
  intro n m s a w hs hm hw
  let S := enc (s ++ rT m w s) a
  have h1 := Found.Owf139.pre_acc [HS b] (rH c b) (.add b (.c 1)) (fun _ => tk (pe b n + 1) S)
    (fun n' z => n' = n /\ z = enc w (encSu n m s a))
    (fun n' z hz => by
      cases hz with
      | intro e1 e2 =>
        rw [e1, e2]
        have hres := hs_res b n m s a w (pe (rH c b) n) (by rw [rH_pe]; exact hsB_mono _ _ _ _ _ _ _ _ _ hw hs hm)
        show Found.Owf124.pick (resRM (HS b) (pe (rH c b) n) (enc w (encSu n m s a))) (frun [] _) none = _
        rw [hres]
        rfl)
    (fun n' z hz => by cases hz with | intro e1 _ => rw [e1]; exact tk_len _ _)
    D b n (enc w (encSu n m s a)) (And.intro rfl rfl)
  refine h1.trans ?_
  exact Found.Owf141.acc_local D (pe b n) _ S (tk_tk _ S)

end Found.Owf148

#print axioms Found.Owf148.mvR
#print axioms Found.Owf148.unR
#print axioms Found.Owf148.byR
#print axioms Found.Owf148.hs_res
#print axioms Found.Owf148.rH_pe
#print axioms Found.Owf148.hsB_mono
#print axioms Found.Owf148.hash_law_u
