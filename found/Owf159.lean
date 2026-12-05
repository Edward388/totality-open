/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 159. found/Owf159 -- the stage of the regular law (T332L, the run laws, 5).

    * RS b: one stage reading
        enc z (enc (1^N) (enc (1^K) (enc (rev P) (enc (rev s1) (enc (1^n) (enc [] (enc [] a)))))))
      and writing enc (1^N) (enc (tk (pe b N + 1) (enc W a)) (1^n)) with
      W = P ++ ((tk K z ++ s1) ++ dp K z) (Owf37.tk, Owf37.dp), within rsB steps
      (rs_res); the cost depends on |z|, |P|, |s1|, K, n, N and pe b N only.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf158

namespace Found.Owf159

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev revApp_len res_of_runs app_nil')
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (regs_of)
open Found.Owf133 (pushI pushL loopF costL)
open Found.Owf134 (loopP lpAt_of revApp_app)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other revApp_tr revDbl_tr tr_len)
open Found.Owf140 (uo_X uo_S uo_o)
open Found.Owf142 (STR c1_run)
open Found.Owf143 (CB s_eq)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR byR)
open Found.Owf158 (CMg cmg_run)
open Found.Owf37 (tk dp tk_dp len_app)

theorem mvG (prog : List Ins) (o r s : Nat) (hf : Frag prog o (move r s)) (hrs : Nat.beq r s = false)
    (l m : List Bool) (x : Nat -> List Bool) (hr : x r = l) (hs : x s = m) :
    Exists fun y => Runs prog (3 * l.length + 1) o x (o + 5) y /\ y s = revApp l m /\ y r = [] /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i) :=
  have mm := frag_move_run prog o r s hf hrs l m x hr hs
  Exists.intro (fun i => (run prog (3 * l.length + 1) (Cfg.mk o x)).regs i)
    (And.intro (regs_of prog _ _ _ x mm.1) (And.intro mm.2.2.1 (And.intro mm.2.1 mm.2.2.2)))

theorem tkdp_len (k : Nat) (z : List Bool) : (tk k z).length + (dp k z).length = z.length := by
  have h := congrArg List.length (tk_dp k z)
  rw [len_app] at h
  exact h

def encRS (N K n : Nat) (P s1 a : List Bool) : List Bool :=
  enc (tr N) (enc (tr K) (enc (revApp P []) (enc (revApp s1 []) (enc (tr n) (enc [] (enc [] a))))))

def RS (b : PE) : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((move 1 7).map (shift 7) ++
  ((Found.Pnp71.unencP 13 2).map (shift 12) ++ ((Found.Pnp71.unencP 13 11).map (shift 19) ++
  ((Found.Pnp71.unencP 13 9).map (shift 26) ++ ((Found.Pnp71.unencP 13 8).map (shift 33) ++
  ((Found.Pnp71.unencP 13 12).map (shift 40) ++ ((move 9 10).map (shift 47) ++ ((CMg 11 7 10).map (shift 52) ++
  ((move 8 10).map (shift 58) ++ ((move 7 10).map (shift 63) ++ ((move 10 4).map (shift 68) ++
  ((CB b).map (shift 73) ++ ([Ins.push 3 true] ++
  (STR.map (shift (74 + (CB b).length)) ++ ((move 12 16).map (shift (74 + (CB b).length + 29)) ++
  (pushI TT ++ ((loopP 5 D0 D1).map (shift (74 + (CB b).length + 36)) ++
  (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + (CB b).length + 45))))))))))))))))))))

def rsB (Z P S K n N Kb E : Nat) : Nat :=
  (4 * Z + 2) + (3 * Z + 1) + (4 * N + 2) + (4 * K + 2) + (4 * P + 2) + (4 * S + 2) + (4 * n + 2) + (3 * P + 1) +
    (4 * K + 2) + (3 * S + 1) + (3 * Z + 1) + (3 * (P + (S + Z)) + 1) + E + 1 + (10 * Kb + 7) + (3 * n + 1) + 2 +
    (Kb * (2 + 2) + 1) + 2 + (N * (2 + 2) + 1)

theorem w_rev (P s1 u v : List Bool) :
    revApp v (revApp s1 (revApp u (revApp P []))) = revApp (P ++ ((u ++ s1) ++ v)) [] := by
  rw [revApp_app, revApp_app, revApp_app]

theorem rs_res (b : PE) (N K n : Nat) (P s1 a z : List Bool) (t : Nat)
    (ht : rsB z.length P.length s1.length K n N (pe b N + 1) (Found.Pnp36.ecost b N) <= t) :
    resRM (RS b) t (enc z (encRS N K n P s1 a)) =
      some (enc (tr N) (enc (tk (pe b N + 1) (enc (P ++ ((tk K z ++ s1) ++ dp K z)) a)) (tr n))) := by
  let Kb := pe b N + 1
  let W := P ++ ((tk K z ++ s1) ++ dp K z)
  let S := enc W a
  let prog := RS b
  let L := (CB b).length
  let E6 := enc ([] : List Bool) (enc [] a)
  let E5 := enc (tr n) E6
  let E4 := enc (revApp s1 []) E5
  let E3 := enc (revApp P []) E4
  let E2 := enc (tr K) E3
  let E1 := enc (tr N) E2
  let x0 := inpR (enc z E1)
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1' := sub_app_l _ _ _ _ r0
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
  have r10 := sub_app_r _ _ _ _ r9
  have s11 := sub_app_l _ _ _ _ r10
  have r11 : Sub prog 73 ((CB b).map (shift 73) ++ ([Ins.push 3 true] ++
    (STR.map (shift (74 + L)) ++ ((move 12 16).map (shift (74 + L + 29)) ++
    (pushI TT ++ ((loopP 5 D0 D1).map (shift (74 + L + 36)) ++
    (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45))))))))) := sub_app_r _ _ _ _ r10
  have f0 : Frag prog 0 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s0
  have f1 : Frag prog 7 (move 1 7) := sub_frag _ _ _ s1'
  have f2 : Frag prog 12 (Found.Pnp71.unencP 13 2) := sub_frag _ _ _ s2
  have f3 : Frag prog 19 (Found.Pnp71.unencP 13 11) := sub_frag _ _ _ s3
  have f4 : Frag prog 26 (Found.Pnp71.unencP 13 9) := sub_frag _ _ _ s4
  have f5 : Frag prog 33 (Found.Pnp71.unencP 13 8) := sub_frag _ _ _ s5
  have f6 : Frag prog 40 (Found.Pnp71.unencP 13 12) := sub_frag _ _ _ s6
  have f7 : Frag prog 47 (move 9 10) := sub_frag _ _ _ s7
  have f8 : Frag prog 52 (CMg 11 7 10) := sub_frag _ _ _ s8
  have f9 : Frag prog 58 (move 8 10) := sub_frag _ _ _ s9
  have f10 : Frag prog 63 (move 7 10) := sub_frag _ _ _ s10
  have f11 : Frag prog 68 (move 10 4) := sub_frag _ _ _ s11
  have s12 : Sub prog 73 ((CB b).map (shift 73)) := sub_app_l _ _ _ _ r11
  have r12 : Sub prog (73 + L) ([Ins.push 3 true] ++
    (STR.map (shift (74 + L)) ++ ((move 12 16).map (shift (74 + L + 29)) ++
    (pushI TT ++ ((loopP 5 D0 D1).map (shift (74 + L + 36)) ++
    (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45)))))))) := by
    have a := sub_app_r _ _ _ _ r11
    have e : (List.map (shift 73) (CB b)).length = L := Found.Owf130.map_len _ _
    rw [e] at a
    exact a
  have s13 := sub_app_l _ _ _ _ r12
  have r13 : Sub prog (74 + L) (STR.map (shift (74 + L)) ++ ((move 12 16).map (shift (74 + L + 29)) ++
    (pushI TT ++ ((loopP 5 D0 D1).map (shift (74 + L + 36)) ++
    (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45))))))) := by
    have a := sub_app_r prog (73 + L) [Ins.push 3 true] _ r12
    have e : 73 + L + [Ins.push 3 true].length = 74 + L := Nat.add_right_comm 73 L 1
    rw [e] at a
    exact a
  have s14 := sub_app_l _ _ _ _ r13
  have r14 : Sub prog (74 + L + 29) ((move 12 16).map (shift (74 + L + 29)) ++
    (pushI TT ++ ((loopP 5 D0 D1).map (shift (74 + L + 36)) ++
    (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45)))))) := sub_app_r prog (74 + L) (STR.map (shift (74 + L))) _ r13
  have s15 := sub_app_l _ _ _ _ r14
  have r15 : Sub prog (74 + L + 34) (pushI TT ++ ((loopP 5 D0 D1).map (shift (74 + L + 36)) ++
    (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45))))) :=
    sub_app_r prog (74 + L + 29) ((move 12 16).map (shift (74 + L + 29))) _ r14
  have s16 := sub_app_l _ _ _ _ r15
  have r16 : Sub prog (74 + L + 36) ((loopP 5 D0 D1).map (shift (74 + L + 36)) ++
    (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45)))) := sub_app_r prog (74 + L + 34) (pushI TT) _ r15
  have s17 : Sub prog (74 + L + 36) ((loopP 5 D0 D1).map (shift (74 + L + 36))) := sub_app_l _ _ _ _ r16
  have r17 : Sub prog (74 + L + 43) (pushI TT ++ (loopP 2 D0 D1).map (shift (74 + L + 45))) :=
    sub_app_r prog (74 + L + 36) ((loopP 5 D0 D1).map (shift (74 + L + 36))) _ r16
  have s18 := sub_app_l _ _ _ _ r17
  have s19 : Sub prog (74 + L + 45) ((loopP 2 D0 D1).map (shift (74 + L + 45))) := sub_app_r prog (74 + L + 43) (pushI TT) _ r17
  -- unpack z onto 7
  have u1 := unR prog 0 1 f0 rfl z E1 x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 1 x0 z E1
  have a1 : U1 1 = revApp z [] := (uo_X 13 1 x0 z _).trans (congrArg (revApp z) (inp_other _ 1 rfl))
  have a13 : U1 13 = E1 := uo_S 13 1 rfl x0 z _
  have z1 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> U1 i = [] := fun i h1 h13 =>
    (uo_o 13 1 i h1 h13 x0 z _).trans (inp_other _ i h13)
  obtain ⟨M1, hM1⟩ := mvR prog 7 1 7 f1 rfl (revApp z []) U1 a1 (z1 7 rfl rfl)
  have b7 : M1 7 = z := hM1.2.1.trans (rev_rev z)
  have b13 : M1 13 = E1 := (hM1.2.2.2 13 rfl rfl).trans a13
  have zM1 : forall i, Nat.beq i 7 = false -> Nat.beq i 13 = false -> M1 i = [] := fun i h7 h13 =>
    byR M1 1 hM1.2.2.1 i (fun h1 => (hM1.2.2.2 i h1 h7).trans (z1 i h1 h13))
  -- 1^N onto 2
  have u2 := unR prog 12 2 f2 rfl (tr N) E2 M1 b13
  let U2 := Found.Pnp71.unOut 13 2 M1 (tr N) E2
  have c2 : U2 2 = tr N := (uo_X 13 2 M1 (tr N) _).trans (by rw [zM1 2 rfl rfl]; exact revApp_tr N)
  have c13 : U2 13 = E2 := uo_S 13 2 rfl M1 _ _
  have c7 : U2 7 = z := (uo_o 13 2 7 rfl rfl M1 _ _).trans b7
  have zU2 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 13 = false -> U2 i = [] :=
    fun i h2 h7 h13 => (uo_o 13 2 i h2 h13 M1 _ _).trans (zM1 i h7 h13)
  -- 1^K onto 11
  have u3 := unR prog 19 11 f3 rfl (tr K) E3 U2 c13
  let U3 := Found.Pnp71.unOut 13 11 U2 (tr K) E3
  have d11 : U3 11 = tr K := (uo_X 13 11 U2 (tr K) _).trans (by rw [zU2 11 rfl rfl rfl]; exact revApp_tr K)
  have d13 : U3 13 = E3 := uo_S 13 11 rfl U2 _ _
  have d2 : U3 2 = tr N := (uo_o 13 11 2 rfl rfl U2 _ _).trans c2
  have d7 : U3 7 = z := (uo_o 13 11 7 rfl rfl U2 _ _).trans c7
  have zU3 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 11 = false -> Nat.beq i 13 = false ->
      U3 i = [] := fun i h2 h7 h11 h13 => (uo_o 13 11 i h11 h13 U2 _ _).trans (zU2 i h2 h7 h13)
  -- P onto 9
  have u4 := unR prog 26 9 f4 rfl (revApp P []) E4 U3 d13
  let U4 := Found.Pnp71.unOut 13 9 U3 (revApp P []) E4
  have e9 : U4 9 = P := (uo_X 13 9 U3 _ _).trans (by rw [zU3 9 rfl rfl rfl rfl]; exact rev_rev P)
  have e13 : U4 13 = E4 := uo_S 13 9 rfl U3 _ _
  have kU4 : forall i, Nat.beq i 9 = false -> Nat.beq i 13 = false -> U4 i = U3 i := fun i h9 h13 => uo_o 13 9 i h9 h13 U3 _ _
  -- s1 onto 8
  have u5 := unR prog 33 8 f5 rfl (revApp s1 []) E5 U4 e13
  let U5 := Found.Pnp71.unOut 13 8 U4 (revApp s1 []) E5
  have g8 : U5 8 = s1 := (uo_X 13 8 U4 _ _).trans (by rw [kU4 8 rfl rfl, zU3 8 rfl rfl rfl rfl]; exact rev_rev s1)
  have g13 : U5 13 = E5 := uo_S 13 8 rfl U4 _ _
  have kU5 : forall i, Nat.beq i 8 = false -> Nat.beq i 13 = false -> U5 i = U4 i := fun i h8 h13 => uo_o 13 8 i h8 h13 U4 _ _
  -- 1^n onto 12
  have u6 := unR prog 40 12 f6 rfl (tr n) E6 U5 g13
  let U6 := Found.Pnp71.unOut 13 12 U5 (tr n) E6
  have k6 : forall i, Nat.beq i 12 = false -> Nat.beq i 13 = false -> U6 i = U5 i := fun i h12 h13 => uo_o 13 12 i h12 h13 U5 _ _
  have h12 : U6 12 = tr n := (uo_X 13 12 U5 _ _).trans (by
    rw [kU5 12 rfl rfl, kU4 12 rfl rfl, zU3 12 rfl rfl rfl rfl]; exact revApp_tr n)
  have h13 : U6 13 = E6 := uo_S 13 12 rfl U5 _ _
  have kU6 : forall i, Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false ->
      U6 i = U3 i := fun i h8 h9 h12 h13 => (k6 i h12 h13).trans ((kU5 i h8 h13).trans (kU4 i h9 h13))
  have h8 : U6 8 = s1 := (k6 8 rfl rfl).trans g8
  have h9 : U6 9 = P := (k6 9 rfl rfl).trans ((kU5 9 rfl rfl).trans e9)
  have h2 : U6 2 = tr N := (kU6 2 rfl rfl rfl rfl).trans d2
  have h7 : U6 7 = z := (kU6 7 rfl rfl rfl rfl).trans d7
  have h11 : U6 11 = tr K := (kU6 11 rfl rfl rfl rfl).trans d11
  have zU6 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false ->
      Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false -> U6 i = [] :=
    fun i h2 h7 h8 h9 h11 h12 h13 => (kU6 i h8 h9 h12 h13).trans (zU3 i h2 h7 h11 h13)
  -- P onto 10
  obtain ⟨M2, hM2⟩ := mvR prog 47 9 10 f7 rfl P U6 h9 (zU6 10 rfl rfl rfl rfl rfl rfl rfl)
  have kM2 : forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> M2 i = U6 i := hM2.2.2.2
  have zM2 : forall i, Nat.beq i 2 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 10 = false ->
      Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false -> M2 i = [] :=
    fun i h2 h7 h8 h10 h11 h12 h13 =>
      byR M2 9 hM2.2.2.1 i (fun h9 => (kM2 i h9 h10).trans (zU6 i h2 h7 h8 h9 h11 h12 h13))
  -- first K bits of z onto 10
  obtain ⟨Nc, Rc, hRc⟩ := cmg_run prog 52 11 7 10 f8 rfl rfl rfl K z M2 ((kM2 11 rfl rfl).trans h11)
    ((kM2 7 rfl rfl).trans h7)
  have kRc : forall i, Nat.beq i 11 = false -> Nat.beq i 7 = false -> Nat.beq i 10 = false -> Rc i = M2 i := hRc.2.2.2.2
  have q10 : Rc 10 = revApp (tk K z) (revApp P []) := hRc.2.2.1.trans (by rw [hM2.2.1])
  -- s1 onto 10
  obtain ⟨M3, hM3⟩ := mvG prog 58 8 10 f9 rfl s1 _ Rc ((kRc 8 rfl rfl rfl).trans ((kM2 8 rfl rfl).trans h8)) q10
  -- the rest of z onto 10
  obtain ⟨M4, hM4⟩ := mvG prog 63 7 10 f10 rfl (dp K z) _ M3 ((hM3.2.2.2 7 rfl rfl).trans hRc.2.2.2.1) hM3.2.1
  have q4 : M4 10 = revApp W [] := hM4.2.1.trans (w_rev P s1 (tk K z) (dp K z))
  -- W onto 4
  have kM4 : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 10 = false -> Nat.beq i 11 = false ->
      M4 i = M2 i := fun i h7 h8 h10 h11 =>
    (hM4.2.2.2 i h7 h10).trans ((hM3.2.2.2 i h8 h10).trans (kRc i h11 h7 h10))
  obtain ⟨R3, hR3⟩ := mvR prog 68 10 4 f11 rfl (revApp W []) M4 q4
    ((kM4 4 rfl rfl rfl rfl).trans (zM2 4 rfl rfl rfl rfl rfl rfl rfl))
  have x4 : R3 4 = W := hR3.2.1.trans (rev_rev W)
  have kR : forall i, Nat.beq i 4 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 10 = false ->
      Nat.beq i 11 = false -> R3 i = M2 i := fun i h4 h7 h8 h10 h11 => (hR3.2.2.2 i h10 h4).trans (kM4 i h7 h8 h10 h11)
  have x13 : R3 13 = E6 := (kR 13 rfl rfl rfl rfl rfl).trans ((kM2 13 rfl rfl).trans h13)
  have x2 : R3 2 = tr N := (kR 2 rfl rfl rfl rfl rfl).trans ((kM2 2 rfl rfl).trans h2)
  have x12 : R3 12 = tr n := (kR 12 rfl rfl rfl rfl rfl).trans ((kM2 12 rfl rfl).trans h12)
  have xO : forall i, Nat.beq i 2 = false -> Nat.beq i 4 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false ->
      Nat.beq i 10 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false -> R3 i = [] :=
    fun i h2 h4 h7 h8 h10 h11 h12 h13 => (kR i h4 h7 h8 h10 h11).trans (zM2 i h2 h7 h8 h10 h11 h12 h13)
  -- the counter: pe b N ones on 3
  have hpre : Found.Pnp36.Pre 6 2 N 20 R3 := by
    refine And.intro (xO 6 rfl rfl rfl rfl rfl rfl rfl rfl) (And.intro x2 (fun i hi => ?_))
    have g : forall j, j < 20 -> Nat.beq i j = false := fun j hj => Found.Pnp56.beq_gt _ _ (Nat.lt_of_lt_of_le hj hi)
    exact xO i (g 2 (Nat.le_add_right 3 17)) (g 4 (Nat.le_add_right 5 15)) (g 7 (Nat.le_add_right 8 12))
      (g 8 (Nat.le_add_right 9 11)) (g 10 (Nat.le_add_right 11 9)) (g 11 (Nat.le_add_right 12 8))
      (g 12 (Nat.le_add_right 13 7)) (g 13 (Nat.le_add_right 14 6))
  have c4 := Found.Pnp36.comp_run 6 2 prog N rfl b 3 20 73 R3 (sub_frag _ _ _ s12) hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [xO 3 rfl rfl rfl rfl rfl rfl rfl rfl, app_nil'] at c4
  let R4 := upd R3 3 (tr (pe b N))
  have p5 := Found.Pnp70.run1_push prog (73 + L) 3 true (s13 0 _ rfl) R4
  have e5 : 73 + L + 1 = 74 + L := Nat.add_right_comm 73 L 1
  rw [e5] at p5
  let R5 := upd R4 3 (true :: R4 3)
  have y3 : R5 3 = tr Kb := by
    show upd R4 3 (true :: upd R3 3 (tr (pe b N)) 3) 3 = _
    rw [upd_same, upd_same]
    rfl
  have y13 : R5 13 = enc [] (enc [] a) := x13
  have y4 : R5 4 = W := x4
  have y5 : R5 5 = [] := xO 5 rfl rfl rfl rfl rfl rfl rfl rfl
  have y2 : R5 2 = tr N := x2
  have y12 : R5 12 = tr n := x12
  have y16 : R5 16 = [] := xO 16 rfl rfl rfl rfl rfl rfl rfl rfl
  -- the stream
  cases c1_run prog (74 + L) (sub_frag _ _ _ s14) W (enc [] a) [] Kb R5 y13 y3 y4 with
  | intro Ns hN =>
    cases hN with
    | intro Y2 hY2 =>
      have z5 : Y2 5 = revApp (Found.Owf141.tk Kb S) [] := by
        rw [hY2.2.2.1, y5, s_eq, app_nil']
        rfl
      have z2 : Y2 2 = tr N := (hY2.2.2.2 2 rfl rfl rfl rfl).trans y2
      have z12 : Y2 12 = tr n := (hY2.2.2.2 12 rfl rfl rfl rfl).trans y12
      have z16 : Y2 16 = [] := (hY2.2.2.2 16 rfl rfl rfl rfl).trans y16
      obtain ⟨R6, hR6⟩ := mvR prog (74 + L + 29) 12 16 (sub_frag _ _ _ s15) rfl (tr n) Y2 z12 z16
      have w16 : R6 16 = tr n := hR6.2.1.trans (revApp_tr n)
      have w5 : R6 5 = revApp (Found.Owf141.tk Kb S) [] := (hR6.2.2.2 5 rfl rfl).trans z5
      have w2 : R6 2 = tr N := (hR6.2.2.2 2 rfl rfl).trans z2
      have e34 : 74 + L + 29 + 5 = 74 + L + 34 := rfl
      have p7 : Runs prog 2 (74 + L + 34) R6 (74 + L + 36) (pushL TT R6) := Found.Owf133.pushes_run prog TT _ R6 s16
      let R7 := pushL TT R6
      have l8 : Runs prog (costL D0 D1 (revApp (Found.Owf141.tk Kb S) [])) (74 + L + 36) R7 (74 + L + 43)
          (loopF 5 D0 D1 (revApp (Found.Owf141.tk Kb S) []) R7) :=
        Found.Owf133.loop_run prog (74 + L + 36) 5 D0 D1 (lpAt_of prog _ 5 D0 D1 s17)
          (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R7
          ((tt_other R6 5 rfl).trans w5)
      let R8 := loopF 5 D0 D1 (revApp (Found.Owf141.tk Kb S) []) R7
      have f16 : R8 16 = enc (Found.Owf141.tk Kb S) (tr n) := by
        show loopF 5 D0 D1 (revApp (Found.Owf141.tk Kb S) []) R7 16 = _
        rw [dbl16 5 rfl, Found.Owf133.revDbl_eq]
        show dbl (Found.Owf141.tk Kb S) ++ pushL TT R6 16 = _
        rw [tt_val, w16]
        rfl
      have f2 : R8 2 = tr N :=
        (Found.Owf133.loopF_other 5 D0 D1 2 rfl (And.intro rfl (And.intro rfl True.intro))
          (And.intro rfl (And.intro rfl True.intro)) _ R7).trans ((tt_other R6 2 rfl).trans w2)
      have p9 : Runs prog 2 (74 + L + 43) R8 (74 + L + 45) (pushL TT R8) := Found.Owf133.pushes_run prog TT _ R8 s18
      let R9 := pushL TT R8
      have l10 : Runs prog (costL D0 D1 (tr N)) (74 + L + 45) R9 (74 + L + 52) (loopF 2 D0 D1 (tr N) R9) :=
        Found.Owf133.loop_run prog (74 + L + 45) 2 D0 D1 (lpAt_of prog _ 2 D0 D1 s19)
          (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R9
          ((tt_other R8 2 rfl).trans f2)
      have g16 : loopF 2 D0 D1 (tr N) R9 16 = enc (tr N) (enc (Found.Owf141.tk Kb S) (tr n)) := by
        rw [dbl16 2 rfl, revDbl_tr]
        show dbl (tr N) ++ pushL TT R8 16 = _
        rw [tt_val, f16]
        rfl
      have all := runs_seq prog _ _ 0 (74 + L + 45) (74 + L + 52) _ R9 _
        (runs_seq prog _ _ 0 (74 + L + 43) (74 + L + 45) _ R8 R9
        (runs_seq prog _ _ 0 (74 + L + 36) (74 + L + 43) _ R7 R8
        (runs_seq prog _ _ 0 (74 + L + 34) (74 + L + 36) _ R6 R7
          (runs_seq prog _ _ 0 (74 + L + 29) (74 + L + 34) _ Y2 R6
            (runs_seq prog _ _ 0 (74 + L) (74 + L + 29) _ R5 Y2
              (runs_seq prog _ _ 0 (73 + L) (74 + L) _ R4 R5
                (runs_seq prog _ _ 0 73 (73 + L) _ R3 R4
                  (runs_seq prog _ _ 0 68 73 _ M4 R3
                    (runs_seq prog _ _ 0 63 68 _ M3 M4
                      (runs_seq prog _ _ 0 58 63 _ Rc M3
                        (runs_seq prog _ _ 0 52 58 _ M2 Rc
                          (runs_seq prog _ _ 0 47 52 _ U6 M2
                            (runs_seq prog _ _ 0 40 47 _ U5 U6
                              (runs_seq prog _ _ 0 33 40 _ U4 U5
                                (runs_seq prog _ _ 0 26 33 _ U3 U4
                                  (runs_seq prog _ _ 0 19 26 _ U2 U3
                                    (runs_seq prog _ _ 0 12 19 _ M1 U2
                                      (runs_seq prog _ _ 0 7 12 x0 U1 M1 u1 hM1.1) u2) u3) u4) u5) u6) hM2.1)
                          hRc.2.1) hM3.1) hM4.1) hR3.1) c4) p5) hY2.2.1) hR6.1) p7) l8) p9) l10
      have elen : 74 + L + 52 = prog.length := by
        show 74 + L + 52 = (List.map (shift 0) (Found.Pnp71.unencP 13 1) ++ _).length
        rw [Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len,
          Found.Owf130.map_len, Found.Owf130.map_len]
        show 74 + L + 52 = 7 + (5 + (7 + (7 + (7 + (7 + (7 + (5 + (6 + (5 + (5 + (5 + (L + (1 + (29 + (5 + (2 +
          (7 + (2 + 7))))))))))))))))))
        generalize L = l
        lib_nat
      rw [elen] at all
      show resRM prog t (enc z E1) = _
      rw [res_of_runs prog _ t _ _ all ?_, g16, Found.Owf158.tk_eq]
      refine Nat.le_trans ?_ ht
      have k8 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp (Found.Owf141.tk Kb S) [])
      rw [revApp_len] at k8
      have k8' : costL D0 D1 (revApp (Found.Owf141.tk Kb S) []) <= Kb * (2 + 2) + 1 :=
        Nat.le_trans k8 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Found.Owf143.tk_len Kb S)) 1)
      have k10 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr N)
      rw [tr_len] at k10
      have lz := tkdp_len K z
      have ldp : (dp K z).length <= z.length := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq lz)
      have lW : (revApp W []).length = P.length + (s1.length + z.length) := by
        rw [len_revApp_nil]
        show (P ++ ((tk K z ++ s1) ++ dp K z)).length = _
        rw [len_app, len_app, len_app, ← lz]
        generalize (tk K z).length = u
        generalize (dp K z).length = v
        lib_nat
      have t2 : 3 * (revApp z []).length + 1 <= 3 * z.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
      have t3 : 4 * (tr N).length + 2 <= 4 * N + 2 := Nat.le_of_eq (by rw [tr_len])
      have t4 : 4 * (tr K).length + 2 <= 4 * K + 2 := Nat.le_of_eq (by rw [tr_len])
      have t5 : 4 * (revApp P []).length + 2 <= 4 * P.length + 2 := Nat.le_of_eq (by rw [len_revApp_nil])
      have t6 : 4 * (revApp s1 []).length + 2 <= 4 * s1.length + 2 := Nat.le_of_eq (by rw [len_revApp_nil])
      have t7 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [tr_len])
      have t11 : 3 * (dp K z).length + 1 <= 3 * z.length + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 ldp) 1
      have t12 : 3 * (revApp W []).length + 1 <= 3 * (P.length + (s1.length + z.length)) + 1 := Nat.le_of_eq (by rw [lW])
      have t16 : 3 * (tr n).length + 1 <= 3 * n + 1 := Nat.le_of_eq (by rw [tr_len])
      have A2 := Nat.add_le_add (Nat.le_refl (4 * z.length + 2)) t2
      have A3 := Nat.add_le_add A2 t3
      have A4 := Nat.add_le_add A3 t4
      have A5 := Nat.add_le_add A4 t5
      have A6 := Nat.add_le_add A5 t6
      have A7 := Nat.add_le_add A6 t7
      have A8 := Nat.add_le_add A7 (Nat.le_refl (3 * P.length + 1))
      have A9 := Nat.add_le_add A8 hRc.1
      have A10 := Nat.add_le_add A9 (Nat.le_refl (3 * s1.length + 1))
      have A11 := Nat.add_le_add A10 t11
      have A12 := Nat.add_le_add A11 t12
      have A13 := Nat.add_le_add A12 (Nat.le_refl (Found.Pnp36.ecost b N))
      have A14 := Nat.add_le_add A13 (Nat.le_refl 1)
      have A15 := Nat.add_le_add A14 hY2.1
      have A16 := Nat.add_le_add A15 t16
      have A17 := Nat.add_le_add A16 (Nat.le_refl 2)
      have A18 := Nat.add_le_add A17 k8'
      have A19 := Nat.add_le_add A18 (Nat.le_refl 2)
      exact Nat.add_le_add A19 k10

end Found.Owf159

#print axioms Found.Owf159.mvG
#print axioms Found.Owf159.tkdp_len
#print axioms Found.Owf159.w_rev
#print axioms Found.Owf159.rs_res
