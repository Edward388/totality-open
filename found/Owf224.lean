/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 224. found/Owf224 -- a stage computing the block XOR rT (T332L, the general
  generator, P5b 10).

  RTS reads enc (1^m) (enc w (enc s [])), puts w on 7 and s on 8, makes 0^m on 9 and 1^m on 12
  in one loop, runs the hash block HX (Owf147; register 9 becomes hF m 0^m w s = rT m w s,
  Owf146.hF_rT) and moves 9 to the output in two moves.
    * zs_snoc, cst_val: the constant-push loop;
    * rts_res, rtsB; cf_rT: CompF of (m, w, s) to rT m w s;
    * rt1_ip: rT 1 w r = [ip w r] when |w| = |r|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf223

namespace Found.Owf224

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf19 (xorL ip)
open Found.Owf20 (rT zs)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushL loopF costL loop_run cost_le selA)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf146 (hF_rT len_zs len_rT_le)
open Found.Owf147 (HX hx_run len_revApp_nil tr_len tr_snoc)
open Found.Owf148 (mvR)
open Found.Owf187 (compR_stage)
open Found.Owf219 (fE sE fE_enc sE_enc CompF)

theorem zs_snoc : forall (k : Nat) (m : List Bool), zs k ++ false :: m = false :: (zs k ++ m)
  | 0, _ => rfl
  | k + 1, m => congrArg (false :: ·) (zs_snoc k m)

def ZA : List (Nat × Bool) := [(9, false), (12, true)]

theorem cst_val : forall (l : List Bool) (x : Nat -> List Bool),
    loopF 1 ZA ZA l x 9 = zs l.length ++ x 9 /\ loopF 1 ZA ZA l x 12 = tr l.length ++ x 12 /\
    (forall i, Nat.beq i 1 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> loopF 1 ZA ZA l x i = x i)
  | [], _ => And.intro rfl (And.intro rfl (fun _ _ _ _ => rfl))
  | b :: l, x => by
    have a := cst_val l (pushL ZA (upd x 1 l))
    have e : loopF 1 ZA ZA (b :: l) x = loopF 1 ZA ZA l (pushL ZA (upd x 1 l)) := by
      cases b <;> rfl
    have p1 : pushL ZA (upd x 1 l) 9 = false :: x 9 := by
      show upd (upd (upd x 1 l) 9 (false :: upd x 1 l 9)) 12 (true :: upd (upd x 1 l) 9 (false :: upd x 1 l 9) 12) 9 = _
      rw [upd_other _ 12 9 _ rfl, upd_same, upd_other x 1 9 l rfl]
    have p2 : pushL ZA (upd x 1 l) 12 = true :: x 12 := by
      show upd (upd (upd x 1 l) 9 (false :: upd x 1 l 9)) 12 (true :: upd (upd x 1 l) 9 (false :: upd x 1 l 9) 12) 12 = _
      rw [upd_same, upd_other _ 9 12 _ rfl, upd_other x 1 12 l rfl]
    rw [e]
    refine And.intro ((a.1.trans ?_)) (And.intro (a.2.1.trans ?_) ?_)
    · rw [p1]
      exact zs_snoc _ _
    · rw [p2]
      exact tr_snoc _ _
    · intro i h1 h9 h12
      rw [a.2.2 i h1 h9 h12]
      show upd (upd (upd x 1 l) 9 _) 12 _ i = x i
      rw [upd_other _ 12 i _ h12, upd_other _ 9 i _ h9, upd_other x 1 i l h1]

def RTS : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
  ((Found.Pnp71.unencP 13 3).map (shift 14) ++ ((move 2 7).map (shift 21) ++ ((move 3 8).map (shift 26) ++
  ((loopP 1 ZA ZA).map (shift 31) ++ (HX.map (shift 38) ++ ((move 9 15).map (shift 66) ++
  (move 15 16).map (shift 71))))))))

def rtsB (m W S : Nat) : Nat :=
  (4 * m + 2) + (4 * W + 2) + (4 * S + 2) + (3 * W + 1) + (3 * S + 1) + (m * (2 + 2) + 1) +
    (W + 1) * (13 * m + 4 * m + 8) + (3 * m + 1) + (3 * m + 1)

theorem rts_res (m : Nat) (w s : List Bool) (t : Nat) (ht : rtsB m w.length s.length <= t) :
    resRM RTS t (enc (tr m) (enc w (enc s []))) = some (rT m w s) := by
  have h0 : Sub RTS 0 RTS := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub RTS 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub RTS 14 ((Found.Pnp71.unencP 13 3).map (shift 14)) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub RTS 21 ((move 2 7).map (shift 21)) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub RTS 26 ((move 3 8).map (shift 26)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub RTS 31 ((loopP 1 ZA ZA).map (shift 31)) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub RTS 38 (HX.map (shift 38)) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 : Sub RTS 66 ((move 9 15).map (shift 66)) := sub_app_l _ _ _ _ r6
  have s8 : Sub RTS 71 ((move 15 16).map (shift 71)) := sub_app_r _ _ _ _ r6
  let x0 := inpR (enc (tr m) (enc w (enc s [])))
  have u1 := Found.Owf148.unR RTS 0 1 (sub_frag _ _ _ s0) rfl (tr m) (enc w (enc s [])) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 (tr m) (enc w (enc s []))
  have u2 := Found.Owf148.unR RTS 7 2 (sub_frag _ _ _ s1) rfl w (enc s []) x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 w (enc s [])
  have u3 := Found.Owf148.unR RTS 14 3 (sub_frag _ _ _ s2) rfl s [] x2 (uo_S 13 2 rfl x1 _ _)
  let x3 := Found.Pnp71.unOut 13 3 x2 s []
  have z3 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 13 = false ->
      x3 i = [] := fun i a b c d =>
    (uo_o 13 3 i c d x2 _ _).trans ((uo_o 13 2 i b d x1 _ _).trans ((uo_o 13 1 i a d x0 _ _).trans (inp_other _ i d)))
  have x3_1 : x3 1 = tr m := (uo_o 13 3 1 rfl rfl x2 _ _).trans ((uo_o 13 2 1 rfl rfl x1 _ _).trans
    ((uo_X 13 1 x0 _ _).trans ((congrArg (revApp (tr m)) (inp_other _ 1 rfl)).trans (revApp_tr m))))
  have x3_2 : x3 2 = revApp w [] := (uo_o 13 3 2 rfl rfl x2 _ _).trans ((uo_X 13 2 x1 _ _).trans
    (congrArg (revApp w) ((uo_o 13 1 2 rfl rfl x0 _ _).trans (inp_other _ 2 rfl))))
  have x3_3 : x3 3 = revApp s [] := (uo_X 13 3 x2 _ _).trans (congrArg (revApp s)
    ((uo_o 13 2 3 rfl rfl x1 _ _).trans ((uo_o 13 1 3 rfl rfl x0 _ _).trans (inp_other _ 3 rfl))))
  have x3_13 : x3 13 = [] := uo_S 13 3 rfl x2 _ _
  have ⟨y1, hy1⟩ := mvR RTS 21 2 7 (sub_frag _ _ _ s3) rfl (revApp w []) x3 x3_2 (z3 7 rfl rfl rfl rfl)
  have ⟨y2, hy2⟩ := mvR RTS 26 3 8 (sub_frag _ _ _ s4) rfl (revApp s []) y1 ((hy1.2.2.2 3 rfl rfl).trans x3_3)
    ((hy1.2.2.2 8 rfl rfl).trans (z3 8 rfl rfl rfl rfl))
  have k2 : forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 7 = false -> Nat.beq i 8 = false ->
      y2 i = x3 i := fun i a b c d => (hy2.2.2.2 i b d).trans (hy1.2.2.2 i a c)
  have lp := loop_run RTS 31 1 ZA ZA (lpAt_of RTS _ 1 ZA ZA s5)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr m) y2
    ((k2 1 rfl rfl rfl rfl).trans x3_1)
  let y3 := loopF 1 ZA ZA (tr m) y2
  have cv := cst_val (tr m) y2
  have y3_9 : y3 9 = zs m := cv.1.trans ((congrArg (zs (tr m).length ++ ·) ((k2 9 rfl rfl rfl rfl).trans
    (z3 9 rfl rfl rfl rfl))).trans (by rw [tr_len]; exact Found.Owf125.app_nil' _))
  have y3_12 : y3 12 = tr m := cv.2.1.trans ((congrArg (tr (tr m).length ++ ·) ((k2 12 rfl rfl rfl rfl).trans
    (z3 12 rfl rfl rfl rfl))).trans (by rw [tr_len]; exact Found.Owf125.app_nil' _))
  have k3 : forall i, Nat.beq i 1 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> y3 i = y2 i := cv.2.2
  have y3_7 : y3 7 = w := (k3 7 rfl rfl rfl).trans ((hy2.2.2.2 7 rfl rfl).trans (hy1.2.1.trans (rev_rev w)))
  have y3_8 : y3 8 = s := (k3 8 rfl rfl rfl).trans (hy2.2.1.trans (rev_rev s))
  have zy3 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 7 = false ->
      Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 12 = false -> Nat.beq i 13 = false -> y3 i = [] :=
    fun i a b c d e f g h => (k3 i a f g).trans ((k2 i b c d e).trans (z3 i a b c h))
  have ⟨N4, y4, h4⟩ := hx_run RTS 38 (sub_frag _ _ _ s6) m w s (zs m) y3 (13 * m + 4 * (zs m).length + 8)
    (Nat.le_refl _) y3_7 y3_8 y3_9 (zy3 10 rfl rfl rfl rfl rfl rfl rfl rfl) (zy3 11 rfl rfl rfl rfl rfl rfl rfl rfl)
    y3_12 (zy3 14 rfl rfl rfl rfl rfl rfl rfl rfl)
  have y4_9 : y4 9 = rT m w s := h4.2.2.1.trans (hF_rT m w s)
  have y4_15 : y4 15 = [] := (h4.2.2.2 15 rfl rfl rfl rfl rfl rfl rfl).trans (zy3 15 rfl rfl rfl rfl rfl rfl rfl rfl)
  have ⟨y5, hy5⟩ := mvR RTS 66 9 15 (sub_frag _ _ _ s7) rfl (rT m w s) y4 y4_9 y4_15
  have y5_16 : y5 16 = [] := (hy5.2.2.2 16 rfl rfl).trans ((h4.2.2.2 16 rfl rfl rfl rfl rfl rfl rfl).trans
    (zy3 16 rfl rfl rfl rfl rfl rfl rfl rfl))
  have ⟨y6, hy6⟩ := mvR RTS 71 15 16 (sub_frag _ _ _ s8) rfl (revApp (rT m w s) []) y5 hy5.2.1 y5_16
  have all : Runs RTS _ 0 x0 RTS.length y6 :=
    runs_seq RTS _ _ _ _ _ x0 y5 y6 (runs_seq RTS _ _ _ _ _ x0 y4 y5 (runs_seq RTS _ _ _ _ _ x0 y3 y4
      (runs_seq RTS _ _ _ _ _ x0 y2 y3 (runs_seq RTS _ _ _ _ _ x0 y1 y2 (runs_seq RTS _ _ _ _ _ x0 x3 y1
      (runs_seq RTS _ _ _ _ _ x0 x2 x3 (runs_seq RTS _ _ _ _ _ x0 x1 x2 u1 u2) u3) hy1.1) hy2.1) lp) h4.2.1) hy5.1) hy6.1
  rw [res_of_runs RTS _ t _ y6 all ?_, hy6.2.1, rev_rev]
  refine Nat.le_trans ?_ ht
  have c := cost_le ZA ZA 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr m)
  have hR : (rT m w s).length <= m := len_rT_le m w s
  rw [tr_len] at c
  rw [tr_len, len_revApp_nil, len_revApp_nil, len_revApp_nil]
  have hQ := h4.1
  rw [len_zs] at hQ
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left c _) hQ)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hR) 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hR) 1)

def IsRT (z : List Bool) : Prop := Exists fun m => Exists fun w => Exists fun s => z = enc (tr m) (enc w (enc s []))

def cRT : PE := .mul (.c 30) (.mul (.add .x (.c 1)) (.add .x (.c 1)))

theorem rtsB_mono (m W S L : Nat) (hm : m <= L) (hW : W <= L) (hS : S <= L) : rtsB m W S <= rtsB L L L := by
  have h4 : forall a b : Nat, a <= b -> 4 * a + 2 <= 4 * b + 2 := fun a b h => Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 2
  have h3 : forall a b : Nat, a <= b -> 3 * a + 1 <= 3 * b + 1 := fun a b h => Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (h4 m L hm) (h4 W L hW)) (h4 S L hS)) (h3 W L hW)) (h3 S L hS))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1))
    (Nat.mul_le_mul (Nat.add_le_add_right hW 1) (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 13 hm)
      (Nat.mul_le_mul_left 4 hm)) 8))) (h3 m L hm)) (h3 m L hm)

theorem rtsB_le (L : Nat) : rtsB L L L <= pe cRT L := by
  show (4 * L + 2) + (4 * L + 2) + (4 * L + 2) + (3 * L + 1) + (3 * L + 1) + (L * (2 + 2) + 1) +
    (L + 1) * (13 * L + 4 * L + 8) + (3 * L + 1) + (3 * L + 1) <= 30 * ((L + 1) * (L + 1))
  exact Nat.le.intro (k := 13 * (L * L) + 7 * L + 11) (by lib_nat)

theorem cf_rT : CompF IsRT (fun z => rT (fE z).length (fE (sE z)) (fE (sE (sE z)))) := by
  refine compR_stage RTS cRT _ ?_
  intro z y hzy t ht
  have ⟨⟨m, w, s, hz⟩, hy0⟩ := hzy
  have hy : y = rT (fE z).length (fE (sE z)) (fE (sE (sE z))) := hy0
  have hm : m <= z.length := by
    have a := Found.Owf188.enc_le_l (tr m) (enc w (enc s []))
    rw [tr_len, <- hz] at a
    exact a
  have hW : w.length <= z.length := by
    have a := Nat.le_trans (Found.Owf188.enc_le_l w (enc s [])) (Found.Owf188.enc_le_r (tr m) (enc w (enc s [])))
    rw [<- hz] at a
    exact a
  have hS : s.length <= z.length := by
    have a := Nat.le_trans (Found.Owf188.enc_le_l s []) (Nat.le_trans (Found.Owf188.enc_le_r w (enc s [])) (Found.Owf188.enc_le_r (tr m) (enc w (enc s []))))
    rw [<- hz] at a
    exact a
  have hb := Nat.le_trans (rtsB_mono m w.length s.length z.length hm hW hS) (Nat.le_trans (rtsB_le z.length) ht)
  rw [hy, hz, fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, tr_len]
  exact rts_res m w s t hb

/-- With blocks of size one, rT is the inner product. -/
theorem rt1_ip : forall (w r : List Bool), w.length = r.length -> rT 1 w r = [ip w r]
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | true :: w, b :: r, h => by
    show xorL [b] (rT 1 w r) = [Found.Owf7.xb b (ip w r)]
    rw [rt1_ip w r (Nat.succ.inj h)]
    rfl
  | false :: w, b :: r, h => by
    show rT 1 w r = [ip (false :: w) (b :: r)]
    rw [rt1_ip w r (Nat.succ.inj h)]
    show [ip w r] = [Found.Owf7.xb false (ip w r)]
    cases ip w r <;> rfl

end Found.Owf224

#print axioms Found.Owf224.zs_snoc
#print axioms Found.Owf224.cst_val
#print axioms Found.Owf224.rts_res
#print axioms Found.Owf224.rtsB_mono
#print axioms Found.Owf224.rtsB_le
#print axioms Found.Owf224.cf_rT
#print axioms Found.Owf224.rt1_ip
