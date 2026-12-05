/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 143. found/Owf143 -- the copy law with unbounded prefix, suffix and advice
  (T332L, the rearrangement laws, 5).

    * TrS b: one stage reading enc w (enc (1^n) (enc p (enc q a))) and writing
      enc (tk (pe b n + 1) S) (1^n), S = enc (p ++ (w ++ q)) a, within trB steps, which
      depend on |w|, n and pe b n only (trs_res);
    * tk_len, tk_tk, s_eq: prefix facts;
    * CopyLawU: the copy law where only |w| <= pe c n is required (p, q and the advice are
      arbitrary; the advice carries 1^n);
    * copy_law_u: CopyLawU holds in RMF (Owf139.pre_acc and Owf141.acc_local: D at budget
      pe b n reads only the first pe b n + 1 bits).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf142

namespace Found.Owf143

open Found.Pnp3 (OM PE pe pe_mono)
open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (frun RMF rev_rev revApp_len res_of_runs app_nil')
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (regs_of)
open Found.Owf133 (pushI pushL loopF costL revDbl)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o dbl_app app_assoc')
open Found.Owf141 (tk)
open Found.Owf142 (STR Keep c1_run)

/-! ## Prefix facts -/

theorem tk_len : forall (k : Nat) (l : List Bool), (tk k l).length <= k
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | k + 1, _ :: l => Nat.succ_le_succ (tk_len k l)

theorem tk_tk : forall (k : Nat) (l : List Bool), tk k (tk k l) = tk k l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: l => congrArg (b :: ·) (tk_tk k l)

theorem s_eq (p q w a : List Bool) : dbl p ++ (dbl w ++ enc q a) = enc (p ++ (w ++ q)) a := by
  show dbl p ++ (dbl w ++ (dbl q ++ true :: true :: a)) = dbl (p ++ (w ++ q)) ++ true :: true :: a
  rw [dbl_app, dbl_app, app_assoc', app_assoc']

/-! ## The stage -/

def CB (b : PE) : List Ins := Found.Pnp36.comp 6 2 b 3 20

def TrS (b : PE) : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
  ((Found.Pnp20.move 1 4).map (shift 14) ++ ((CB b).map (shift 19) ++ ([Ins.push 3 true] ++
  (STR.map (shift (20 + (CB b).length)) ++ ((Found.Pnp20.move 2 16).map (shift (20 + (CB b).length + 29)) ++
  (pushI TT ++ (loopP 5 D0 D1).map (shift (20 + (CB b).length + 36)))))))))

def trB (W n K E : Nat) : Nat :=
  (4 * W + 2) + (4 * n + 2) + (3 * W + 1) + E + 1 + (10 * K + 7) + (3 * n + 1) + 2 + (K * (2 + 2) + 1)

theorem trs_res (b : PE) (n : Nat) (p q a w : List Bool) (t : Nat)
    (ht : trB w.length n (pe b n + 1) (Found.Pnp36.ecost b n) <= t) :
    resRM (TrS b) t (enc w (enc (tr n) (enc p (enc q a)))) =
      some (enc (tk (pe b n + 1) (enc (p ++ (w ++ q)) a)) (tr n)) := by
  let K := pe b n + 1
  let S := enc (p ++ (w ++ q)) a
  let prog := TrS b
  let L := (CB b).length
  let x0 := inpR (enc w (enc (tr n) (enc p (enc q a))))
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog 19 ((CB b).map (shift 19)) := sub_app_l _ _ _ _ r2
  have r3 : Sub prog (19 + L) ([Ins.push 3 true] ++
    (STR.map (shift (20 + L)) ++ ((Found.Pnp20.move 2 16).map (shift (20 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (20 + L + 36)))))) := by
    have a := sub_app_r _ _ _ _ r2
    have e : (List.map (shift 19) (CB b)).length = L := Found.Owf130.map_len _ _
    rw [e] at a
    exact a
  have s4 := sub_app_l _ _ _ _ r3
  have r4 : Sub prog (20 + L) (STR.map (shift (20 + L)) ++ ((Found.Pnp20.move 2 16).map (shift (20 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (20 + L + 36))))) := by
    have a := sub_app_r prog (19 + L) [Ins.push 3 true] _ r3
    have e : 19 + L + [Ins.push 3 true].length = 20 + L := Nat.add_right_comm 19 L 1
    rw [e] at a
    exact a
  have s5 := sub_app_l _ _ _ _ r4
  have r5 : Sub prog (20 + L + 29) ((Found.Pnp20.move 2 16).map (shift (20 + L + 29)) ++
    (pushI TT ++ (loopP 5 D0 D1).map (shift (20 + L + 36)))) := sub_app_r prog (20 + L) (STR.map (shift (20 + L))) _ r4
  have s6 := sub_app_l _ _ _ _ r5
  have r6 : Sub prog (20 + L + 34) (pushI TT ++ (loopP 5 D0 D1).map (shift (20 + L + 36))) :=
    sub_app_r prog (20 + L + 29) ((Found.Pnp20.move 2 16).map (shift (20 + L + 29))) _ r5
  have s7 := sub_app_l _ _ _ _ r6
  have s8 : Sub prog (20 + L + 36) ((loopP 5 D0 D1).map (shift (20 + L + 36))) := sub_app_r prog (20 + L + 34) (pushI TT) _ r6
  -- UNENC 13 1, UNENC 13 2
  have u1 := Found.Pnp71.unenc_run prog 0 13 1 (Found.Pnp71.unAt_of_frag prog 0 13 1 (sub_frag _ _ _ s0)) rfl _ w x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 1 x0 w (enc (tr n) (enc p (enc q a)))
  have u2 := Found.Pnp71.unenc_run prog 7 13 2 (Found.Pnp71.unAt_of_frag prog 7 13 2 (sub_frag _ _ _ s1)) rfl _ (tr n) U1
    (uo_S 13 1 rfl x0 w _)
  let U2 := Found.Pnp71.unOut 13 2 U1 (tr n) (enc p (enc q a))
  have v13 : U2 13 = enc p (enc q a) := uo_S 13 2 rfl U1 (tr n) _
  have v2 : U2 2 = tr n := (uo_X 13 2 U1 (tr n) _).trans (by
    have e : U1 2 = [] := (uo_o 13 1 2 rfl rfl x0 w _).trans (inp_other _ 2 rfl)
    rw [e]
    exact revApp_tr n)
  have v1 : U2 1 = revApp w [] := (uo_o 13 2 1 rfl rfl U1 (tr n) _).trans (uo_X 13 1 x0 w _)
  have vO : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 13 = false -> U2 i = [] := fun i h1 h2 h13 =>
    (uo_o 13 2 i h2 h13 U1 (tr n) _).trans ((uo_o 13 1 i h1 h13 x0 w _).trans (inp_other _ i h13))
  -- MOVE 1 4
  have m3 := frag_move_run prog 14 1 4 (sub_frag _ _ _ s2) rfl (revApp w []) [] U2 v1 (vO 4 rfl rfl rfl)
  let R3 := fun i => (run prog (3 * (revApp w []).length + 1) (Cfg.mk 14 U2)).regs i
  have q3 : Runs prog (3 * (revApp w []).length + 1) 14 U2 19 R3 := regs_of prog _ _ _ U2 m3.1
  have x4 : R3 4 = w := m3.2.2.1.trans (rev_rev w)
  have x13 : R3 13 = enc p (enc q a) := (m3.2.2.2 13 rfl rfl).trans v13
  have x2 : R3 2 = tr n := (m3.2.2.2 2 rfl rfl).trans v2
  have xO : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 4 = false -> Nat.beq i 13 = false ->
      R3 i = [] := fun i h1 h2 h4 h13 => (m3.2.2.2 i h1 h4).trans (vO i h1 h2 h13)
  -- the counter: pe b n ones on 3
  have hpre : Found.Pnp36.Pre 6 2 n 20 R3 := by
    refine And.intro (xO 6 rfl rfl rfl rfl) (And.intro x2 (fun i hi => ?_))
    have l1 : 1 < i := Nat.lt_of_lt_of_le (Nat.le_add_right 2 18) hi
    have l2 : 2 < i := Nat.lt_of_lt_of_le (Nat.le_add_right 3 17) hi
    have l4 : 4 < i := Nat.lt_of_lt_of_le (Nat.le_add_right 5 15) hi
    have l13 : 13 < i := Nat.lt_of_lt_of_le (Nat.le_add_right 14 6) hi
    exact xO i (Found.Pnp56.beq_gt _ _ l1) (Found.Pnp56.beq_gt _ _ l2) (Found.Pnp56.beq_gt _ _ l4) (Found.Pnp56.beq_gt _ _ l13)
  have c4 := Found.Pnp36.comp_run 6 2 prog n rfl b 3 20 19 R3 (sub_frag _ _ _ s3) hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [xO 3 rfl rfl rfl rfl, app_nil'] at c4
  let R4 := upd R3 3 (tr (pe b n))
  have p5 := Found.Pnp70.run1_push prog (19 + L) 3 true (s4 0 _ rfl) R4
  have e5 : 19 + L + 1 = 20 + L := Nat.add_right_comm 19 L 1
  rw [e5] at p5
  let R5 := upd R4 3 (true :: R4 3)
  have y3 : R5 3 = tr K := by
    show upd R4 3 (true :: upd R3 3 (tr (pe b n)) 3) 3 = _
    rw [upd_same, upd_same]
    rfl
  have y13 : R5 13 = enc p (enc q a) := x13
  have y4 : R5 4 = w := x4
  have y5 : R5 5 = [] := xO 5 rfl rfl rfl rfl
  have y2 : R5 2 = tr n := x2
  have y16 : R5 16 = [] := xO 16 rfl rfl rfl rfl
  -- the stream
  cases c1_run prog (20 + L) (sub_frag _ _ _ s5) w (enc q a) p K R5 y13 y3 y4 with
  | intro N hN =>
    cases hN with
    | intro Y hY =>
      have z5 : Y 5 = revApp (tk K S) [] := by
        rw [hY.2.2.1, y5, s_eq]
      have z2 : Y 2 = tr n := (hY.2.2.2 2 rfl rfl rfl rfl).trans y2
      have z16 : Y 16 = [] := (hY.2.2.2 16 rfl rfl rfl rfl).trans y16
      -- MOVE 2 16
      have m6 := frag_move_run prog (20 + L + 29) 2 16 (sub_frag _ _ _ s6) rfl (tr n) [] Y z2 z16
      let R6 := fun i => (run prog (3 * (tr n).length + 1) (Cfg.mk (20 + L + 29) Y)).regs i
      have q6 : Runs prog (3 * (tr n).length + 1) (20 + L + 29) Y (20 + L + 34) R6 := regs_of prog _ _ _ Y m6.1
      have w16 : R6 16 = tr n := m6.2.2.1.trans (revApp_tr n)
      have w5 : R6 5 = revApp (tk K S) [] := (m6.2.2.2 5 rfl rfl).trans z5
      have p7 : Runs prog 2 (20 + L + 34) R6 (20 + L + 36) (pushL TT R6) := Found.Owf133.pushes_run prog TT _ R6 s7
      let R7 := pushL TT R6
      have l8 : Runs prog (costL D0 D1 (revApp (tk K S) [])) (20 + L + 36) R7 (20 + L + 43)
          (loopF 5 D0 D1 (revApp (tk K S) []) R7) :=
        Found.Owf133.loop_run prog (20 + L + 36) 5 D0 D1 (lpAt_of prog _ 5 D0 D1 s8)
          (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) _ R7
          ((tt_other R6 5 rfl).trans w5)
      have f16 : loopF 5 D0 D1 (revApp (tk K S) []) R7 16 = enc (tk K S) (tr n) := by
        rw [dbl16 5 rfl, Found.Owf133.revDbl_eq]
        show dbl (tk K S) ++ pushL TT R6 16 = _
        rw [tt_val, w16]
        rfl
      have all := runs_seq prog _ _ 0 (20 + L + 36) (20 + L + 43) _ R7 _
        (runs_seq prog _ _ 0 (20 + L + 34) (20 + L + 36) _ R6 R7
          (runs_seq prog _ _ 0 (20 + L + 29) (20 + L + 34) _ Y R6
            (runs_seq prog _ _ 0 (20 + L) (20 + L + 29) _ R5 Y
              (runs_seq prog _ _ 0 (19 + L) (20 + L) _ R4 R5
                (runs_seq prog _ _ 0 19 (19 + L) _ R3 R4
                  (runs_seq prog _ _ 0 14 19 _ U2 R3
                    (runs_seq prog _ _ 0 7 14 x0 U1 U2 u1 u2) q3) c4) p5) hY.2.1) q6) p7) l8
      have elen : 20 + L + 43 = prog.length := by
        show 20 + L + 43 = (List.map (shift 0) (Found.Pnp71.unencP 13 1) ++ _).length
        rw [Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
          Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.map_len, Found.Owf130.map_len,
          Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len, Found.Owf130.map_len]
        show 20 + L + 43 = 7 + (7 + (5 + (L + (1 + (29 + (5 + (2 + 7)))))))
        generalize L = l
        lib_nat
      rw [elen] at all
      rw [res_of_runs prog _ t _ _ all ?_, f16]
      refine Nat.le_trans ?_ ht
      have k8 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp (tk K S) [])
      rw [revApp_len] at k8
      have k8' : costL D0 D1 (revApp (tk K S) []) <= K * (2 + 2) + 1 :=
        Nat.le_trans k8 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (tk_len K S)) 1)
      rw [revApp_len, Found.Owf137.tr_len]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _))
        (Nat.le_refl 1)) hY.1) (Nat.le_refl _)) (Nat.le_refl 2)) k8'

/-! ## The copy law with unbounded p, q and advice -/

def CopyLawU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D1 : M.Prog => Exists fun b1 : PE =>
    forall n p q a w, w.length <= pe c n ->
      Found.Owf3.acc M D1 (pe b1 n) (encA (encPQn n p q a) w) = Found.Owf3.acc M D (pe b n) (encA a (p ++ (w ++ q)))

def encPQu (n : Nat) (p q a : List Bool) : List Bool := enc (tr n) (enc p (enc q a))

def ad (u v : PE) : PE := .add u v
def mu (u v : PE) : PE := .mul u v
def K (k : Nat) : PE := .c k

def rU (c b : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (mu (K 4) c) (K 2)) (ad (mu (K 4) .x) (K 2))) (ad (mu (K 3) c) (K 1))) (Found.Pnp42.ecP b)) (K 1)) (ad (mu (K 10) (ad b (K 1))) (K 7))) (ad (mu (K 3) .x) (K 1))) (K 2)) (ad (mu (ad b (K 1)) (ad (K 2) (K 2))) (K 1))

theorem rU_pe (c b : PE) (n : Nat) : pe (rU c b) n = trB (pe c n) n (pe b n + 1) (Found.Pnp36.ecost b n) := by
  unfold trB
  rw [← Found.Pnp42.ecP_pe n b]
  rfl

theorem trB_mono (W W' n K E : Nat) (h : W <= W') : trB W n K E <= trB W' n K E := by
  unfold trB
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 2) (Nat.le_refl _))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1)) _) _) _) _) _) _

theorem copy_law_u (c : PE) : CopyLawU RMF (fun a u => enc u a) encPQu c := by
  intro D b
  refine Exists.intro ([TrS b] ++ [Found.Owf132.CompN D b])
    (Exists.intro (Found.Owf139.preB (rU c b) (.add b (.c 1)) b D.length) ?_)
  intro n p q a w hw
  let S := enc (p ++ (w ++ q)) a
  have h1 := Found.Owf139.pre_acc [TrS b] (rU c b) (.add b (.c 1)) (fun _ => tk (pe b n + 1) S)
    (fun n' z => n' = n /\ z = enc w (encPQu n p q a))
    (fun n' z hz => by
      cases hz with
      | intro e1 e2 =>
        rw [e1, e2]
        have hres := trs_res b n p q a w (pe (rU c b) n) (by rw [rU_pe]; exact trB_mono _ _ _ _ _ hw)
        show Found.Owf124.pick (resRM (TrS b) (pe (rU c b) n) (enc w (enc (tr n) (enc p (enc q a))))) (frun [] _) none = _
        rw [hres]
        rfl)
    (fun n' z hz => by cases hz with | intro e1 _ => rw [e1]; exact tk_len _ _)
    D b n (enc w (encPQu n p q a)) (And.intro rfl rfl)
  refine h1.trans ?_
  exact Found.Owf141.acc_local D (pe b n) _ S (tk_tk _ S)

end Found.Owf143

#print axioms Found.Owf143.tk_len
#print axioms Found.Owf143.tk_tk
#print axioms Found.Owf143.s_eq
#print axioms Found.Owf143.trs_res
#print axioms Found.Owf143.rU_pe
#print axioms Found.Owf143.trB_mono
#print axioms Found.Owf143.copy_law_u
