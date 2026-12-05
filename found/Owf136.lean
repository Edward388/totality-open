/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 136. found/Owf136 -- a clocked staged program carrying a payload (T332L, the
  clock tool, 9).

  CompP As e reads enc (1^n) (enc u p) and outputs enc y p where y = frun As (pe e n) u
  (it never ends when frun gives none).  Layout: UNENC 13 15 (1^n into 15), UNENC 13 T
  (u reversed into T), MOVE 13 12 (p reversed into 12), k unary evaluators with N = 15
  (kcomp2), MOVE T to the first stage, the stages (Owf130, Owf135: registers below 13 kept),
  then MOVE 16 11, MOVE 12 16, push 1, push 1, DBL 11 16.
    * kc_ok2: evaluators with n in register 15;
    * compP_start: the run up to the stages and the invariant there, with p reversed in 12
      and 11 empty;
    * post_run: the tail turns y in 16 (p reversed in 12, 11 empty) into enc y p;
    * compP_eq: resRM (CompP As e) t (enc (1^n) (enc u p)) = optP p (frun As (pe e n) u)
      for t >= bndP (k, e, n, |u|, |p|).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf135

namespace Found.Owf136

open Found.Pnp3 (OM PE pe)
open Found.Pnp20 (Ins Cfg upd selR nthI run run_eqv run_add revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM selOL)
open Found.Owf125 (frun rev_rev revApp_len res_of_runs app_nil')
open Found.Owf126 (onesC)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (stg inNext Loc seg_none len_app map_len regs_of)
open Found.Owf131 (zm)
open Found.Owf132 (tr_ones)
open Found.Owf133 (pushI pushL loopF costL)
open Found.Owf134 (loopP loopP_len lpAt_of)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)

def kcomp2 (o j : Nat) (e : PE) (f : Nat) : Nat -> List Ins
  | 0 => []
  | k + 1 => (Found.Pnp36.comp 14 15 e (17 + j) f).map (shift o) ++
      kcomp2 (o + (Found.Pnp36.comp 14 15 e (17 + j) f).length) (j + 1) e f k

theorem kc_ok2 (prog : List Ins) (n : Nat) (e : PE) (f : Nat) :
    forall (k o j : Nat) (R : Nat -> List Bool), Sub prog o (kcomp2 o j e f k) -> Found.Pnp36.Pre 14 15 n f R ->
      (forall j', j <= j' -> j' < j + k -> R (17 + j') = []) -> 17 + j + k <= f ->
      Exists fun R' => Runs prog (k * Found.Pnp36.ecost e n) o R (o + (kcomp2 o j e f k).length) R' /\
        (forall j', j <= j' -> j' < j + k -> R' (17 + j') = tr (pe e n)) /\
        (forall i, i < 17 + j -> R' i = R i) /\ (forall i, 17 + j + k <= i -> R' i = R i) := by
  intro k
  induction k with
  | zero =>
    intro o j R _ _ _ _
    refine Exists.intro R (And.intro ?_ (And.intro ?_ (And.intro (fun _ _ => rfl) (fun _ _ => rfl))))
    · rw [zm]
      exact And.intro rfl (fun _ => rfl)
    · intro j' h1 h2
      exact absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)
  | succ k ih =>
    intro o j R hsub hpre hC hf
    have hs : Sub prog o ((Found.Pnp36.comp 14 15 e (17 + j) f).map (shift o) ++
        kcomp2 (o + (Found.Pnp36.comp 14 15 e (17 + j) f).length) (j + 1) e f k) := hsub
    have hfr := sub_frag _ _ _ (sub_app_l _ _ _ _ hs)
    have hr := sub_app_r _ _ _ _ hs
    rw [map_len] at hr
    have hDf : 17 + j < f := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hf
    have h14 : 14 < f := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right 14 3) (Nat.le_add_right 17 j)) hDf
    have h13 : 15 < f := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right 15 2) (Nat.le_add_right 17 j)) hDf
    have bD14 : Nat.beq (17 + j) 14 = false := beq_gt _ 14 (Nat.lt_of_lt_of_le (Nat.le_add_right 15 2) (Nat.le_add_right 17 j))
    have bD13 : Nat.beq (17 + j) 15 = false := beq_gt _ 15 (Nat.lt_of_lt_of_le (Nat.le_add_right 16 1) (Nat.le_add_right 17 j))
    have r0 := Found.Pnp36.comp_run 14 15 prog n rfl e (17 + j) f o R hfr hpre hDf h14 h13 bD14 bD13
    have hR0 : R (17 + j) = [] := hC j (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k))
    rw [hR0, app_nil'] at r0
    let R1 := upd R (17 + j) (tr (pe e n))
    have hpre1 : Found.Pnp36.Pre 14 15 n f R1 :=
      Found.Pnp36.pre_upd 14 15 n f R hpre (17 + j) hDf (Found.Pnp70.nsym _ _ bD14) (Found.Pnp70.nsym _ _ bD13) _
    have hC1 : forall j', j + 1 <= j' -> j' < j + 1 + k -> R1 (17 + j') = [] := by
      intro j' h1 h2
      show upd R (17 + j) _ (17 + j') = []
      rw [upd_other _ _ _ _ (beq_gt _ _ (Nat.add_lt_add_left h1 17))]
      refine hC j' (Nat.le_trans (Nat.le_succ j) h1) ?_
      have e : j + (k + 1) = j + 1 + k := by lib_nat
      rw [e]; exact h2
    have hf1 : 17 + (j + 1) + k <= f := by
      have e : 17 + (j + 1) + k = 17 + j + (k + 1) := by lib_nat
      rw [e]; exact hf
    cases ih _ (j + 1) R1 hr hpre1 hC1 hf1 with
    | intro R' hR' =>
      refine Exists.intro R' (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
      · have e1 : (k + 1) * Found.Pnp36.ecost e n = Found.Pnp36.ecost e n + k * Found.Pnp36.ecost e n := by lib_nat
        have e2 : o + (kcomp2 o j e f (k + 1)).length =
            o + (Found.Pnp36.comp 14 15 e (17 + j) f).length +
              (kcomp2 (o + (Found.Pnp36.comp 14 15 e (17 + j) f).length) (j + 1) e f k).length := by
          show o + ((Found.Pnp36.comp 14 15 e (17 + j) f).map (shift o) ++ _).length = _
          rw [len_app, map_len, Nat.add_assoc]
        rw [e1, e2]
        exact runs_seq prog _ _ o _ _ R R1 R' r0 hR'.1
      · intro j' h1 h2
        cases Nat.lt_or_ge j' (j + 1) with
        | inl hl =>
          have e : j' = j := Nat.le_antisymm (Nat.le_of_lt_succ hl) h1
          rw [e, hR'.2.2.1 (17 + j) (Nat.add_lt_add_left (Nat.lt_succ_self j) 17)]
          exact upd_same R _ _
        | inr hg =>
          refine hR'.2.1 j' hg ?_
          have e : j + 1 + k = j + (k + 1) := by lib_nat
          rw [e]; exact h2
      · intro i hi
        rw [hR'.2.2.1 i (Nat.lt_trans hi (Nat.add_lt_add_left (Nat.lt_succ_self j) 17))]
        exact upd_other _ _ _ _ (beq_lt _ _ hi)
      · intro i hi
        have hi' : 17 + (j + 1) + k <= i := by
          have e : 17 + (j + 1) + k = 17 + j + (k + 1) := by lib_nat
          rw [e]; exact hi
        rw [hR'.2.2.2 i hi']
        exact upd_other _ _ _ _ (beq_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hi))


/-! ## The composite with payload -/

def postP (o : Nat) : List Ins :=
  (Found.Pnp20.move 16 11).map (shift o) ++ ((Found.Pnp20.move 12 16).map (shift (o + 5)) ++
    (pushI [(16, true), (16, true)] ++ (loopP 11 [(16, false), (16, false)] [(16, true), (16, false)]).map (shift (o + 12))))

def kcL (As : List (List Ins)) (e : PE) : Nat := (kcomp2 19 0 e (18 + As.length) As.length).length

def CompP (As : List (List Ins)) (e : PE) : List Ins :=
  (Found.Pnp71.unencP 13 15).map (shift 0) ++ ((Found.Pnp71.unencP 13 (17 + As.length)).map (shift 7) ++
    ((Found.Pnp20.move 13 12).map (shift 14) ++ (kcomp2 19 0 e (18 + As.length) As.length ++
    ((Found.Pnp20.move (17 + As.length) (inNext (18 + As.length) As)).map (shift (19 + kcL As e)) ++
    (stg (19 + kcL As e + 5) 0 (18 + As.length) (17 + As.length) As ++
    postP (19 + kcL As e + 5 + (stg (19 + kcL As e + 5) 0 (18 + As.length) (17 + As.length) As).length))))))

def stL (As : List (List Ins)) (e : PE) : Nat := (stg (19 + kcL As e + 5) 0 (18 + As.length) (17 + As.length) As).length

theorem postP_len (o : Nat) : (postP o).length = 19 := by
  show ((Found.Pnp20.move 16 11).map (shift o) ++ _).length = 19
  rw [len_app, len_app, len_app, map_len, map_len, map_len, loopP_len]
  rfl

theorem compP_len (As : List (List Ins)) (e : PE) : (CompP As e).length = 19 + kcL As e + 5 + stL As e + 19 := by
  show ((Found.Pnp71.unencP 13 15).map (shift 0) ++ _).length = _
  rw [len_app, len_app, len_app, len_app, len_app, len_app, map_len, map_len, map_len, map_len, postP_len]
  show 7 + (7 + (5 + (kcL As e + (5 + (stL As e + 19))))) = _
  generalize kcL As e = a
  generalize stL As e = b
  lib_nat

theorem sub_parts (As : List (List Ins)) (e : PE) :
    Sub (CompP As e) 0 ((Found.Pnp71.unencP 13 15).map (shift 0)) /\
    Sub (CompP As e) 7 ((Found.Pnp71.unencP 13 (17 + As.length)).map (shift 7)) /\
    Sub (CompP As e) 14 ((Found.Pnp20.move 13 12).map (shift 14)) /\
    Sub (CompP As e) 19 (kcomp2 19 0 e (18 + As.length) As.length) /\
    Sub (CompP As e) (19 + kcL As e) ((Found.Pnp20.move (17 + As.length) (inNext (18 + As.length) As)).map (shift (19 + kcL As e))) /\
    Sub (CompP As e) (19 + kcL As e + 5) (stg (19 + kcL As e + 5) 0 (18 + As.length) (17 + As.length) As) /\
    Sub (CompP As e) (19 + kcL As e + 5 + stL As e) (postP (19 + kcL As e + 5 + stL As e)) := by
  have h0 : Sub (CompP As e) 0 (CompP As e) := by
    intro i ins hi; rw [Nat.zero_add]; exact hi
  have a1 := sub_app_r _ _ _ _ h0
  rw [map_len] at a1
  have a2 := sub_app_r _ _ _ _ a1
  rw [map_len] at a2
  have a3 := sub_app_r _ _ _ _ a2
  rw [map_len] at a3
  have a4 := sub_app_r _ _ _ _ a3
  have a5 := sub_app_r _ _ _ _ a4
  rw [map_len] at a5
  have a6 := sub_app_r _ _ _ _ a5
  exact And.intro (sub_app_l _ _ _ _ h0) (And.intro (sub_app_l _ _ _ _ a1) (And.intro (sub_app_l _ _ _ _ a2)
    (And.intro (sub_app_l _ _ _ _ a3) (And.intro (sub_app_l _ _ _ _ a4) (And.intro (sub_app_l _ _ _ _ a5) a6)))))

theorem revApp_tr (n : Nat) : revApp (tr n) [] = tr n := by
  rw [tr_ones]
  have e : ([] : List Bool) = onesC 0 := rfl
  rw [e, Found.Owf127.revApp_ones, Nat.zero_add]

theorem compP_start (As : List (List Ins)) (e : PE) (n : Nat) (u p : List Bool) :
    Exists fun N => Exists fun R3 =>
      N <= (4 * n + 2) + (4 * u.length + 2) + (3 * p.length + 1) + As.length * Found.Pnp36.ecost e n + (3 * u.length + 1) /\
      Runs (CompP As e) N 0 (inpR (enc (tr n) (enc u p))) (19 + kcL As e + 5) R3 /\
      Found.Owf130.Inv (17 + As.length) (pe e n) 0 (18 + As.length) As R3 u /\
      R3 12 = revApp p [] /\ R3 11 = [] := by
  let k := As.length
  let T := 17 + k
  let B := 18 + k
  let prog := CompP As e
  have sp := sub_parts As e
  have hT16 : 16 < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 k)
  have hT13 : 13 < T := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_add_right 14 2)) hT16
  have hT15 : 15 < T := Nat.lt_trans (Nat.lt_succ_self 15) hT16
  have hTB : T < B := Nat.add_lt_add_right (Nat.lt_succ_self 17) k
  -- UNENC 13 15
  have hu0 := Found.Pnp71.unAt_of_frag prog 0 13 15 (sub_frag _ _ _ sp.1)
  have r0 := Found.Pnp71.unenc_run prog 0 13 15 hu0 rfl (enc u p) (tr n) (inpR (enc (tr n) (enc u p))) (inpR_13 _)
  rw [Found.Pnp23.tr_len] at r0
  let Ra := Found.Pnp71.unOut 13 15 (inpR (enc (tr n) (enc u p))) (tr n) (enc u p)
  have inp_e : forall i, Nat.beq i 13 = false -> inpR (enc (tr n) (enc u p)) i = [] := by
    intro i h
    show selR (Nat.beq i 13) _ [] = []
    rw [h]; rfl
  have ra : forall i, Nat.beq i 15 = false -> Nat.beq i 13 = false -> Ra i = [] := by
    intro i h1 h2
    show upd (upd _ 13 _) 15 _ i = []
    rw [upd_other _ _ i _ h1, upd_other _ _ i _ h2]
    exact inp_e i h2
  have ra15 : Ra 15 = tr n := by
    show upd (upd _ 13 _) 15 (revApp (tr n) (inpR (enc (tr n) (enc u p)) 15)) 15 = _
    rw [upd_same, inp_e 15 rfl]
    exact revApp_tr n
  have ra13 : Ra 13 = enc u p := by
    show upd (upd _ 13 _) 15 _ 13 = _
    rw [upd_other _ _ 13 _ rfl, upd_same]
  -- UNENC 13 T
  have hu1 := Found.Pnp71.unAt_of_frag prog 7 13 T (sub_frag _ _ _ sp.2.1)
  have r1 := Found.Pnp71.unenc_run prog 7 13 T hu1 (beq_lt 13 T hT13) p u Ra ra13
  let Rb := Found.Pnp71.unOut 13 T Ra u p
  have rb : forall i, Nat.beq i T = false -> Nat.beq i 13 = false -> Rb i = Ra i := by
    intro i h1 h2
    show upd (upd Ra 13 _) T _ i = Ra i
    rw [upd_other _ _ i _ h1, upd_other _ _ i _ h2]
  have rbT : Rb T = revApp u [] := by
    show upd (upd Ra 13 _) T (revApp u (Ra T)) T = _
    rw [upd_same, ra T (beq_gt T 15 hT15) (beq_gt T 13 hT13)]
  have rb13 : Rb 13 = p := by
    show upd (upd Ra 13 _) T _ 13 = _
    rw [upd_other _ _ 13 _ (beq_lt 13 T hT13), upd_same]
  -- MOVE 13 12
  have mv0 := frag_move_run prog 14 13 12 (sub_frag _ _ _ sp.2.2.1) rfl p [] Rb rb13
    (by rw [rb 12 (beq_lt 12 T (Nat.lt_trans (Nat.lt_succ_self 12) hT13)) rfl]; exact ra 12 rfl rfl)
  let Rc := fun i => (run prog (3 * p.length + 1) (Cfg.mk 14 Rb)).regs i
  have rc : Runs prog (3 * p.length + 1) 14 Rb (14 + 5) Rc := regs_of prog _ _ _ Rb mv0.1
  have rco : forall i, Nat.beq i 13 = false -> Nat.beq i 12 = false -> Rc i = Rb i := fun i h1 h2 => mv0.2.2.2 i h1 h2
  have rc12 : Rc 12 = revApp p [] := mv0.2.2.1
  have rcB : forall i, B <= i -> Rc i = [] := by
    intro i hi
    have l13 : 13 < i := Nat.lt_of_lt_of_le (Nat.lt_trans hT13 hTB) hi
    rw [rco i (beq_gt _ _ l13) (beq_gt _ _ (Nat.lt_trans (Nat.lt_succ_self 12) l13)),
      rb i (beq_gt _ _ (Nat.lt_of_lt_of_le hTB hi)) (beq_gt _ _ l13)]
    exact ra i (beq_gt _ _ (Nat.lt_trans hT15 (Nat.lt_of_lt_of_le hTB hi))) (beq_gt _ _ l13)
  have hpre : Found.Pnp36.Pre 14 15 n B Rc := by
    refine And.intro ?_ (And.intro ?_ rcB)
    · rw [rco 14 rfl rfl, rb 14 (beq_lt 14 T (Nat.lt_trans (Nat.lt_succ_self 14) hT15)) rfl]
      exact ra 14 rfl rfl
    · rw [rco 15 rfl rfl, rb 15 (beq_lt 15 T hT15) rfl]
      exact ra15
  cases kc_ok2 prog n e B k 19 0 Rc sp.2.2.2.1 hpre
      (fun j' _ h2 => by
        have l : 17 + j' < T := Nat.add_lt_add_left (by rw [Nat.zero_add] at h2; exact h2) 17
        have l13 : 13 < 17 + j' := Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j')
        rw [rco _ (beq_gt _ _ l13) (beq_gt _ _ (Nat.lt_trans (Nat.lt_succ_self 12) l13)), rb _ (beq_lt _ _ l) (beq_gt _ _ l13)]
        exact ra _ (beq_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_add_right 16 1) (Nat.le_add_right 17 j'))) (beq_gt _ _ l13))
      (by show 17 + 0 + k <= 18 + k; rw [Nat.add_zero]; exact Nat.le_of_lt hTB) with
  | intro R1 hR1 =>
    have low1 : forall i, i < 17 -> R1 i = Rc i := fun i hi => hR1.2.2.1 i hi
    have r1T : R1 T = revApp u [] := by
      rw [hR1.2.2.2 T (by show 17 + 0 + k <= 17 + k; rw [Nat.add_zero]; exact Nat.le_refl _),
        rco T (beq_gt _ _ hT13) (beq_gt _ _ (Nat.lt_trans (Nat.lt_succ_self 12) hT13))]
      exact rbT
    have r116 : R1 16 = [] := by
      rw [low1 16 (Nat.lt_succ_self 16), rco 16 rfl rfl, rb 16 (beq_lt 16 T hT16) rfl]
      exact ra 16 rfl rfl
    have r1B : forall i, R1 (i + B) = [] := by
      intro i
      rw [hR1.2.2.2 (i + B) (by
        show 17 + 0 + k <= i + B
        rw [Nat.add_zero]
        exact Nat.le_trans (Nat.le_of_lt hTB) (Nat.le_add_left B i))]
      exact rcB _ (Nat.le_add_left B i)
    let d := inNext B As
    have hdT : Nat.beq T d = false := by
      show Nat.beq T (inNext B As) = false
      cases As with
      | nil => exact beq_gt T 16 hT16
      | cons _ _ => exact beq_lt T _ (Nat.lt_of_lt_of_le hTB (Nat.le_add_left B 13))
    have hRd : R1 d = [] := by
      show R1 (inNext B As) = []
      cases As with
      | nil => exact r116
      | cons _ _ => exact r1B 13
    have mv := frag_move_run prog (19 + kcL As e) T d (sub_frag _ _ _ sp.2.2.2.2.1) hdT (revApp u []) [] R1 r1T hRd
    let R3 := fun i => (run prog (3 * (revApp u []).length + 1) (Cfg.mk (19 + kcL As e) R1)).regs i
    have ru : Runs prog (3 * (revApp u []).length + 1) (19 + kcL As e) R1 (19 + kcL As e + 5) R3 :=
      regs_of prog _ _ _ R1 mv.1
    have r3d : R3 d = u := by
      show (run prog _ (Cfg.mk (19 + kcL As e) R1)).regs d = u
      rw [mv.2.2.1]
      exact rev_rev u
    have keep : forall i, Nat.beq i T = false -> Nat.beq i d = false -> R3 i = R1 i := fun i h1 h2 => mv.2.2.2 i h1 h2
    have lowd : forall i, i < 13 -> Nat.beq i d = false := by
      intro i hi
      show Nat.beq i (inNext B As) = false
      cases As with
      | nil => exact beq_lt _ _ (Nat.lt_trans hi (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_add_right 14 2)))
      | cons _ _ => exact beq_lt _ _ (Nat.lt_of_lt_of_le hi (Nat.le_add_right 13 _))
    have lowT : forall i, i < 13 -> Nat.beq i T = false := fun i hi => beq_lt _ _ (Nat.lt_trans hi hT13)
    refine Exists.intro (4 * n + 2 + (4 * u.length + 2) + (3 * p.length + 1) + k * Found.Pnp36.ecost e n +
      (3 * (revApp u []).length + 1)) (Exists.intro R3 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [revApp_len]
      exact Nat.le_refl _
    · exact runs_seq prog _ _ 0 (19 + kcL As e) _ _ R1 R3
        (runs_seq prog _ _ 0 19 _ _ Rc R1 (runs_seq prog _ _ 0 14 19 _ Rb Rc
          (runs_seq prog _ _ 0 7 14 _ Ra Rb r0 r1) rc) hR1.1) ru
    · refine Found.Owf130.Inv.mk ?_ ?_ mv.2.1 (by show 17 + 0 + k <= 17 + k; rw [Nat.add_zero]; exact Nat.le_refl _) hTB
      · show Loc As B R3 u
        cases As with
        | nil => exact r3d
        | cons I' As' =>
          refine And.intro ?_ ?_
          · intro i
            cases hi : Nat.beq i 13 with
            | true =>
              have e : i = 13 := Found.Pnp2.beq_eq i 13 hi
              rw [e, inpR_13]
              exact r3d
            | false =>
              rw [keep (i + B) (beq_gt _ T (Nat.lt_of_lt_of_le hTB (Nat.le_add_left B i)))
                (by show Nat.beq (i + B) (13 + B) = false; rw [beq_add_r]; exact hi), r1B i]
              show [] = selR (Nat.beq i 13) u []
              rw [hi]
              rfl
          · rw [keep 16 (beq_lt 16 T hT16) (beq_lt 16 _ (Nat.lt_of_lt_of_le (Nat.lt_trans hT16 hTB) (Nat.le_add_left B 13)))]
            exact r116
      · intro j' h1 h2
        have hj : 17 + j' < T := Nat.add_lt_add_left (by rw [Nat.zero_add] at h2; exact h2) 17
        have hd' : Nat.beq (17 + j') d = false := by
          show Nat.beq (17 + j') (inNext B As) = false
          cases As with
          | nil => exact beq_gt _ 16 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 j'))
          | cons _ _ => exact beq_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans hj hTB) (Nat.le_add_left B 13))
        rw [keep (17 + j') (beq_lt _ _ hj) hd', hR1.2.1 j' h1 h2, tr_ones]
    · rw [keep 12 (lowT 12 (Nat.lt_succ_self 12)) (lowd 12 (Nat.lt_succ_self 12)), low1 12 (Nat.lt_trans (Nat.lt_succ_self 12) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_add_right 14 3)))]
      exact rc12
    · rw [keep 11 (lowT 11 (Nat.lt_trans (Nat.lt_succ_self 11) (Nat.lt_succ_self 12))) (lowd 11 (Nat.lt_trans (Nat.lt_succ_self 11) (Nat.lt_succ_self 12))),
        low1 11 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_add_right 12 5)), rco 11 rfl rfl,
        rb 11 (beq_lt 11 T (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_add_right 12 1)) hT13)) rfl]
      exact ra 11 rfl rfl

/-! ## The tail -/

theorem post_run (prog : List Ins) (o : Nat) (hs : Sub prog o (postP o)) (R : Nat -> List Bool) (y p : List Bool)
    (h16 : R 16 = y) (h12 : R 12 = revApp p []) (h11 : R 11 = []) :
    Exists fun N => Exists fun R' => N <= 3 * y.length + 1 + (3 * p.length + 1) + 2 + (y.length * 4 + 1) /\
      Runs prog N o R (o + 19) R' /\ R' 16 = enc y p := by
  have hs1 := sub_app_l _ _ _ _ hs
  have hr1 := sub_app_r _ _ _ _ hs
  rw [map_len] at hr1
  have hs2 := sub_app_l _ _ _ _ hr1
  have hr2 := sub_app_r _ _ _ _ hr1
  rw [map_len] at hr2
  have l1 : o + (Found.Pnp20.move 16 11).length = o + 5 := rfl
  have l2 : o + 5 + (Found.Pnp20.move 12 16).length = o + 5 + 5 := rfl
  have l3 : o + 5 + 5 + (pushI [(16, true), (16, true)]).length = o + 12 := rfl
  rw [l1] at hs2
  rw [l1, l2] at hr2
  have hs3 := sub_app_l _ _ _ _ hr2
  have hr3 := sub_app_r _ _ _ _ hr2
  rw [l3] at hr3
  have m1 := frag_move_run prog o 16 11 (sub_frag _ _ _ hs1) rfl y [] R h16 h11
  let R1 := fun i => (run prog (3 * y.length + 1) (Cfg.mk o R)).regs i
  have ru1 : Runs prog (3 * y.length + 1) o R (o + 5) R1 := regs_of prog _ _ _ R m1.1
  have r1_12 : R1 12 = revApp p [] := by
    show (run prog _ (Cfg.mk o R)).regs 12 = _
    rw [m1.2.2.2 12 rfl rfl]; exact h12
  have m2 := frag_move_run prog (o + 5) 12 16 (sub_frag _ _ _ hs2) rfl (revApp p []) [] R1 r1_12 m1.2.1
  let R2 := fun i => (run prog (3 * (revApp p []).length + 1) (Cfg.mk (o + 5) R1)).regs i
  have ru2 : Runs prog (3 * (revApp p []).length + 1) (o + 5) R1 (o + 5 + 5) R2 := regs_of prog _ _ _ R1 m2.1
  have r2_16 : R2 16 = p := by show (run prog _ (Cfg.mk (o + 5) R1)).regs 16 = p; rw [m2.2.2.1]; exact rev_rev p
  have r2_11 : R2 11 = revApp y [] := by
    show (run prog _ (Cfg.mk (o + 5) R1)).regs 11 = _
    rw [m2.2.2.2 11 rfl rfl]; exact m1.2.2.1
  have hp := Found.Owf133.pushes_run prog [(16, true), (16, true)] (o + 5 + 5) R2 hs3
  let R3 := pushL [(16, true), (16, true)] R2
  have r3_16 : R3 16 = true :: true :: p := by
    show upd (upd R2 16 (true :: R2 16)) 16 (true :: upd R2 16 (true :: R2 16) 16) 16 = _
    rw [upd_same, upd_same, r2_16]
  have r3_11 : R3 11 = revApp y [] := by
    show upd (upd R2 16 (true :: R2 16)) 16 (true :: upd R2 16 (true :: R2 16) 16) 11 = _
    rw [upd_other _ 16 11 _ rfl, upd_other _ 16 11 _ rfl]; exact r2_11
  have hl := lpAt_of prog (o + 12) 11 [(16, false), (16, false)] [(16, true), (16, false)] hr3
  have lr := Found.Owf133.loop_run prog (o + 12) 11 _ _ hl (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (revApp y []) R3 r3_11
  have r := runs_seq prog _ _ o (o + 5 + 5) _ R R2 _ (runs_seq prog _ _ o (o + 5) _ R R1 R2 ru1 ru2) hp
  have r' := runs_seq prog _ _ o _ _ R R3 _ r lr
  have e : o + 12 + ([(16, false), (16, false)].length + [(16, true), (16, false)].length + 3) = o + 19 := rfl
  rw [e] at r'
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r' ?_)))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
      (by rw [revApp_len]; exact Nat.le_refl _)) (Nat.le_refl 2))
      (by
        have c := Found.Owf133.cost_le [(16, false), (16, false)] [(16, true), (16, false)] 2 (Nat.le_refl 2) (Nat.le_refl 2)
          (revApp y [])
        rw [revApp_len] at c
        exact c)
  · rw [Found.Owf133.dbl_val 11 16 rfl, r3_16, Found.Owf133.revDbl_eq]
    rfl

/-! ## The result -/

def optP (p : List Bool) : Option (List Bool) -> Option (List Bool)
  | none => none
  | some y => some (enc y p)

def bndP (k : Nat) (e : PE) (n U P : Nat) : Nat :=
  (4 * n + 2) + (4 * U + 2) + (3 * P + 1) + k * Found.Pnp36.ecost e n + (3 * U + 1) + k * (8 * pe e n + 3) +
    (3 * (pe e n + U) + 1 + (3 * P + 1) + 2 + ((pe e n + U) * 4 + 1))

theorem compP_some (As : List (List Ins)) (e : PE) (n : Nat) (u p y : List Bool) (t : Nat)
    (ht : bndP As.length e n u.length p.length <= t) (h : frun As (pe e n) u = some y) :
    resRM (CompP As e) t (enc (tr n) (enc u p)) = some (enc y p) := by
  have sp := sub_parts As e
  cases compP_start As e n u p with
  | intro N0 hN0 =>
    cases hN0 with
    | intro R3 hR3 =>
      cases Found.Owf135.seg_some2 (CompP As e) (17 + As.length) (pe e n) y As _ 0 _ u R3 sp.2.2.2.2.2.1 hR3.2.2.1 h with
      | intro N hN =>
        cases hN with
        | intro R' hR' =>
          have hy : y.length <= pe e n + u.length := Found.Owf125.frun_len As (pe e n) u y h
          cases post_run (CompP As e) _ sp.2.2.2.2.2.2 R' y p hR'.2.2.1
              ((hR'.2.2.2 12 (Nat.lt_succ_self 12)).trans hR3.2.2.2.1)
              ((hR'.2.2.2 11 (Nat.lt_trans (Nat.lt_succ_self 11) (Nat.lt_succ_self 12))).trans hR3.2.2.2.2) with
          | intro N2 hN2 =>
            cases hN2 with
            | intro R4 hR4 =>
              have r := runs_seq (CompP As e) _ _ 0 _ _ _ R' R4 (runs_seq (CompP As e) _ _ 0 _ _ _ R3 R' hR3.2.1 hR'.2.1) hR4.2.1
              have e1 : 19 + kcL As e + 5 + stL As e + 19 =
                  (CompP As e).length := (compP_len As e).symm
              rw [e1] at r
              have hle : N0 + N + N2 <= t := by
                refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hR3.1 hR'.1) hR4.1) ?_
                refine Nat.le_trans ?_ ht
                show _ <= (4 * n + 2) + (4 * u.length + 2) + (3 * p.length + 1) + As.length * Found.Pnp36.ecost e n +
                  (3 * u.length + 1) + As.length * (8 * pe e n + 3) +
                  (3 * (pe e n + u.length) + 1 + (3 * p.length + 1) + 2 + ((pe e n + u.length) * 4 + 1))
                exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                  (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hy) 1) (Nat.le_refl _)) (Nat.le_refl _))
                  (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hy) 1))
              rw [res_of_runs (CompP As e) _ t _ R4 r hle, hR4.2.2]

theorem compP_none (As : List (List Ins)) (e : PE) (n : Nat) (u p : List Bool) (h : frun As (pe e n) u = none) :
    forall t, resRM (CompP As e) t (enc (tr n) (enc u p)) = none := by
  intro t
  have sp := sub_parts As e
  cases compP_start As e n u p with
  | intro N0 hN0 =>
    cases hN0 with
    | intro R3 hR3 =>
      cases seg_none (CompP As e) (17 + As.length) (pe e n) As _ 0 _ u R3 sp.2.2.2.2.2.1 hR3.2.2.1 h with
      | intro N hN =>
        cases hN with
        | intro lp hlp =>
          have hpc : (run (CompP As e) (N0 + N) (Cfg.mk 0 (inpR (enc (tr n) (enc u p))))).pc = lp := by
            rw [run_add]
            have ev := run_eqv (CompP As e) N _ _ (And.intro hR3.2.1.1 hR3.2.1.2 :
              Found.Pnp20.Eqv (run (CompP As e) N0 (Cfg.mk 0 (inpR (enc (tr n) (enc u p))))) (Cfg.mk _ R3))
            rw [ev.1]
            exact hlp.1
          have hne : lp = (CompP As e).length -> False := by
            intro eq
            have a := hlp.2
            rw [eq, Found.Pnp85.nthI_len] at a
            cases a
          have nv := Found.Owf128.never_end (CompP As e) _ lp (N0 + N) hlp.2 hne hpc t
          show selOL (Nat.beq (run (CompP As e) t (Cfg.mk 0 (inpR (enc (tr n) (enc u p))))).pc (CompP As e).length) _ none = none
          rw [Found.Pnp2.beq_false_of_ne _ _ nv]
          rfl

theorem compP_eq (As : List (List Ins)) (e : PE) (n : Nat) (u p : List Bool) (t : Nat)
    (ht : bndP As.length e n u.length p.length <= t) :
    resRM (CompP As e) t (enc (tr n) (enc u p)) = optP p (frun As (pe e n) u) := by
  cases h : frun As (pe e n) u with
  | none => exact compP_none As e n u p h t
  | some y => exact compP_some As e n u p y t ht h

end Found.Owf136

#print axioms Found.Owf136.kc_ok2
#print axioms Found.Owf136.postP_len
#print axioms Found.Owf136.compP_len
#print axioms Found.Owf136.sub_parts
#print axioms Found.Owf136.revApp_tr
#print axioms Found.Owf136.compP_start
#print axioms Found.Owf136.post_run
#print axioms Found.Owf136.compP_some
#print axioms Found.Owf136.compP_none
#print axioms Found.Owf136.compP_eq
