/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 132. found/Owf132 -- a staged program clocked at a polynomial of n, with n given
  in unary (T332L, the clock tool, 7).

  CompN As e reads enc u (1^n): UNENC 13 T puts u (reversed) into T and leaves 1^n in
  register 13; k = |As| copies of the unary evaluator (Pnp36) put pe e n ticks into the
  counters 17, ..., 16 + k; MOVE T brings u to the first stage; then the stages of Owf130.
    * kc_ok: the evaluators fill the counters (k * ecost e n steps);
    * compN_some, compN_none, compN_eq: resRM (CompN As e) t (enc u (1^n)) = frun As (pe e n) u
      for t >= 7 |u| + 3 + k ecost e n + k (8 pe e n + 3);
    * clockN_rmf: the one-stage RMF program [CompN As e] at such fuel equals As at fuel pe e n;
    * ClockLaw, clock_law: in RMF, for every program A, budget b and length bound c there are
      D and b' with RMF.run D (pe b' n) (enc u (1^n)) = RMF.run A (pe b n) u whenever
      |u| <= pe c n -- the exact-budget advice-dropping law, with n in unary as advice.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf131
import found.Pnp42

namespace Found.Owf132

open Found.Pnp3 (OM PE pe)
open Found.Pnp20 (Ins Cfg upd selR nthI run run_eqv run_add revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM selOL)
open Found.Owf125 (frun rev_rev revApp_len res_of_runs RMF app_nil')
open Found.Owf126 (onesC)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (stg inNext Loc seg_some seg_none len_app map_len regs_of)
open Found.Owf131 (zm)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)

theorem tr_ones : forall n, tr n = onesC n
  | 0 => rfl
  | n + 1 => congrArg (true :: ·) (tr_ones n)

def kcomp (o j : Nat) (e : PE) (f : Nat) : Nat -> List Ins
  | 0 => []
  | k + 1 => (Found.Pnp36.comp 14 13 e (17 + j) f).map (shift o) ++
      kcomp (o + (Found.Pnp36.comp 14 13 e (17 + j) f).length) (j + 1) e f k

theorem kc_ok (prog : List Ins) (n : Nat) (e : PE) (f : Nat) :
    forall (k o j : Nat) (R : Nat -> List Bool), Sub prog o (kcomp o j e f k) -> Found.Pnp36.Pre 14 13 n f R ->
      (forall j', j <= j' -> j' < j + k -> R (17 + j') = []) -> 17 + j + k <= f ->
      Exists fun R' => Runs prog (k * Found.Pnp36.ecost e n) o R (o + (kcomp o j e f k).length) R' /\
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
    have hs : Sub prog o ((Found.Pnp36.comp 14 13 e (17 + j) f).map (shift o) ++
        kcomp (o + (Found.Pnp36.comp 14 13 e (17 + j) f).length) (j + 1) e f k) := hsub
    have hfr := sub_frag _ _ _ (sub_app_l _ _ _ _ hs)
    have hr := sub_app_r _ _ _ _ hs
    rw [map_len] at hr
    have hDf : 17 + j < f := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hf
    have h14 : 14 < f := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right 14 3) (Nat.le_add_right 17 j)) hDf
    have h13 : 13 < f := Nat.lt_trans (Nat.lt_succ_self 13) h14
    have bD14 : Nat.beq (17 + j) 14 = false := beq_gt _ 14 (Nat.lt_of_lt_of_le (Nat.le_add_right 15 2) (Nat.le_add_right 17 j))
    have bD13 : Nat.beq (17 + j) 13 = false := beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j))
    have r0 := Found.Pnp36.comp_run 14 13 prog n rfl e (17 + j) f o R hfr hpre hDf h14 h13 bD14 bD13
    have hR0 : R (17 + j) = [] := hC j (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k))
    rw [hR0, app_nil'] at r0
    let R1 := upd R (17 + j) (tr (pe e n))
    have hpre1 : Found.Pnp36.Pre 14 13 n f R1 :=
      Found.Pnp36.pre_upd 14 13 n f R hpre (17 + j) hDf (Found.Pnp70.nsym _ _ bD14) (Found.Pnp70.nsym _ _ bD13) _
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
        have e2 : o + (kcomp o j e f (k + 1)).length =
            o + (Found.Pnp36.comp 14 13 e (17 + j) f).length +
              (kcomp (o + (Found.Pnp36.comp 14 13 e (17 + j) f).length) (j + 1) e f k).length := by
          show o + ((Found.Pnp36.comp 14 13 e (17 + j) f).map (shift o) ++ _).length = _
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

/-! ## The composite -/

def CompN (As : List (List Ins)) (e : PE) : List Ins :=
  (Found.Pnp71.unencP 13 (17 + As.length)).map (shift 0) ++
    (kcomp 7 0 e (18 + As.length) As.length ++
    ((Found.Pnp20.move (17 + As.length) (inNext (18 + As.length) As)).map
        (shift (7 + (kcomp 7 0 e (18 + As.length) As.length).length)) ++
      stg (7 + (kcomp 7 0 e (18 + As.length) As.length).length + 5) 0 (18 + As.length) (17 + As.length) As))

theorem compN_len (As : List (List Ins)) (e : PE) :
    (CompN As e).length = 7 + (kcomp 7 0 e (18 + As.length) As.length).length + 5 +
      (stg (7 + (kcomp 7 0 e (18 + As.length) As.length).length + 5) 0 (18 + As.length) (17 + As.length) As).length := by
  show ((Found.Pnp71.unencP 13 (17 + As.length)).map (shift 0) ++ (_ ++ (_ ++ _))).length = _
  rw [len_app, len_app, len_app, map_len, map_len]
  generalize (kcomp 7 0 e (18 + As.length) As.length).length = a
  generalize (stg (7 + a + 5) 0 (18 + As.length) (17 + As.length) As).length = r
  show 7 + (a + (5 + r)) = 7 + a + 5 + r
  lib_nat

theorem compN_start (As : List (List Ins)) (e : PE) (n : Nat) (u : List Bool) :
    Exists fun N => Exists fun R3 =>
      N <= (4 * u.length + 2) + As.length * Found.Pnp36.ecost e n + (3 * u.length + 1) /\
      Runs (CompN As e) N 0 (inpR (enc u (tr n))) (7 + (kcomp 7 0 e (18 + As.length) As.length).length + 5) R3 /\
      Found.Owf130.Inv (17 + As.length) (pe e n) 0 (18 + As.length) As R3 u := by
  let k := As.length
  let T := 17 + k
  let B := 18 + k
  let prog := CompN As e
  let kc := kcomp 7 0 e B k
  have hs : Sub prog 0 ((Found.Pnp71.unencP 13 T).map (shift 0) ++ (kc ++
      ((Found.Pnp20.move T (inNext B As)).map (shift (7 + kc.length)) ++ stg (7 + kc.length + 5) 0 B T As))) := by
    intro i ins h
    rw [Nat.zero_add]
    exact h
  have hu := Found.Pnp71.unAt_of_frag prog 0 13 T (sub_frag _ _ _ (sub_app_l _ _ _ _ hs))
  have hr := sub_app_r _ _ _ _ hs
  rw [map_len, Nat.zero_add] at hr
  have hkc := sub_app_l _ _ _ _ hr
  have hr2 := sub_app_r _ _ _ _ hr
  have hmv := sub_frag _ _ _ (sub_app_l _ _ _ _ hr2)
  have hT16 : 16 < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 k)
  have hT13 : 13 < T := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_add_right 14 2)) hT16
  have hTB : T < B := Nat.add_lt_add_right (Nat.lt_succ_self 17) k
  have b13T : Nat.beq 13 T = false := beq_lt 13 T hT13
  have r0 := Found.Pnp71.unenc_run prog 0 13 T hu b13T (tr n) u (inpR (enc u (tr n))) (inpR_13 _)
  let R0 := Found.Pnp71.unOut 13 T (inpR (enc u (tr n))) u (tr n)
  have inp_e : forall i, Nat.beq i 13 = false -> inpR (enc u (tr n)) i = [] := by
    intro i h
    show selR (Nat.beq i 13) _ [] = []
    rw [h]; rfl
  have r0o : forall i, Nat.beq i T = false -> Nat.beq i 13 = false -> R0 i = [] := by
    intro i h1 h2
    show upd (upd _ 13 _) T _ i = []
    rw [upd_other _ _ i _ h1, upd_other _ _ i _ h2]
    exact inp_e i h2
  have r0T : R0 T = revApp u [] := by
    show upd (upd _ 13 _) T (revApp u (inpR (enc u (tr n)) T)) T = _
    rw [upd_same, inp_e T (beq_gt T 13 hT13)]
  have r013 : R0 13 = tr n := by
    show upd (upd _ 13 _) T _ 13 = _
    rw [upd_other _ _ 13 _ b13T, upd_same]
  have hpre : Found.Pnp36.Pre 14 13 n B R0 := by
    refine And.intro ?_ (And.intro r013 ?_)
    · exact r0o 14 (beq_lt 14 T (Nat.lt_of_lt_of_le (Nat.le_add_right 15 2) (Nat.le_add_right 17 k)))
        (beq_gt 14 13 (Nat.lt_succ_self 13))
    · intro i hi
      exact r0o i (beq_gt i T (Nat.lt_of_lt_of_le hTB hi)) (beq_gt i 13 (Nat.lt_of_lt_of_le (Nat.lt_trans hT13 hTB) hi))
  cases kc_ok prog n e B k 7 0 R0 hkc hpre
      (fun j' _ h2 => r0o _ (beq_lt _ _ (Nat.add_lt_add_left (by rw [Nat.zero_add] at h2; exact h2) 17))
        (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j'))))
      (by show 17 + 0 + k <= 18 + k; rw [Nat.add_zero]; exact Nat.le_of_lt hTB) with
  | intro R1 hR1 =>
    have r1T : R1 T = revApp u [] := by
      rw [hR1.2.2.2 T (by show 17 + 0 + k <= 17 + k; rw [Nat.add_zero]; exact Nat.le_refl _)]
      exact r0T
    have r116 : R1 16 = [] := by
      rw [hR1.2.2.1 16 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_refl _))]
      exact r0o 16 (beq_lt 16 T hT16) (beq_gt 16 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 2) (Nat.le_refl _)))
    have r1B : forall i, R1 (i + B) = [] := by
      intro i
      rw [hR1.2.2.2 (i + B) (by
        show 17 + 0 + k <= i + B
        rw [Nat.add_zero]
        exact Nat.le_trans (Nat.le_of_lt hTB) (Nat.le_add_left B i))]
      exact r0o _ (beq_gt _ T (Nat.lt_of_lt_of_le hTB (Nat.le_add_left B i)))
        (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.lt_trans hT13 hTB) (Nat.le_add_left B i)))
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
    have mv := frag_move_run prog (7 + kc.length) T d hmv hdT (revApp u []) [] R1 r1T hRd
    let R3 := fun i => (run prog (3 * (revApp u []).length + 1) (Cfg.mk (7 + kc.length) R1)).regs i
    have ru : Runs prog (3 * (revApp u []).length + 1) (7 + kc.length) R1 (7 + kc.length + 5) R3 :=
      regs_of prog _ _ _ R1 mv.1
    have r3d : R3 d = u := by
      show (run prog _ (Cfg.mk (7 + kc.length) R1)).regs d = u
      rw [mv.2.2.1]
      exact rev_rev u
    have keep : forall i, Nat.beq i T = false -> Nat.beq i d = false -> R3 i = R1 i := fun i h1 h2 => mv.2.2.2 i h1 h2
    refine Exists.intro (4 * u.length + 2 + k * Found.Pnp36.ecost e n + (3 * (revApp u []).length + 1))
      (Exists.intro R3 (And.intro ?_ (And.intro ?_ ?_)))
    · rw [revApp_len]
      exact Nat.le_refl _
    · exact runs_seq prog _ _ 0 (7 + kc.length) _ _ R1 R3 (runs_seq prog _ _ 0 7 _ _ R0 R1 r0 hR1.1) ru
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

theorem sub_stg (As : List (List Ins)) (e : PE) :
    Sub (CompN As e) (7 + (kcomp 7 0 e (18 + As.length) As.length).length + 5)
      (stg (7 + (kcomp 7 0 e (18 + As.length) As.length).length + 5) 0 (18 + As.length) (17 + As.length) As) := by
  intro i ins hi
  have a := sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (fun i ins (h : nthI (CompN As e) i = some ins) =>
    (by rw [Nat.zero_add]; exact h : nthI (CompN As e) (0 + i) = some ins))))
  rw [map_len, map_len, Nat.zero_add] at a
  exact a i ins hi

def bndN (k : Nat) (e : PE) (n L : Nat) : Nat :=
  (4 * L + 2) + k * Found.Pnp36.ecost e n + (3 * L + 1) + k * (8 * pe e n + 3)

theorem compN_some (As : List (List Ins)) (e : PE) (n : Nat) (u z : List Bool) (t : Nat)
    (ht : bndN As.length e n u.length <= t) (h : frun As (pe e n) u = some z) :
    resRM (CompN As e) t (enc u (tr n)) = some z := by
  cases compN_start As e n u with
  | intro N0 hN0 =>
    cases hN0 with
    | intro R3 hR3 =>
      cases seg_some (CompN As e) (17 + As.length) (pe e n) z As _ 0 _ u R3 (sub_stg As e) hR3.2.2 h with
      | intro N hN =>
        cases hN with
        | intro R' hR' =>
          have r := runs_seq (CompN As e) _ _ 0 _ _ _ R3 R' hR3.2.1 hR'.2.1
          rw [(compN_len As e).symm] at r
          rw [res_of_runs (CompN As e) _ t _ R' r (Nat.le_trans (Nat.add_le_add hR3.1 hR'.1) ht), hR'.2.2]

theorem compN_none (As : List (List Ins)) (e : PE) (n : Nat) (u : List Bool) (h : frun As (pe e n) u = none) :
    forall t, resRM (CompN As e) t (enc u (tr n)) = none := by
  intro t
  cases compN_start As e n u with
  | intro N0 hN0 =>
    cases hN0 with
    | intro R3 hR3 =>
      cases seg_none (CompN As e) (17 + As.length) (pe e n) As _ 0 _ u R3 (sub_stg As e) hR3.2.2 h with
      | intro N hN =>
        cases hN with
        | intro lp hlp =>
          have hpc : (run (CompN As e) (N0 + N) (Cfg.mk 0 (inpR (enc u (tr n))))).pc = lp := by
            rw [run_add]
            have ev := run_eqv (CompN As e) N _ _ (And.intro hR3.2.1.1 hR3.2.1.2 :
              Found.Pnp20.Eqv (run (CompN As e) N0 (Cfg.mk 0 (inpR (enc u (tr n))))) (Cfg.mk _ R3))
            rw [ev.1]
            exact hlp.1
          have hne : lp = (CompN As e).length -> False := by
            intro eq
            have a := hlp.2
            rw [eq, Found.Pnp85.nthI_len] at a
            cases a
          have nv := Found.Owf128.never_end (CompN As e) _ lp (N0 + N) hlp.2 hne hpc t
          show selOL (Nat.beq (run (CompN As e) t (Cfg.mk 0 (inpR (enc u (tr n))))).pc (CompN As e).length) _ none = none
          rw [Found.Pnp2.beq_false_of_ne _ _ nv]
          rfl

theorem compN_eq (As : List (List Ins)) (e : PE) (n : Nat) (u : List Bool) (t : Nat)
    (ht : bndN As.length e n u.length <= t) :
    resRM (CompN As e) t (enc u (tr n)) = frun As (pe e n) u := by
  cases h : frun As (pe e n) u with
  | none => exact compN_none As e n u h t
  | some z => exact compN_some As e n u z t ht h

theorem clockN_rmf (As : List (List Ins)) (e : PE) (n : Nat) (u : List Bool) (t : Nat)
    (ht : bndN As.length e n u.length <= t) :
    frun [CompN As e] t (enc u (tr n)) = frun As (pe e n) u := by
  show Found.Owf124.pick (resRM (CompN As e) t (enc u (tr n))) (frun [] t) none = _
  rw [compN_eq As e n u t ht]
  cases frun As (pe e n) u with
  | none => rfl
  | some z => rfl

/-! ## The exact-budget law -/

def ClockLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun D : M.Prog => Exists fun b' : PE =>
    forall n u, u.length <= pe c n -> M.run D (pe b' n) (encA (tr n) u) = M.run A (pe b n) u

def bP (k : Nat) (b c : PE) : PE :=
  .add (.add (.add (.mul (.c 7) c) (.c 3)) (.mul (.c k) (Found.Pnp42.ecP b))) (.mul (.c k) (.add (.mul (.c 8) b) (.c 3)))

theorem clock_law (c : PE) : ClockLaw RMF (fun a u => enc u a) c := by
  intro A b
  refine Exists.intro [CompN A b] (Exists.intro (bP (List.length A) b c) ?_)
  intro n u hu
  show frun [CompN A b] (pe (bP (List.length A) b c) n) (enc u (tr n)) = frun A (pe b n) u
  apply clockN_rmf A b n u
  show (4 * u.length + 2) + A.length * Found.Pnp36.ecost b n + (3 * u.length + 1) + A.length * (8 * pe b n + 3) <=
    (7 * pe c n + 3) + A.length * pe (Found.Pnp42.ecP b) n + A.length * (8 * pe b n + 3)
  rw [Found.Pnp42.ecP_pe]
  have e : (4 * u.length + 2) + A.length * Found.Pnp36.ecost b n + (3 * u.length + 1) =
      (7 * u.length + 3) + A.length * Found.Pnp36.ecost b n := by
    generalize u.length = L
    generalize A.length * Found.Pnp36.ecost b n = Q
    lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hu) 3) _) _

end Found.Owf132

#print axioms Found.Owf132.tr_ones
#print axioms Found.Owf132.kc_ok
#print axioms Found.Owf132.compN_len
#print axioms Found.Owf132.compN_start
#print axioms Found.Owf132.sub_stg
#print axioms Found.Owf132.compN_some
#print axioms Found.Owf132.compN_none
#print axioms Found.Owf132.compN_eq
#print axioms Found.Owf132.clockN_rmf
#print axioms Found.Owf132.clock_law
