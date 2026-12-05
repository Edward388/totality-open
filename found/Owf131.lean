/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 131. found/Owf131 -- a staged program clocked inside one register machine
  (T332L, the clock tool, 6).

  Comp As (k = |As| stages): k UNENC fragments put m ticks into the counters 17, ..., 16 + k,
  MOVE 13 T and MOVE T bring the input to the first stage (T = 17 + k, base B = 18 + k), then
  the stages of Owf130.  On input encK k m x (k copies of 1^m in front of x):
    * pre_ok: the prefix sets the counters and leaves x in register 13;
    * comp_some, comp_none, comp_eq: resRM (Comp As) t (encK k m x) = frun As m x as soon as
      t >= k (4m + 2) + 2 (3|x| + 1) + k (8m + 3) (a run past m steps never ends);
    * clock_rmf: the one-stage program [Comp As] of the full-fuel model RMF gives on
      encK k m x, at every such fuel, exactly what As gives on x at fuel m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf130

namespace Found.Owf131

open Found.Pnp20 (Ins Cfg upd selR nthI run run_eqv run_add revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM selOL)
open Found.Owf125 (frun rev_rev revApp_len res_of_runs)
open Found.Owf126 (onesC)
open Found.Owf127 (revApp_ones ones_len)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (stg inNext Inv Loc seg_some seg_none len_app map_len regs_of)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)

def encK : Nat -> Nat -> List Bool -> List Bool
  | 0, _, x => x
  | n + 1, m, x => enc (onesC m) (encK n m x)

def preU (o j : Nat) : Nat -> List Ins
  | 0 => []
  | n + 1 => (Found.Pnp71.unencP 13 (17 + j)).map (shift o) ++ preU (o + 7) (j + 1) n

theorem preU_len : forall (n o j : Nat), (preU o j n).length = 7 * n
  | 0, _, _ => rfl
  | n + 1, o, j => by
    show ((Found.Pnp71.unencP 13 (17 + j)).map (shift o) ++ preU (o + 7) (j + 1) n).length = _
    rw [len_app, map_len, preU_len n (o + 7) (j + 1)]
    show 7 + 7 * n = 7 * (n + 1)
    lib_nat

theorem zm : forall a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => zm a

theorem b13 (j : Nat) : Nat.beq 13 (17 + j) = false :=
  beq_lt 13 _ (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j))

theorem pre_ok (prog : List Ins) (m : Nat) (x : List Bool) :
    forall (n o j : Nat) (R : Nat -> List Bool), Sub prog o (preU o j n) -> R 13 = encK n m x ->
      (forall j', j <= j' -> j' < j + n -> R (17 + j') = []) ->
      Exists fun R' => Runs prog (n * (4 * m + 2)) o R (o + 7 * n) R' /\ R' 13 = x /\
        (forall j', j <= j' -> j' < j + n -> R' (17 + j') = onesC m) /\
        (forall i, Nat.beq i 13 = false -> i < 17 + j -> R' i = R i) /\
        (forall i, 17 + j + n <= i -> R' i = R i) := by
  intro n
  induction n with
  | zero =>
    intro o j R _ h13 _
    refine Exists.intro R (And.intro ?_ (And.intro h13 (And.intro ?_ (And.intro (fun _ _ _ => rfl) (fun _ _ => rfl)))))
    · rw [zm]
      exact And.intro rfl (fun _ => rfl)
    · intro j' h1 h2
      exact absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)
  | succ n ih =>
    intro o j R hsub h13 hC
    have hs : Sub prog o ((Found.Pnp71.unencP 13 (17 + j)).map (shift o) ++ preU (o + 7) (j + 1) n) := hsub
    have hu := Found.Pnp71.unAt_of_frag prog o 13 (17 + j) (sub_frag _ _ _ (sub_app_l _ _ _ _ hs))
    have hr := sub_app_r _ _ _ _ hs
    rw [map_len] at hr
    have r0 := Found.Pnp71.unenc_run prog o 13 (17 + j) hu (b13 j) (encK n m x) (onesC m) R h13
    rw [ones_len] at r0
    let R1 := Found.Pnp71.unOut 13 (17 + j) R (onesC m) (encK n m x)
    have bX : forall i, Nat.beq i (17 + j) = false -> Nat.beq i 13 = false -> R1 i = R i := by
      intro i h1 h2
      show upd (upd R 13 _) (17 + j) _ i = R i
      rw [upd_other _ _ i _ h1, upd_other _ _ i _ h2]
    have r1X : R1 (17 + j) = onesC m := by
      show upd (upd R 13 _) (17 + j) (revApp (onesC m) (R (17 + j))) (17 + j) = onesC m
      rw [upd_same, hC j (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))]
      have e : ([] : List Bool) = onesC 0 := rfl
      rw [e, revApp_ones, Nat.zero_add]
    have r113 : R1 13 = encK n m x := by
      show upd (upd R 13 _) (17 + j) _ 13 = _
      rw [upd_other _ _ 13 _ (b13 j), upd_same]
    have hC1 : forall j', j + 1 <= j' -> j' < j + 1 + n -> R1 (17 + j') = [] := by
      intro j' h1 h2
      rw [bX (17 + j') (beq_gt _ _ (Nat.add_lt_add_left h1 17))
        (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j')))]
      refine hC j' (Nat.le_trans (Nat.le_succ j) h1) ?_
      have e : j + (n + 1) = j + 1 + n := by lib_nat
      rw [e]; exact h2
    cases ih (o + 7) (j + 1) R1 hr r113 hC1 with
    | intro R' hR' =>
      refine Exists.intro R' (And.intro ?_ (And.intro hR'.2.1 (And.intro ?_ (And.intro ?_ ?_))))
      · have e1 : (n + 1) * (4 * m + 2) = (4 * m + 2) + n * (4 * m + 2) := by lib_nat
        have e2 : o + 7 * (n + 1) = o + 7 + 7 * n := by lib_nat
        rw [e1, e2]
        exact runs_seq prog _ _ o (o + 7) _ R R1 R' r0 hR'.1
      · intro j' h1 h2
        cases Nat.lt_or_ge j' (j + 1) with
        | inl hl =>
          have e : j' = j := Nat.le_antisymm (Nat.le_of_lt_succ hl) h1
          rw [e, hR'.2.2.2.1 (17 + j) (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j)))
            (Nat.add_lt_add_left (Nat.lt_succ_self j) 17)]
          exact r1X
        | inr hg =>
          refine hR'.2.2.1 j' hg ?_
          have e : j + 1 + n = j + (n + 1) := by lib_nat
          rw [e]; exact h2
      · intro i h1 h2
        rw [hR'.2.2.2.1 i h1 (Nat.lt_trans h2 (Nat.add_lt_add_left (Nat.lt_succ_self j) 17))]
        exact bX i (beq_lt _ _ h2) h1
      · intro i hi
        have hi' : 17 + (j + 1) + n <= i := by
          have e : 17 + (j + 1) + n = 17 + j + (n + 1) := by lib_nat
          rw [e]; exact hi
        rw [hR'.2.2.2.2 i hi']
        refine bX i (beq_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)) hi))
          (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3)
            (Nat.le_trans (Nat.le_add_right 17 (j + (n + 1))) (by
              have e : 17 + (j + (n + 1)) = 17 + j + (n + 1) := by lib_nat
              rw [e]; exact hi))))

/-! ## The composite stage -/

def Comp (As : List (List Ins)) : List Ins :=
  preU 0 0 As.length ++ ((Found.Pnp20.move 13 (17 + As.length)).map (shift (7 * As.length)) ++
    ((Found.Pnp20.move (17 + As.length) (inNext (18 + As.length) As)).map (shift (7 * As.length + 5)) ++
    stg (7 * As.length + 10) 0 (18 + As.length) (17 + As.length) As))

theorem comp_len (As : List (List Ins)) :
    (Comp As).length = 7 * As.length + 10 + (stg (7 * As.length + 10) 0 (18 + As.length) (17 + As.length) As).length := by
  show (preU 0 0 As.length ++ (_ ++ (_ ++ _))).length = _
  rw [len_app, len_app, len_app, preU_len, map_len, map_len]
  generalize (stg (7 * As.length + 10) 0 (18 + As.length) (17 + As.length) As).length = r
  show 7 * As.length + (5 + (5 + r)) = _
  lib_nat

/-- Run of the prefix and the two moves: the invariant of Owf130 at the first stage. -/
theorem comp_start (As : List (List Ins)) (m : Nat) (x : List Bool) :
    Exists fun N => Exists fun R3 => N <= As.length * (4 * m + 2) + (3 * x.length + 1) + (3 * x.length + 1) /\
      Runs (Comp As) N 0 (inpR (encK As.length m x)) (7 * As.length + 10) R3 /\
      Found.Owf130.Inv (17 + As.length) m 0 (18 + As.length) As R3 x := by
  let k := As.length
  let T := 17 + k
  let B := 18 + k
  let prog := Comp As
  have hs : Sub prog 0 (preU 0 0 k ++ ((Found.Pnp20.move 13 T).map (shift (7 * k)) ++
      ((Found.Pnp20.move T (inNext B As)).map (shift (7 * k + 5)) ++ stg (7 * k + 10) 0 B T As))) := by
    intro i ins h
    rw [Nat.zero_add]
    exact h
  have hp := sub_app_l _ _ _ _ hs
  have hr := sub_app_r _ _ _ _ hs
  rw [preU_len, Nat.zero_add] at hr
  have hm1 := sub_frag _ _ _ (sub_app_l _ _ _ _ hr)
  have hr2 := sub_app_r _ _ _ _ hr
  rw [map_len] at hr2
  have hm2 := sub_frag _ _ _ (sub_app_l _ _ _ _ hr2)
  have hT16 : 16 < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 k)
  have hT13 : 13 < T := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self 13) (Nat.le_add_right 14 2)) hT16
  have hTB : T < B := Nat.add_lt_add_right (Nat.lt_succ_self 17) k
  have inp_e : forall i, Nat.beq i 13 = false -> inpR (encK k m x) i = [] := by
    intro i h
    show selR (Nat.beq i 13) _ [] = []
    rw [h]; rfl
  cases pre_ok prog m x k 0 0 (inpR (encK k m x)) hp (inpR_13 _)
      (fun j' _ _ => inp_e _ (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j')))) with
  | intro R1 hR1 =>
    have r1T : R1 T = [] := by
      rw [hR1.2.2.2.2 T (Nat.le_refl _)]
      exact inp_e T (beq_gt _ _ hT13)
    have r116 : R1 16 = [] := by
      rw [hR1.2.2.2.1 16 (beq_gt 16 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 2) (Nat.le_refl _)))
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_refl _))]
      rfl
    have r1B : forall i, R1 (i + B) = [] := by
      intro i
      rw [hR1.2.2.2.2 (i + B) (Nat.le_trans (Nat.le_of_lt hTB) (Nat.le_add_left B i))]
      exact inp_e _ (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.lt_trans hT13 hTB) (Nat.le_add_left B i)))
    have mv1 := frag_move_run prog (7 * k) 13 T hm1 (beq_lt 13 T hT13) x [] R1 hR1.2.1 r1T
    let R2 := fun i => (run prog (3 * x.length + 1) (Cfg.mk (7 * k) R1)).regs i
    have ru1 : Runs prog (3 * x.length + 1) (7 * k) R1 (7 * k + 5) R2 := regs_of prog _ _ _ R1 mv1.1
    let d := inNext B As
    have hdT : Nat.beq T d = false := by
      show Nat.beq T (inNext B As) = false
      cases As with
      | nil => exact beq_gt T 16 hT16
      | cons _ _ => exact beq_lt T _ (Nat.lt_of_lt_of_le hTB (Nat.le_add_left B 13))
    have hRd : R2 d = [] := by
      show (run prog (3 * x.length + 1) (Cfg.mk (7 * k) R1)).regs (inNext B As) = []
      cases As with
      | nil =>
        show (run prog (3 * x.length + 1) (Cfg.mk (7 * k) R1)).regs 16 = []
        rw [mv1.2.2.2 16 (beq_gt 16 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 2) (Nat.le_refl _))) (beq_lt 16 T hT16)]
        exact r116
      | cons _ _ =>
        show (run prog (3 * x.length + 1) (Cfg.mk (7 * k) R1)).regs (13 + B) = []
        rw [mv1.2.2.2 (13 + B) (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.lt_trans hT13 hTB) (Nat.le_add_left B 13)))
          (beq_gt _ T (Nat.lt_of_lt_of_le hTB (Nat.le_add_left B 13)))]
        exact r1B 13
    have mv2 := frag_move_run prog (7 * k + 5) T d hm2 hdT (revApp x []) [] R2 mv1.2.2.1 hRd
    let R3 := fun i => (run prog (3 * (revApp x []).length + 1) (Cfg.mk (7 * k + 5) R2)).regs i
    have ru2 : Runs prog (3 * (revApp x []).length + 1) (7 * k + 5) R2 (7 * k + 5 + 5) R3 := regs_of prog _ _ _ R2 mv2.1
    have r3d : R3 d = x := by
      show (run prog _ (Cfg.mk (7 * k + 5) R2)).regs d = x
      rw [mv2.2.2.1]
      exact rev_rev x
    have keep : forall i, Nat.beq i 13 = false -> Nat.beq i T = false -> Nat.beq i d = false -> R3 i = R1 i := by
      intro i h1 h2 h3
      show (run prog _ (Cfg.mk (7 * k + 5) R2)).regs i = R1 i
      rw [mv2.2.2.2 i h2 h3]
      exact mv1.2.2.2 i h1 h2
    refine Exists.intro (k * (4 * m + 2) + (3 * x.length + 1) + (3 * (revApp x []).length + 1))
      (Exists.intro R3 (And.intro ?_ (And.intro ?_ ?_)))
    · rw [revApp_len]
      exact Nat.le_refl _
    · have r := runs_seq prog _ _ 0 (7 * k + 5) (7 * k + 5 + 5) _ R2 R3
        (runs_seq prog _ _ 0 (7 * k) (7 * k + 5) _ R1 R2 (by rw [Nat.zero_add] at hR1; exact hR1.1) ru1) ru2
      exact r
    · refine Found.Owf130.Inv.mk ?_ ?_ mv2.2.1 (Nat.le_refl _) hTB
      · show Loc As B R3 x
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
              rw [keep (i + B) (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.lt_trans hT13 hTB) (Nat.le_add_left B i)))
                (beq_gt _ T (Nat.lt_of_lt_of_le hTB (Nat.le_add_left B i)))
                (by show Nat.beq (i + B) (13 + B) = false; rw [beq_add_r]; exact hi), r1B i]
              show [] = selR (Nat.beq i 13) x []
              rw [hi]
              rfl
          · rw [keep 16 (beq_gt 16 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 2) (Nat.le_refl _))) (beq_lt 16 T hT16)
              (beq_lt 16 _ (Nat.lt_of_lt_of_le (Nat.lt_trans hT16 hTB) (Nat.le_add_left B 13)))]
            exact r116
      · intro j' h1 h2
        have hj : 17 + j' < T := Nat.add_lt_add_left (by rw [Nat.zero_add] at h2; exact h2) 17
        have hd' : Nat.beq (17 + j') d = false := by
          show Nat.beq (17 + j') (inNext B As) = false
          cases As with
          | nil => exact beq_gt _ 16 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 j'))
          | cons _ _ => exact beq_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans hj hTB) (Nat.le_add_left B 13))
        rw [keep (17 + j') (beq_gt _ 13 (Nat.lt_of_lt_of_le (Nat.le_add_right 14 3) (Nat.le_add_right 17 j')))
          (beq_lt _ _ hj) hd']
        exact hR1.2.2.1 j' h1 h2

theorem bnd_le (k m L : Nat) :
    k * (4 * m + 2) + (3 * L + 1) + (3 * L + 1) + k * (8 * m + 3) = k * (12 * m + 5) + 6 * L + 2 := by lib_nat

theorem comp_some (As : List (List Ins)) (m : Nat) (x z : List Bool) (t : Nat)
    (ht : As.length * (12 * m + 5) + 6 * x.length + 2 <= t) (h : frun As m x = some z) :
    resRM (Comp As) t (encK As.length m x) = some z := by
  cases comp_start As m x with
  | intro N0 hN0 =>
    cases hN0 with
    | intro R3 hR3 =>
      have hsub : Sub (Comp As) (7 * As.length + 10) (stg (7 * As.length + 10) 0 (18 + As.length) (17 + As.length) As) := by
        intro i ins hi
        have a := sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (fun i ins (h : nthI (Comp As) i = some ins) =>
          (by rw [Nat.zero_add]; exact h : nthI (Comp As) (0 + i) = some ins))))
        rw [preU_len, map_len, map_len, Nat.zero_add] at a
        exact a i ins hi
      cases seg_some (Comp As) (17 + As.length) m z As _ 0 _ x R3 hsub hR3.2.2 h with
      | intro N hN =>
        cases hN with
        | intro R' hR' =>
          have r := runs_seq (Comp As) _ _ 0 _ _ _ R3 R' hR3.2.1 hR'.2.1
          rw [(comp_len As).symm] at r
          have hle : N0 + N <= t := by
            refine Nat.le_trans (Nat.add_le_add hR3.1 hR'.1) ?_
            rw [bnd_le]
            exact ht
          rw [res_of_runs (Comp As) _ t _ R' r hle, hR'.2.2]

theorem comp_none (As : List (List Ins)) (m : Nat) (x : List Bool) (h : frun As m x = none) :
    forall t, resRM (Comp As) t (encK As.length m x) = none := by
  intro t
  cases comp_start As m x with
  | intro N0 hN0 =>
    cases hN0 with
    | intro R3 hR3 =>
      have hsub : Sub (Comp As) (7 * As.length + 10) (stg (7 * As.length + 10) 0 (18 + As.length) (17 + As.length) As) := by
        intro i ins hi
        have a := sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (fun i ins (h : nthI (Comp As) i = some ins) =>
          (by rw [Nat.zero_add]; exact h : nthI (Comp As) (0 + i) = some ins))))
        rw [preU_len, map_len, map_len, Nat.zero_add] at a
        exact a i ins hi
      cases seg_none (Comp As) (17 + As.length) m As _ 0 _ x R3 hsub hR3.2.2 h with
      | intro N hN =>
        cases hN with
        | intro lp hlp =>
          have hpc : (run (Comp As) (N0 + N) (Cfg.mk 0 (inpR (encK As.length m x)))).pc = lp := by
            rw [run_add]
            have ev := run_eqv (Comp As) N _ _ (And.intro hR3.2.1.1 hR3.2.1.2 :
              Found.Pnp20.Eqv (run (Comp As) N0 (Cfg.mk 0 (inpR (encK As.length m x)))) (Cfg.mk _ R3))
            rw [ev.1]
            exact hlp.1
          have hne : lp = (Comp As).length -> False := by
            intro e
            have a := hlp.2
            rw [e, Found.Pnp85.nthI_len] at a
            cases a
          have nv := Found.Owf128.never_end (Comp As) _ lp (N0 + N) hlp.2 hne hpc t
          show selOL (Nat.beq (run (Comp As) t (Cfg.mk 0 (inpR (encK As.length m x)))).pc (Comp As).length) _ none = none
          rw [Found.Pnp2.beq_false_of_ne _ _ nv]
          rfl

theorem comp_eq (As : List (List Ins)) (m : Nat) (x : List Bool) (t : Nat)
    (ht : As.length * (12 * m + 5) + 6 * x.length + 2 <= t) :
    resRM (Comp As) t (encK As.length m x) = frun As m x := by
  cases h : frun As m x with
  | none => exact comp_none As m x h t
  | some z => exact comp_some As m x z t ht h

theorem clock_rmf (As : List (List Ins)) (m : Nat) (x : List Bool) (t : Nat)
    (ht : As.length * (12 * m + 5) + 6 * x.length + 2 <= t) :
    frun [Comp As] t (encK As.length m x) = frun As m x := by
  show Found.Owf124.pick (resRM (Comp As) t (encK As.length m x)) (frun [] t) none = frun As m x
  rw [comp_eq As m x t ht]
  cases frun As m x with
  | none => rfl
  | some z => rfl

end Found.Owf131

#print axioms Found.Owf131.preU_len
#print axioms Found.Owf131.zm
#print axioms Found.Owf131.b13
#print axioms Found.Owf131.pre_ok
#print axioms Found.Owf131.comp_len
#print axioms Found.Owf131.comp_start
#print axioms Found.Owf131.bnd_le
#print axioms Found.Owf131.comp_some
#print axioms Found.Owf131.comp_none
#print axioms Found.Owf131.comp_eq
#print axioms Found.Owf131.clock_rmf
