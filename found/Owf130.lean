/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 130. found/Owf130 -- the clocked stages of a staged program, laid out one after
  another (T332L, the clock tool, 5).

  stg o j s T As places the stages As (Owf125 RMF) from offset o: stage I gets counter 17 + j,
  registers relocated by s, then MOVE (16 + s) T and MOVE T into the input register of the next
  stage (13 + s' with s' = s + maxR I + 17, or 16 after the last stage).  Proved:
    * Loc, Inv: where the current value sits, counters, an empty temporary T below s;
    * len_app, stg_cons_len: lengths;
    * stage_step: a stage that ends after m steps is run by its block and two moves within
      8 m + 3 steps, re-establishing the invariant for the remaining stages;
    * seg_some: frun As m y = some z gives a run of the segment within |As| (8m + 3) steps
      ending with z in register 16;
    * seg_none: frun As m y = none gives a run into a self-jump.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf129

namespace Found.Owf130

open Found.Pnp20 (Ins Cfg upd selR nthI step exec run run_eqv run_add revApp)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp67 (relocP)
open Found.Owf4 (resRM)
open Found.Owf125 (frun rev_rev revApp_len)
open Found.Owf126 (onesC)
open Found.Owf127 (blk blk_len maxR nth_blk_end)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag stage_some stage_none)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)

def nb (s : Nat) (I : List Ins) : Nat := s + maxR I + 17

def inNext (s' : Nat) : List (List Ins) -> Nat
  | [] => 16
  | _ :: _ => 13 + s'

def stg (o j s T : Nat) : List (List Ins) -> List Ins
  | [] => []
  | I :: As => blk o (17 + j) (relocP s I).length 0 (relocP s I) ++
      ((Found.Pnp20.move (16 + s) T).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2)) ++
      ((Found.Pnp20.move T (inNext (nb s I) As)).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2 + 5)) ++
      stg (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) (j + 1) (nb s I) T As))

def Loc : List (List Ins) -> Nat -> (Nat -> List Bool) -> List Bool -> Prop
  | [], _, R, y => R 16 = y
  | _ :: _, s, R, y => (forall i, R (i + s) = inpR y i) /\ R 16 = []

structure Inv (T m j s : Nat) (As : List (List Ins)) (R : Nat -> List Bool) (y : List Bool) : Prop where
  loc : Loc As s R y
  cnt : forall j', j <= j' -> j' < j + As.length -> R (17 + j') = onesC m
  tE : R T = []
  lt : 17 + j + As.length <= T
  Ts : T < s

theorem len_app : forall (P Q : List Ins), (P ++ Q).length = P.length + Q.length
  | [], Q => (Nat.zero_add _).symm
  | _ :: P, Q => by
    show (P ++ Q).length + 1 = P.length + 1 + Q.length
    rw [len_app P Q]
    lib_nat

theorem map_len (f : Ins -> Ins) : forall P : List Ins, (P.map f).length = P.length
  | [] => rfl
  | _ :: P => congrArg Nat.succ (map_len f P)

theorem stg_cons_len (o j s T : Nat) (I : List Ins) (As : List (List Ins)) :
    o + (stg o j s T (I :: As)).length =
      (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) +
        (stg (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) (j + 1) (nb s I) T As).length := by
  show o + (blk o (17 + j) (relocP s I).length 0 (relocP s I) ++ (_ ++ (_ ++ _))).length = _
  rw [len_app, len_app, len_app, blk_len, map_len, map_len]
  generalize (relocP s I).length = L
  generalize (stg (o + (L + L) + 2 + 10) (j + 1) (nb s I) T As).length = r
  show o + (L + L + 2 + (5 + (5 + r))) = o + (L + L) + 2 + 10 + r
  lib_nat

/-! ## One stage and two moves -/

theorem regs_of (prog : List Ins) (n o o' : Nat) (R : Nat -> List Bool) (h : (run prog n (Cfg.mk o R)).pc = o') :
    Runs prog n o R o' (fun i => (run prog n (Cfg.mk o R)).regs i) := And.intro h (fun _ => rfl)

theorem stage_step (prog : List Ins) (T m j s : Nat) (I : List Ins) (As : List (List Ins)) (o : Nat)
    (y z1 : List Bool) (R : Nat -> List Bool) (hsub : Sub prog o (stg o j s T (I :: As)))
    (hinv : Inv T m j s (I :: As) R y) (hz : resRM I m y = some z1) :
    Exists fun N => Exists fun R3 => N <= 8 * m + 3 /\
      Runs prog N o R (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) R3 /\
      Inv T m (j + 1) (nb s I) As R3 z1 := by
  have hs : Sub prog o (blk o (17 + j) (relocP s I).length 0 (relocP s I) ++
      ((Found.Pnp20.move (16 + s) T).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2)) ++
      ((Found.Pnp20.move T (inNext (nb s I) As)).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2 + 5)) ++
      stg (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) (j + 1) (nb s I) T As))) := hsub
  have hb := sub_app_l _ _ _ _ hs
  have hr1 := sub_app_r _ _ _ _ hs
  rw [blk_len] at hr1
  have hm1 := sub_frag _ _ _ (sub_app_l _ _ _ _ hr1)
  have hr2 := sub_app_r _ _ _ _ hr1
  rw [map_len] at hr2
  have hm2 := sub_frag _ _ _ (sub_app_l _ _ _ _ hr2)
  have hl := hinv.lt
  have hTs := hinv.Ts
  have hloc : (forall i, R (i + s) = inpR y i) /\ R 16 = [] := hinv.loc
  -- orders
  have hCT : 17 + j < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le As.length)) _) hl)
  have hCs : 17 + j < s := Nat.lt_trans hCT hTs
  have h16T : 16 < T := Nat.lt_of_le_of_lt (Nat.le_add_right 16 (1 + j)) (by
    have e : 16 + (1 + j) = 17 + j := by lib_nat
    rw [e]; exact hCT)
  have h16s : 16 < s := Nat.lt_trans h16T hTs
  have hC : R (17 + j) = onesC m := hinv.cnt j (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
  cases stage_some prog o (17 + j) s I hCs hb m y z1 R hloc.1 hC hz with
  | intro N1 hN1 =>
    cases hN1 with
    | intro R1 hR1 =>
      have r1T : R1 T = [] := by rw [hR1.2.2.2.1 T hTs (beq_gt T _ hCT)]; exact hinv.tE
      have r116 : R1 16 = [] := by
        rw [hR1.2.2.2.1 16 h16s (beq_lt 16 _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 j)))]
        exact hloc.2
      have bsT : Nat.beq (16 + s) T = false := beq_gt _ _ (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 16))
      let X := o + ((relocP s I).length + (relocP s I).length) + 2
      have mv1 := frag_move_run prog X (16 + s) T hm1 bsT z1 [] R1 hR1.2.2.1 r1T
      let R2 := fun i => (run prog (3 * z1.length + 1) (Cfg.mk X R1)).regs i
      have ru1 : Runs prog (3 * z1.length + 1) X R1 (X + 5) R2 := regs_of prog _ X (X + 5) R1 mv1.1
      let d := inNext (nb s I) As
      have hsd : s < nb s I := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 16))
        (Nat.add_le_add_right (Nat.le_add_right s _) 17)
      -- the destination register is empty and not T
      have hdT : Nat.beq T d = false := by
        show Nat.beq T (inNext (nb s I) As) = false
        cases As with
        | nil => exact beq_gt T 16 h16T
        | cons _ _ => exact beq_lt T _ (Nat.lt_of_lt_of_le (Nat.lt_trans hTs hsd) (Nat.le_add_left _ 13))
      have hRd : R2 d = [] := by
        show (run prog (3 * z1.length + 1) (Cfg.mk X R1)).regs (inNext (nb s I) As) = []
        cases As with
        | nil =>
          show (run prog (3 * z1.length + 1) (Cfg.mk X R1)).regs 16 = []
          rw [mv1.2.2.2 16 (beq_lt 16 _ (Nat.lt_add_of_pos_right (Nat.lt_trans (Nat.zero_lt_succ 15) h16s)))
            (beq_lt 16 T h16T)]
          exact r116
        | cons _ _ =>
          have e : 13 + nb s I = (maxR I + 30) + s := by
            show 13 + (s + maxR I + 17) = _
            generalize maxR I = a
            lib_nat
          show (run prog (3 * z1.length + 1) (Cfg.mk X R1)).regs (13 + nb s I) = []
          rw [mv1.2.2.2 (13 + nb s I) (by rw [e]; exact beq_gt _ _ (by
              have e2 : (maxR I + 30) + s = (16 + s) + (maxR I + 14) := by generalize maxR I = a; lib_nat
              rw [e2]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)))
            (beq_gt _ T (Nat.lt_of_lt_of_le (Nat.lt_trans hTs hsd) (Nat.le_add_left _ 13))), e]
          exact hR1.2.2.2.2 _ (by
            have e3 : maxR I + 30 = (maxR I + 17) + 13 := by generalize maxR I = a; lib_nat
            rw [e3]; exact Nat.le_add_right _ _)
      have r2T : R2 T = revApp z1 [] := mv1.2.2.1
      have mv2 := frag_move_run prog (X + 5) T d hm2 hdT (revApp z1 []) [] R2 r2T hRd
      let R3 := fun i => (run prog (3 * (revApp z1 []).length + 1) (Cfg.mk (X + 5) R2)).regs i
      have ru2 : Runs prog (3 * (revApp z1 []).length + 1) (X + 5) R2 (X + 5 + 5) R3 :=
        regs_of prog _ (X + 5) (X + 5 + 5) R2 mv2.1
      have r3d : R3 d = z1 := by
        show (run prog (3 * (revApp z1 []).length + 1) (Cfg.mk (X + 5) R2)).regs d = z1
        rw [mv2.2.2.1]
        exact rev_rev z1
      -- registers other than T, d, 16 + s are as in R1
      have keep : forall i, Nat.beq i (16 + s) = false -> Nat.beq i T = false -> Nat.beq i d = false -> R3 i = R1 i := by
        intro i h1 h2 h3
        show (run prog (3 * (revApp z1 []).length + 1) (Cfg.mk (X + 5) R2)).regs i = R1 i
        rw [mv2.2.2.2 i h2 h3]
        exact mv1.2.2.2 i h1 h2
      have hzl : z1.length <= m := Found.Owf124.res_len I m y z1 hz
      refine Exists.intro (N1 + (3 * z1.length + 1) + (3 * (revApp z1 []).length + 1)) (Exists.intro R3
        (And.intro ?_ (And.intro ?_ ?_)))
      · rw [revApp_len]
        have e : 8 * m + 3 = (m + m + 1) + (3 * m + 1) + (3 * (m + 0) + 1) := by lib_nat
        rw [e]
        exact Nat.add_le_add (Nat.add_le_add hR1.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hzl) 1))
          (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (by show z1.length + 0 <= m + 0; exact hzl)) 1)
      · exact runs_seq prog _ _ o (X + 5) (X + 5 + 5) R R2 R3
          (runs_seq prog _ _ o X (X + 5) R R1 R2 hR1.2.1 ru1) ru2
      · have hsd' : T < nb s I := Nat.lt_trans hTs hsd
        refine Inv.mk ?_ ?_ ?_ ?_ hsd'
        · show Loc As (nb s I) R3 z1
          cases As with
          | nil => exact r3d
          | cons I' As' =>
            refine And.intro ?_ ?_
            · intro i
              cases hi : Nat.beq i 13 with
              | true =>
                have e : i = 13 := Found.Pnp2.beq_eq i 13 hi
                rw [e]
                show R3 (13 + nb s I) = inpR z1 13
                rw [inpR_13]
                exact r3d
              | false =>
                have big : 16 + s < i + nb s I := by
                  show 16 + s < i + (s + maxR I + 17)
                  have e : i + (s + maxR I + 17) = (16 + s) + (i + maxR I + 1) := by
                    generalize maxR I = a
                    lib_nat
                  rw [e]
                  exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
                rw [keep (i + nb s I) (beq_gt _ _ big) (beq_gt _ _ (Nat.lt_of_lt_of_le hsd' (Nat.le_add_left _ i)))
                  (by show Nat.beq (i + nb s I) (13 + nb s I) = false; rw [beq_add_r]; exact hi)]
                have e : i + nb s I = (i + maxR I + 17) + s := by
                  show i + (s + maxR I + 17) = _
                  generalize maxR I = a
                  lib_nat
                rw [e, hR1.2.2.2.2 _ (by
                  have e2 : i + maxR I + 17 = (maxR I + 17) + i := by generalize maxR I = a; lib_nat
                  rw [e2]; exact Nat.le_add_right _ _)]
                show [] = selR (Nat.beq i 13) z1 []
                rw [hi]
                rfl
            · have b1 : Nat.beq 16 (16 + s) = false := beq_lt 16 _ (Nat.lt_add_of_pos_right (Nat.lt_trans (Nat.zero_lt_succ 15) h16s))
              rw [keep 16 b1 (beq_lt 16 T h16T) (beq_lt 16 _ (by
                  show 16 < 13 + nb s I
                  exact Nat.lt_of_lt_of_le h16s (Nat.le_trans (Nat.le_of_lt hsd) (Nat.le_add_left _ 13))))]
              exact r116
        · intro j' hj1 hj2
          have hjT : 17 + j' < T := by
            have a : 17 + j' < 17 + j + (As.length + 1) := by
              have e : 17 + j + (As.length + 1) = 17 + (j + 1 + As.length) := by lib_nat
              rw [e]
              exact Nat.add_lt_add_left hj2 17
            exact Nat.lt_of_lt_of_le a hl
          have hjs : 17 + j' < s := Nat.lt_trans hjT hTs
          have hd' : Nat.beq (17 + j') d = false := by
            show Nat.beq (17 + j') (inNext (nb s I) As) = false
            cases As with
            | nil => exact beq_gt _ 16 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_right 17 j'))
            | cons _ _ => exact beq_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans hjs hsd) (Nat.le_add_left _ 13))
          rw [keep (17 + j') (beq_lt _ _ (Nat.lt_of_lt_of_le hjs (Nat.le_add_left s 16))) (beq_lt _ _ hjT) hd',
            hR1.2.2.2.1 (17 + j') hjs (beq_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj1) 17))]
          refine hinv.cnt j' (Nat.le_trans (Nat.le_succ j) hj1) ?_
          have e : j + (As.length + 1) = j + 1 + As.length := by lib_nat
          show j' < j + (As.length + 1)
          rw [e]
          exact hj2
        · exact mv2.2.1
        · have e : 17 + (j + 1) + As.length = 17 + j + (As.length + 1) := by lib_nat
          rw [e]
          exact hl

/-! ## All stages -/

theorem seg_some (prog : List Ins) (T m : Nat) (z : List Bool) :
    forall (As : List (List Ins)) (o j s : Nat) (y : List Bool) (R : Nat -> List Bool),
      Sub prog o (stg o j s T As) -> Inv T m j s As R y -> frun As m y = some z ->
      Exists fun N => Exists fun R' => N <= As.length * (8 * m + 3) /\
        Runs prog N o R (o + (stg o j s T As).length) R' /\ R' 16 = z := by
  intro As
  induction As with
  | nil =>
    intro o j s y R _ hinv hz
    have hz' : some y = some z := hz
    cases hz'
    exact Exists.intro 0 (Exists.intro R (And.intro (Nat.zero_le _) (And.intro (And.intro rfl (fun _ => rfl)) hinv.loc)))
  | cons I As ih =>
    intro o j s y R hsub hinv hz
    have hz' : Found.Owf124.pick (resRM I m y) (frun As m) none = some z := hz
    cases h1 : resRM I m y with
    | none => rw [h1] at hz'; cases hz'
    | some z1 =>
      rw [h1] at hz'
      cases stage_step prog T m j s I As o y z1 R hsub hinv h1 with
      | intro N1 hN1 =>
        cases hN1 with
        | intro R3 hR3 =>
          have hs : Sub prog o (blk o (17 + j) (relocP s I).length 0 (relocP s I) ++
              ((Found.Pnp20.move (16 + s) T).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2)) ++
              ((Found.Pnp20.move T (inNext (nb s I) As)).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2 + 5)) ++
              stg (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) (j + 1) (nb s I) T As))) := hsub
          have hr := sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_app_r _ _ _ _ hs))
          rw [blk_len, map_len, map_len] at hr
          cases ih _ (j + 1) (nb s I) z1 R3 hr hR3.2.2 hz' with
          | intro N' hN' =>
            cases hN' with
            | intro R' hR' =>
              refine Exists.intro (N1 + N') (Exists.intro R' (And.intro ?_ (And.intro ?_ hR'.2.2)))
              · have e : (As.length + 1) * (8 * m + 3) = (8 * m + 3) + As.length * (8 * m + 3) := by lib_nat
                show N1 + N' <= (As.length + 1) * (8 * m + 3)
                rw [e]
                exact Nat.add_le_add hR3.1 hR'.1
              · rw [stg_cons_len]
                exact runs_seq prog N1 N' o _ _ R R3 R' hR3.2.1 hR'.2.1

theorem seg_none (prog : List Ins) (T m : Nat) :
    forall (As : List (List Ins)) (o j s : Nat) (y : List Bool) (R : Nat -> List Bool),
      Sub prog o (stg o j s T As) -> Inv T m j s As R y -> frun As m y = none ->
      Exists fun N => Exists fun lp => (run prog N (Cfg.mk o R)).pc = lp /\ nthI prog lp = some (.jmp lp) := by
  intro As
  induction As with
  | nil => intro _ _ _ _ _ _ _ hz; cases hz
  | cons I As ih =>
    intro o j s y R hsub hinv hz
    have hs : Sub prog o (blk o (17 + j) (relocP s I).length 0 (relocP s I) ++
        ((Found.Pnp20.move (16 + s) T).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2)) ++
        ((Found.Pnp20.move T (inNext (nb s I) As)).map (shift (o + ((relocP s I).length + (relocP s I).length) + 2 + 5)) ++
        stg (o + ((relocP s I).length + (relocP s I).length) + 2 + 10) (j + 1) (nb s I) T As))) := hsub
    have hz' : Found.Owf124.pick (resRM I m y) (frun As m) none = none := hz
    have hloc : (forall i, R (i + s) = inpR y i) /\ R 16 = [] := hinv.loc
    have hCT : 17 + j < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le As.length)) _) hinv.lt)
    have hCs : 17 + j < s := Nat.lt_trans hCT hinv.Ts
    have hC : R (17 + j) = onesC m := hinv.cnt j (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
    cases h1 : resRM I m y with
    | none =>
      have hb := sub_app_l _ _ _ _ hs
      cases stage_none prog o (17 + j) s I hCs hb m y R hloc.1 hC h1 with
      | intro N hN =>
        refine Exists.intro N (Exists.intro _ (And.intro hN ?_))
        exact hb _ _ (nth_blk_end o (17 + j) (relocP s I).length (relocP s I) 0).2.1
    | some z1 =>
      rw [h1] at hz'
      cases stage_step prog T m j s I As o y z1 R hsub hinv h1 with
      | intro N1 hN1 =>
        cases hN1 with
        | intro R3 hR3 =>
          have hr := sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_app_r _ _ _ _ hs))
          rw [blk_len, map_len, map_len] at hr
          cases ih _ (j + 1) (nb s I) z1 R3 hr hR3.2.2 hz' with
          | intro N' hN' =>
            cases hN' with
            | intro lp hlp =>
              refine Exists.intro (N1 + N') (Exists.intro lp (And.intro ?_ hlp.2))
              rw [run_add]
              have ev := run_eqv prog N' _ _ (And.intro hR3.2.1.1 hR3.2.1.2 :
                Found.Pnp20.Eqv (run prog N1 (Cfg.mk o R)) (Cfg.mk _ R3))
              rw [ev.1]
              exact hlp.1

end Found.Owf130

#print axioms Found.Owf130.len_app
#print axioms Found.Owf130.map_len
#print axioms Found.Owf130.stg_cons_len
#print axioms Found.Owf130.regs_of
#print axioms Found.Owf130.stage_step
#print axioms Found.Owf130.seg_some
#print axioms Found.Owf130.seg_none
