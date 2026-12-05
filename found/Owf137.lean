/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 137. found/Owf137 -- the small stages of the inversion test in the register
  model (T332L, DistLaw, 1).

    * flat_copy, flat_cnt, flat_nil: what a pop loop leaves on a copy, count or untouched
      register;
    * Prep: u (|u| = n+1) |-> enc (1^n) (enc u u), within prepB n steps (prep_res);
    * Ref: enc y u |-> enc (1^|y|) (enc y u) (ref_res);
    * EqS: enc z u |-> [beqL z u] (eqs_res).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf136

namespace Found.Owf137

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev revApp_len res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (regs_of)
open Found.Owf133 (pushI pushL selA loopF costL AllNe NotIn revDbl)
open Found.Owf134 (loopP bitsTo flatB lpAt_of)

/-! ## Loop values -/

theorem flat_copy (s : Nat) (a0 a1 : List (Nat × Bool)) (h0 : bitsTo s a0 = [false]) (h1 : bitsTo s a1 = [true]) :
    forall l : List Bool, flatB s a0 a1 l = l
  | [] => rfl
  | false :: l => by
    show bitsTo s a0 ++ flatB s a0 a1 l = false :: l
    rw [h0, flat_copy s a0 a1 h0 h1 l]; rfl
  | true :: l => by
    show bitsTo s a1 ++ flatB s a0 a1 l = true :: l
    rw [h1, flat_copy s a0 a1 h0 h1 l]; rfl

theorem flat_cnt (s : Nat) (a0 a1 : List (Nat × Bool)) (h0 : bitsTo s a0 = [true]) (h1 : bitsTo s a1 = [true]) :
    forall l : List Bool, flatB s a0 a1 l = tr l.length
  | [] => rfl
  | false :: l => by
    show bitsTo s a0 ++ flatB s a0 a1 l = true :: tr l.length
    rw [h0, flat_cnt s a0 a1 h0 h1 l]; rfl
  | true :: l => by
    show bitsTo s a1 ++ flatB s a0 a1 l = true :: tr l.length
    rw [h1, flat_cnt s a0 a1 h0 h1 l]; rfl

theorem revApp_tr (n : Nat) : revApp (tr n) [] = tr n := Found.Owf136.revApp_tr n

theorem revDbl_tr (n : Nat) (m : List Bool) : revDbl (tr n) m = dbl (tr n) ++ m := by
  have h := Found.Owf133.revDbl_eq (tr n) m
  rw [revApp_tr] at h
  exact h

theorem tr_len (n : Nat) : (tr n).length = n := Found.Pnp23.tr_len n

theorem inp_other (u : List Bool) (i : Nat) (h : Nat.beq i 13 = false) : inpR u i = [] := by
  show selR (Nat.beq i 13) u [] = []
  rw [h]; rfl

/-! ## Prep -/

def A0 : List (Nat × Bool) := [(1, false), (2, false), (3, true)]
def A1 : List (Nat × Bool) := [(1, true), (2, true), (3, true)]
def D0 : List (Nat × Bool) := [(16, false), (16, false)]
def D1 : List (Nat × Bool) := [(16, true), (16, false)]
def TT : List (Nat × Bool) := [(16, true), (16, true)]

def Prep : List Ins :=
  (loopP 13 A0 A1).map (shift 0) ++ ([Ins.pop 3 10 10 10] ++ ((Found.Pnp20.move 1 16).map (shift 10) ++
    (pushI TT ++ ((loopP 2 D0 D1).map (shift 17) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 26))))))

def prepB (n : Nat) : Nat :=
  (n + 1) * (3 + 2) + 1 + 1 + (3 * (n + 1) + 1) + 2 + ((n + 1) * (2 + 2) + 1) + 2 + (n * (2 + 2) + 1)

theorem tt_val (x : Nat -> List Bool) : pushL TT x 16 = true :: true :: x 16 := by
  show upd (upd x 16 (true :: x 16)) 16 (true :: upd x 16 (true :: x 16) 16) 16 = _
  rw [upd_same, upd_same]

theorem tt_other (x : Nat -> List Bool) (i : Nat) (h : Nat.beq i 16 = false) : pushL TT x i = x i :=
  Found.Owf133.pushL_notin TT x i (And.intro h (And.intro h True.intro))

theorem dbl16 (r : Nat) (h : Nat.beq 16 r = false) (l : List Bool) (x : Nat -> List Bool) :
    loopF r D0 D1 l x 16 = revDbl l (x 16) := Found.Owf133.dbl_val r 16 h l x

theorem prep_res (u : List Bool) (n : Nat) (hu : u.length = n + 1) (t : Nat) (ht : prepB n <= t) :
    resRM Prep t u = some (enc (tr n) (enc u u)) := by
  let x0 := inpR u
  have s0 : Sub Prep 0 ((loopP 13 A0 A1).map (shift 0)) := sub_app_l _ 0 _ _ (fun i ins hi => by rw [Nat.zero_add]; exact hi)
  have r0 : Sub Prep 9 ([Ins.pop 3 10 10 10] ++ ((Found.Pnp20.move 1 16).map (shift 10) ++
    (pushI TT ++ ((loopP 2 D0 D1).map (shift 17) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 26)))))) :=
    sub_app_r _ 0 _ _ (fun i ins hi => by rw [Nat.zero_add]; exact hi)
  have s1 : Sub Prep 9 [Ins.pop 3 10 10 10] := sub_app_l _ _ _ _ r0
  have r1 : Sub Prep 10 ((Found.Pnp20.move 1 16).map (shift 10) ++
    (pushI TT ++ ((loopP 2 D0 D1).map (shift 17) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 26))))) := sub_app_r _ _ _ _ r0
  have s2 : Sub Prep 10 ((Found.Pnp20.move 1 16).map (shift 10)) := sub_app_l _ _ _ _ r1
  have r2 : Sub Prep 15 (pushI TT ++ ((loopP 2 D0 D1).map (shift 17) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 26)))) :=
    sub_app_r _ _ _ _ r1
  have s3 : Sub Prep 15 (pushI TT) := sub_app_l _ _ _ _ r2
  have r3 : Sub Prep 17 ((loopP 2 D0 D1).map (shift 17) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 26))) := sub_app_r _ _ _ _ r2
  have s4 : Sub Prep 17 ((loopP 2 D0 D1).map (shift 17)) := sub_app_l _ _ _ _ r3
  have r4 : Sub Prep 24 (pushI TT ++ (loopP 3 D0 D1).map (shift 26)) := sub_app_r _ _ _ _ r3
  have s5 : Sub Prep 24 (pushI TT) := sub_app_l _ _ _ _ r4
  have s6 : Sub Prep 26 ((loopP 3 D0 D1).map (shift 26)) := sub_app_r _ _ _ _ r4
  -- the copy loop
  have l1 : Runs Prep (costL A0 A1 u) 0 x0 9 (loopF 13 A0 A1 u x0) :=
    Found.Owf133.loop_run Prep 0 13 A0 A1 (lpAt_of Prep 0 13 A0 A1 s0)
      (And.intro rfl (And.intro rfl (And.intro rfl True.intro))) (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))
      u x0 (inpR_13 u)
  let R1 := loopF 13 A0 A1 u x0
  have v1 : R1 1 = revApp u [] := by
    show loopF 13 A0 A1 u x0 1 = _
    rw [Found.Owf134.loopF_val 13 1 A0 A1 rfl, flat_copy 1 A0 A1 rfl rfl]; rfl
  have v2 : R1 2 = revApp u [] := by
    show loopF 13 A0 A1 u x0 2 = _
    rw [Found.Owf134.loopF_val 13 2 A0 A1 rfl, flat_copy 2 A0 A1 rfl rfl]; rfl
  have v3 : R1 3 = true :: tr n := by
    show loopF 13 A0 A1 u x0 3 = _
    rw [Found.Owf134.loopF_val 13 3 A0 A1 rfl, flat_cnt 3 A0 A1 rfl rfl, hu]
    show revApp (tr (n + 1)) [] = _
    rw [revApp_tr]; rfl
  have v16 : R1 16 = [] :=
    (Found.Owf133.loopF_other 13 A0 A1 16 rfl (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))
      (And.intro rfl (And.intro rfl (And.intro rfl True.intro))) u x0).trans rfl
  -- drop one 1
  have p1 : Runs Prep 1 9 R1 10 (upd R1 3 (tr n)) :=
    Found.Pnp70.run1_pop_cons Prep 9 3 10 10 10 (s1 0 _ rfl) R1 true (tr n) v3
  let R2 := upd R1 3 (tr n)
  -- MOVE 1 16
  have m1 := frag_move_run Prep 10 1 16 (sub_frag _ _ _ s2) rfl (revApp u []) [] R2
    ((upd_other R1 3 1 _ rfl).trans v1) ((upd_other R1 3 16 _ rfl).trans v16)
  let R3 := fun i => (run Prep (3 * (revApp u []).length + 1) (Cfg.mk 10 R2)).regs i
  have q3 : Runs Prep (3 * (revApp u []).length + 1) 10 R2 15 R3 := regs_of Prep _ _ _ R2 m1.1
  have w16 : R3 16 = u := m1.2.2.1.trans (rev_rev u)
  have w2 : R3 2 = revApp u [] := (m1.2.2.2 2 rfl rfl).trans ((upd_other R1 3 2 _ rfl).trans v2)
  have w3 : R3 3 = tr n := (m1.2.2.2 3 rfl rfl).trans (upd_same R1 3 _)
  -- push 1 1
  have p2 : Runs Prep 2 15 R3 17 (pushL TT R3) := Found.Owf133.pushes_run Prep TT 15 R3 s3
  let R4 := pushL TT R3
  -- DBL 2 16
  have l2 : Runs Prep (costL D0 D1 (revApp u [])) 17 R4 24 (loopF 2 D0 D1 (revApp u []) R4) :=
    Found.Owf133.loop_run Prep 17 2 D0 D1 (lpAt_of Prep 17 2 D0 D1 s4)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
      (revApp u []) R4 ((tt_other R3 2 rfl).trans w2)
  let R5 := loopF 2 D0 D1 (revApp u []) R4
  have y16 : R5 16 = dbl u ++ true :: true :: u := by
    show loopF 2 D0 D1 (revApp u []) R4 16 = _
    rw [dbl16 2 rfl, Found.Owf133.revDbl_eq]
    show dbl u ++ pushL TT R3 16 = _
    rw [tt_val, w16]
  have y3 : R5 3 = tr n := by
    show loopF 2 D0 D1 (revApp u []) R4 3 = _
    rw [Found.Owf133.loopF_other 2 D0 D1 3 rfl (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))]
    exact (tt_other R3 3 rfl).trans w3
  -- push 1 1
  have p3 : Runs Prep 2 24 R5 26 (pushL TT R5) := Found.Owf133.pushes_run Prep TT 24 R5 s5
  let R6 := pushL TT R5
  -- DBL 3 16
  have l3 : Runs Prep (costL D0 D1 (tr n)) 26 R6 33 (loopF 3 D0 D1 (tr n) R6) :=
    Found.Owf133.loop_run Prep 26 3 D0 D1 (lpAt_of Prep 26 3 D0 D1 s6)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
      (tr n) R6 ((tt_other R5 3 rfl).trans y3)
  have z16 : loopF 3 D0 D1 (tr n) R6 16 = enc (tr n) (enc u u) := by
    rw [dbl16 3 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT R5 16 = _
    rw [tt_val, y16]
    rfl
  have all := runs_seq Prep _ _ 0 26 33 _ R6 _
    (runs_seq Prep _ _ 0 24 26 _ R5 R6
      (runs_seq Prep _ _ 0 17 24 _ R4 R5
        (runs_seq Prep _ _ 0 15 17 _ R3 R4
          (runs_seq Prep _ _ 0 10 15 _ R2 R3
            (runs_seq Prep _ _ 0 9 10 x0 R1 R2 l1 p1) q3) p2) l2) p3) l3
  rw [res_of_runs Prep _ t _ _ all ?_, z16]
  refine Nat.le_trans ?_ ht
  have c1 := Found.Owf133.cost_le A0 A1 3 (Nat.le_refl 3) (Nat.le_refl 3) u
  have c2 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp u [])
  have c3 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
  rw [hu] at c1
  rw [revApp_len, hu] at c2
  rw [tr_len] at c3
  have e4 : (revApp u []).length = n + 1 := (revApp_len u []).trans hu
  rw [e4]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c1
    (Nat.le_refl 1)) (Nat.le_refl _)) (Nat.le_refl 2)) c2) (Nat.le_refl 2)) c3

/-! ## Ref: enc y u |-> enc (1^|y|) (enc y u) -/

def C0 : List (Nat × Bool) := [(2, false), (3, true)]
def C1 : List (Nat × Bool) := [(2, true), (3, true)]

def Ref : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((loopP 1 C0 C1).map (shift 7) ++
    ((Found.Pnp20.move 2 4).map (shift 14) ++ ((Found.Pnp20.move 13 5).map (shift 19) ++
    ((Found.Pnp20.move 5 16).map (shift 24) ++ (pushI TT ++ ((loopP 4 D0 D1).map (shift 31) ++
    (pushI TT ++ (loopP 3 D0 D1).map (shift 40))))))))

def refB (Y U : Nat) : Nat :=
  4 * Y + 2 + (Y * (2 + 2) + 1) + (3 * Y + 1) + (3 * U + 1) + (3 * U + 1) + 2 + (Y * (2 + 2) + 1) + 2 + (Y * (2 + 2) + 1)

theorem ref_res (y u : List Bool) (t : Nat) (ht : refB y.length u.length <= t) :
    resRM Ref t (enc y u) = some (enc (tr y.length) (enc y u)) := by
  let x0 := inpR (enc y u)
  have h0 : Sub Ref 0 Ref := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 : Sub Ref 0 ((Found.Pnp71.unencP 13 1).map (shift 0)) := sub_app_l _ _ _ _ h0
  have r0 : Sub Ref 7 ((loopP 1 C0 C1).map (shift 7) ++
    ((Found.Pnp20.move 2 4).map (shift 14) ++ ((Found.Pnp20.move 13 5).map (shift 19) ++
    ((Found.Pnp20.move 5 16).map (shift 24) ++ (pushI TT ++ ((loopP 4 D0 D1).map (shift 31) ++
    (pushI TT ++ (loopP 3 D0 D1).map (shift 40)))))))) := sub_app_r _ _ _ _ h0
  have s1 : Sub Ref 7 ((loopP 1 C0 C1).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 : Sub Ref 14 ((Found.Pnp20.move 2 4).map (shift 14) ++ ((Found.Pnp20.move 13 5).map (shift 19) ++
    ((Found.Pnp20.move 5 16).map (shift 24) ++ (pushI TT ++ ((loopP 4 D0 D1).map (shift 31) ++
    (pushI TT ++ (loopP 3 D0 D1).map (shift 40))))))) := sub_app_r _ _ _ _ r0
  have s2 : Sub Ref 14 ((Found.Pnp20.move 2 4).map (shift 14)) := sub_app_l _ _ _ _ r1
  have r2 : Sub Ref 19 ((Found.Pnp20.move 13 5).map (shift 19) ++
    ((Found.Pnp20.move 5 16).map (shift 24) ++ (pushI TT ++ ((loopP 4 D0 D1).map (shift 31) ++
    (pushI TT ++ (loopP 3 D0 D1).map (shift 40)))))) := sub_app_r _ _ _ _ r1
  have s3 : Sub Ref 19 ((Found.Pnp20.move 13 5).map (shift 19)) := sub_app_l _ _ _ _ r2
  have r3 : Sub Ref 24 ((Found.Pnp20.move 5 16).map (shift 24) ++ (pushI TT ++ ((loopP 4 D0 D1).map (shift 31) ++
    (pushI TT ++ (loopP 3 D0 D1).map (shift 40))))) := sub_app_r _ _ _ _ r2
  have s4 : Sub Ref 24 ((Found.Pnp20.move 5 16).map (shift 24)) := sub_app_l _ _ _ _ r3
  have r4 : Sub Ref 29 (pushI TT ++ ((loopP 4 D0 D1).map (shift 31) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 40)))) :=
    sub_app_r _ _ _ _ r3
  have s5 : Sub Ref 29 (pushI TT) := sub_app_l _ _ _ _ r4
  have r5 : Sub Ref 31 ((loopP 4 D0 D1).map (shift 31) ++ (pushI TT ++ (loopP 3 D0 D1).map (shift 40))) := sub_app_r _ _ _ _ r4
  have s6 : Sub Ref 31 ((loopP 4 D0 D1).map (shift 31)) := sub_app_l _ _ _ _ r5
  have r6 : Sub Ref 38 (pushI TT ++ (loopP 3 D0 D1).map (shift 40)) := sub_app_r _ _ _ _ r5
  have s7 : Sub Ref 38 (pushI TT) := sub_app_l _ _ _ _ r6
  have s8 : Sub Ref 40 ((loopP 3 D0 D1).map (shift 40)) := sub_app_r _ _ _ _ r6
  -- UNENC 13 1
  have u0 := Found.Pnp71.unenc_run Ref 0 13 1 (Found.Pnp71.unAt_of_frag Ref 0 13 1 (sub_frag _ _ _ s0)) rfl u y x0 (inpR_13 _)
  let R1 := Found.Pnp71.unOut 13 1 x0 y u
  have a1 : R1 1 = revApp y [] := upd_same _ 1 _
  have a13 : R1 13 = u := (upd_other _ 1 13 _ rfl).trans (upd_same _ 13 _)
  have aO : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> R1 i = [] := fun i h1 h2 =>
    (upd_other _ 1 i _ h1).trans ((upd_other _ 13 i _ h2).trans (inp_other _ i h2))
  -- copy-count loop on 1
  have l1 : Runs Ref (costL C0 C1 (revApp y [])) 7 R1 14 (loopF 1 C0 C1 (revApp y []) R1) :=
    Found.Owf133.loop_run Ref 7 1 C0 C1 (lpAt_of Ref 7 1 C0 C1 s1)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp y []) R1 a1
  let R2 := loopF 1 C0 C1 (revApp y []) R1
  have mc := Found.Owf134.movecnt_val 1 2 3 rfl rfl rfl (revApp y []) R1
  have b2 : R2 2 = y := mc.1.trans ((congrArg (revApp (revApp y [])) (aO 2 rfl rfl)).trans (rev_rev y))
  have b3 : R2 3 = tr y.length := by
    refine mc.2.trans ?_
    rw [aO 3 rfl rfl, revApp_len, revApp_tr]
    rfl
  have bo : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> R2 i = R1 i := fun i h1 h2 h3 =>
    Found.Owf133.loopF_other 1 C0 C1 i h1 (And.intro h2 (And.intro h3 True.intro)) (And.intro h2 (And.intro h3 True.intro)) _ _
  -- MOVE 2 4
  have m2 := frag_move_run Ref 14 2 4 (sub_frag _ _ _ s2) rfl y [] R2 b2 ((bo 4 rfl rfl rfl).trans (aO 4 rfl rfl))
  let R3 := fun i => (run Ref (3 * y.length + 1) (Cfg.mk 14 R2)).regs i
  have q3 : Runs Ref (3 * y.length + 1) 14 R2 19 R3 := regs_of Ref _ _ _ R2 m2.1
  have c4 : R3 4 = revApp y [] := m2.2.2.1
  have c3 : R3 3 = tr y.length := (m2.2.2.2 3 rfl rfl).trans b3
  have c13 : R3 13 = u := (m2.2.2.2 13 rfl rfl).trans ((bo 13 rfl rfl rfl).trans a13)
  have c5 : R3 5 = [] := (m2.2.2.2 5 rfl rfl).trans ((bo 5 rfl rfl rfl).trans (aO 5 rfl rfl))
  have c16 : R3 16 = [] := (m2.2.2.2 16 rfl rfl).trans ((bo 16 rfl rfl rfl).trans (aO 16 rfl rfl))
  -- MOVE 13 5
  have m3 := frag_move_run Ref 19 13 5 (sub_frag _ _ _ s3) rfl u [] R3 c13 c5
  let R4 := fun i => (run Ref (3 * u.length + 1) (Cfg.mk 19 R3)).regs i
  have q4 : Runs Ref (3 * u.length + 1) 19 R3 24 R4 := regs_of Ref _ _ _ R3 m3.1
  have d5 : R4 5 = revApp u [] := m3.2.2.1
  have d16 : R4 16 = [] := (m3.2.2.2 16 rfl rfl).trans c16
  have d4 : R4 4 = revApp y [] := (m3.2.2.2 4 rfl rfl).trans c4
  have d3 : R4 3 = tr y.length := (m3.2.2.2 3 rfl rfl).trans c3
  -- MOVE 5 16
  have m4 := frag_move_run Ref 24 5 16 (sub_frag _ _ _ s4) rfl (revApp u []) [] R4 d5 d16
  let R5 := fun i => (run Ref (3 * (revApp u []).length + 1) (Cfg.mk 24 R4)).regs i
  have q5 : Runs Ref (3 * (revApp u []).length + 1) 24 R4 29 R5 := regs_of Ref _ _ _ R4 m4.1
  have e16 : R5 16 = u := m4.2.2.1.trans (rev_rev u)
  have e4 : R5 4 = revApp y [] := (m4.2.2.2 4 rfl rfl).trans d4
  have e3 : R5 3 = tr y.length := (m4.2.2.2 3 rfl rfl).trans d3
  -- push 1 1
  have p6 : Runs Ref 2 29 R5 31 (pushL TT R5) := Found.Owf133.pushes_run Ref TT 29 R5 s5
  let R6 := pushL TT R5
  -- DBL 4 16
  have l7 : Runs Ref (costL D0 D1 (revApp y [])) 31 R6 38 (loopF 4 D0 D1 (revApp y []) R6) :=
    Found.Owf133.loop_run Ref 31 4 D0 D1 (lpAt_of Ref 31 4 D0 D1 s6)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
      (revApp y []) R6 ((tt_other R5 4 rfl).trans e4)
  let R7 := loopF 4 D0 D1 (revApp y []) R6
  have f16 : R7 16 = enc y u := by
    show loopF 4 D0 D1 (revApp y []) R6 16 = _
    rw [dbl16 4 rfl, Found.Owf133.revDbl_eq]
    show dbl y ++ pushL TT R5 16 = _
    rw [tt_val, e16]; rfl
  have f3 : R7 3 = tr y.length := by
    show loopF 4 D0 D1 (revApp y []) R6 3 = _
    rw [Found.Owf133.loopF_other 4 D0 D1 3 rfl (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))]
    exact (tt_other R5 3 rfl).trans e3
  -- push 1 1
  have p8 : Runs Ref 2 38 R7 40 (pushL TT R7) := Found.Owf133.pushes_run Ref TT 38 R7 s7
  let R8 := pushL TT R7
  -- DBL 3 16
  have l9 : Runs Ref (costL D0 D1 (tr y.length)) 40 R8 47 (loopF 3 D0 D1 (tr y.length) R8) :=
    Found.Owf133.loop_run Ref 40 3 D0 D1 (lpAt_of Ref 40 3 D0 D1 s8)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro))
      (tr y.length) R8 ((tt_other R7 3 rfl).trans f3)
  have z16 : loopF 3 D0 D1 (tr y.length) R8 16 = enc (tr y.length) (enc y u) := by
    rw [dbl16 3 rfl, revDbl_tr]
    show dbl (tr y.length) ++ pushL TT R7 16 = _
    rw [tt_val, f16]
    rfl
  have all := runs_seq Ref _ _ 0 40 47 _ R8 _
    (runs_seq Ref _ _ 0 38 40 _ R7 R8
      (runs_seq Ref _ _ 0 31 38 _ R6 R7
        (runs_seq Ref _ _ 0 29 31 _ R5 R6
          (runs_seq Ref _ _ 0 24 29 _ R4 R5
            (runs_seq Ref _ _ 0 19 24 _ R3 R4
              (runs_seq Ref _ _ 0 14 19 _ R2 R3
                (runs_seq Ref _ _ 0 7 14 x0 R1 R2 u0 l1) q3) q4) q5) p6) l7) p8) l9
  rw [res_of_runs Ref _ t _ _ all ?_, z16]
  refine Nat.le_trans ?_ ht
  have k1 := Found.Owf133.cost_le C0 C1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp y [])
  have k2 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp y [])
  have k3 := Found.Owf133.cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr y.length)
  rw [revApp_len] at k1 k2
  rw [tr_len] at k3
  rw [revApp_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) k1) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _))
    (Nat.le_refl 2)) k2) (Nat.le_refl 2)) k3

/-! ## EqS: enc z u |-> [beqL z u] -/

def EqS : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp20.move 13 2).map (shift 7) ++
    ((Found.Pnp20.move 1 3).map (shift 12) ++ ((Found.Pnp20.move 2 4).map (shift 17) ++
    (Found.Pnp70.eqP 3 4 16).map (shift 22))))

def eqB (Z U : Nat) : Nat :=
  4 * Z + 2 + (3 * U + 1) + (3 * Z + 1) + (3 * U + 1) + (Z + Z + 4)

theorem eqs_res (z u : List Bool) (t : Nat) (ht : eqB z.length u.length <= t) :
    resRM EqS t (enc z u) = some [Found.Owf1.beqL z u] := by
  let x0 := inpR (enc z u)
  have h0 : Sub EqS 0 EqS := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 : Sub EqS 0 ((Found.Pnp71.unencP 13 1).map (shift 0)) := sub_app_l _ _ _ _ h0
  have r0 : Sub EqS 7 ((Found.Pnp20.move 13 2).map (shift 7) ++
    ((Found.Pnp20.move 1 3).map (shift 12) ++ ((Found.Pnp20.move 2 4).map (shift 17) ++
    (Found.Pnp70.eqP 3 4 16).map (shift 22)))) := sub_app_r _ _ _ _ h0
  have s1 : Sub EqS 7 ((Found.Pnp20.move 13 2).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 : Sub EqS 12 ((Found.Pnp20.move 1 3).map (shift 12) ++ ((Found.Pnp20.move 2 4).map (shift 17) ++
    (Found.Pnp70.eqP 3 4 16).map (shift 22))) := sub_app_r _ _ _ _ r0
  have s2 : Sub EqS 12 ((Found.Pnp20.move 1 3).map (shift 12)) := sub_app_l _ _ _ _ r1
  have r2 : Sub EqS 17 ((Found.Pnp20.move 2 4).map (shift 17) ++ (Found.Pnp70.eqP 3 4 16).map (shift 22)) :=
    sub_app_r _ _ _ _ r1
  have s3 : Sub EqS 17 ((Found.Pnp20.move 2 4).map (shift 17)) := sub_app_l _ _ _ _ r2
  have s4 : Sub EqS 22 ((Found.Pnp70.eqP 3 4 16).map (shift 22)) := sub_app_r _ _ _ _ r2
  have u0 := Found.Pnp71.unenc_run EqS 0 13 1 (Found.Pnp71.unAt_of_frag EqS 0 13 1 (sub_frag _ _ _ s0)) rfl u z x0 (inpR_13 _)
  let R1 := Found.Pnp71.unOut 13 1 x0 z u
  have a1 : R1 1 = revApp z [] := upd_same _ 1 _
  have a13 : R1 13 = u := (upd_other _ 1 13 _ rfl).trans (upd_same _ 13 _)
  have aO : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> R1 i = [] := fun i h1 h2 =>
    (upd_other _ 1 i _ h1).trans ((upd_other _ 13 i _ h2).trans (inp_other _ i h2))
  have m1 := frag_move_run EqS 7 13 2 (sub_frag _ _ _ s1) rfl u [] R1 a13 (aO 2 rfl rfl)
  let R2 := fun i => (run EqS (3 * u.length + 1) (Cfg.mk 7 R1)).regs i
  have q2 : Runs EqS (3 * u.length + 1) 7 R1 12 R2 := regs_of EqS _ _ _ R1 m1.1
  have b2 : R2 2 = revApp u [] := m1.2.2.1
  have b1 : R2 1 = revApp z [] := (m1.2.2.2 1 rfl rfl).trans a1
  have b3 : R2 3 = [] := (m1.2.2.2 3 rfl rfl).trans (aO 3 rfl rfl)
  have b4 : R2 4 = [] := (m1.2.2.2 4 rfl rfl).trans (aO 4 rfl rfl)
  have b16 : R2 16 = [] := (m1.2.2.2 16 rfl rfl).trans (aO 16 rfl rfl)
  have m2 := frag_move_run EqS 12 1 3 (sub_frag _ _ _ s2) rfl (revApp z []) [] R2 b1 b3
  let R3 := fun i => (run EqS (3 * (revApp z []).length + 1) (Cfg.mk 12 R2)).regs i
  have q3 : Runs EqS (3 * (revApp z []).length + 1) 12 R2 17 R3 := regs_of EqS _ _ _ R2 m2.1
  have c3 : R3 3 = z := m2.2.2.1.trans (rev_rev z)
  have c2 : R3 2 = revApp u [] := (m2.2.2.2 2 rfl rfl).trans b2
  have c4 : R3 4 = [] := (m2.2.2.2 4 rfl rfl).trans b4
  have c16 : R3 16 = [] := (m2.2.2.2 16 rfl rfl).trans b16
  have m3 := frag_move_run EqS 17 2 4 (sub_frag _ _ _ s3) rfl (revApp u []) [] R3 c2 c4
  let R4 := fun i => (run EqS (3 * (revApp u []).length + 1) (Cfg.mk 17 R3)).regs i
  have q4 : Runs EqS (3 * (revApp u []).length + 1) 17 R3 22 R4 := regs_of EqS _ _ _ R3 m3.1
  have d4 : R4 4 = u := m3.2.2.1.trans (rev_rev u)
  have d3 : R4 3 = z := (m3.2.2.2 3 rfl rfl).trans c3
  have d16 : R4 16 = [] := (m3.2.2.2 16 rfl rfl).trans c16
  cases Found.Pnp70.eq_run EqS 22 3 4 16 (Found.Pnp70.eqAt_of_frag EqS 22 3 4 16 (sub_frag _ _ _ s4)) rfl rfl rfl z u R4 d3 d4 with
  | intro N hN =>
    cases hN with
    | intro R5 hR5 =>
      have all := runs_seq EqS _ _ 0 22 29 _ R4 R5
        (runs_seq EqS _ _ 0 17 22 _ R3 R4
          (runs_seq EqS _ _ 0 12 17 _ R2 R3
            (runs_seq EqS _ _ 0 7 12 x0 R1 R2 u0 q2) q3) q4) hR5.2.1
      rw [res_of_runs EqS _ t _ _ all ?_, hR5.2.2.1, d16]
      refine Nat.le_trans ?_ ht
      rw [revApp_len, revApp_len]
      exact Nat.add_le_add (Nat.le_refl _) hR5.1

end Found.Owf137

#print axioms Found.Owf137.flat_copy
#print axioms Found.Owf137.flat_cnt
#print axioms Found.Owf137.revApp_tr
#print axioms Found.Owf137.revDbl_tr
#print axioms Found.Owf137.tr_len
#print axioms Found.Owf137.inp_other
#print axioms Found.Owf137.tt_val
#print axioms Found.Owf137.tt_other
#print axioms Found.Owf137.dbl16
#print axioms Found.Owf137.prep_res
#print axioms Found.Owf137.ref_res
#print axioms Found.Owf137.eqs_res
