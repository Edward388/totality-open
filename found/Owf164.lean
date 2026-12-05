/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 164. found/Owf164 -- the last stage of the predictor (T332L, the prediction law, 2).

  FinS reads enc (1^n) (enc [v0] (enc [v1] (enc [b0] q))) and writes the one bit
  cond (xb v0 v1) v1 b0 (the bit v1 when the two answers differ, the advice bit b0 otherwise):
    * BR (11 instructions): the branch on v0, v1 and b0; br_run;
    * fins_res: the result within finB n steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf163

namespace Found.Owf164

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf4 (resRM)
open Found.Owf7 (xb)
open Found.Owf125 (res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other)
open Found.Owf140 (uo_X uo_S uo_o)
open Found.Owf148 (unR)

def BR : List Ins :=
  [.pop 1 0 1 3, .pop 4 0 5 7, .jmp 0, .pop 4 0 9 5, .jmp 0, .pop 5 0 9 7, .jmp 0,
   .push 16 true, .jmp 11, .push 16 false, .jmp 11]

theorem br_run (prog : List Ins) (o : Nat) (hf : Frag prog o BR) (x : Nat -> List Bool) (v0 v1 b0 : Bool)
    (h1 : x 1 = [v0]) (h4 : x 4 = [v1]) (h5 : x 5 = [b0]) :
    Exists fun N => Exists fun R => N <= 5 /\ Runs prog N o x (o + 11) R /\ R 16 = cond (xb v0 v1) v1 b0 :: x 16 := by
  have f0 : nthI prog o = some (.pop 1 (o + 0) (o + 1) (o + 3)) := hf 0 _ rfl
  have a0 := run1_pop_cons prog o 1 (o + 0) (o + 1) (o + 3) f0 x v0 [] h1
  let x1 := upd x 1 []
  have g4 : x1 4 = [v1] := h4
  have g5 : x1 5 = [b0] := h5
  have g16 : x1 16 = x 16 := rfl
  have oT : forall y : Nat -> List Bool, Runs prog (1 + 1) (o + 7) y (o + 11) (upd y 16 (true :: y 16)) := fun y =>
    runs_seq prog 1 1 _ _ _ y _ _ (run1_push prog (o + 7) 16 true (hf 7 _ rfl) y)
      (run1_jmp prog (o + 7 + 1) (o + 11) (hf 8 _ rfl) _)
  have oF : forall y : Nat -> List Bool, Runs prog (1 + 1) (o + 9) y (o + 11) (upd y 16 (false :: y 16)) := fun y =>
    runs_seq prog 1 1 _ _ _ y _ _ (run1_push prog (o + 9) 16 false (hf 9 _ rfl) y)
      (run1_jmp prog (o + 9 + 1) (o + 11) (hf 10 _ rfl) _)
  cases v0 with
  | false =>
    have a1 := run1_pop_cons prog (o + 1) 4 (o + 0) (o + 5) (o + 7) (hf 1 _ rfl) x1 v1 [] g4
    let x2 := upd x1 4 []
    have k5 : x2 5 = [b0] := g5
    cases v1 with
    | false =>
      have a2 := run1_pop_cons prog (o + 5) 5 (o + 0) (o + 9) (o + 7) (hf 5 _ rfl) x2 b0 [] k5
      let x3 := upd x2 5 []
      cases b0 with
      | false =>
        exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl 5) (And.intro
          (runs_seq prog _ _ _ _ _ x x3 _ (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 a0 a1) a2) (oF x3))
          rfl)))
      | true =>
        exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl 5) (And.intro
          (runs_seq prog _ _ _ _ _ x x3 _ (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 a0 a1) a2) (oT x3))
          rfl)))
    | true =>
      exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_succ 4) (And.intro
        (runs_seq prog _ _ _ _ _ x x2 _ (runs_seq prog _ _ _ _ _ x x1 x2 a0 a1) (oT x2)) rfl)))
  | true =>
    have a1 := run1_pop_cons prog (o + 3) 4 (o + 0) (o + 9) (o + 5) (hf 3 _ rfl) x1 v1 [] g4
    let x2 := upd x1 4 []
    have k5 : x2 5 = [b0] := g5
    cases v1 with
    | false =>
      exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_succ 4) (And.intro
        (runs_seq prog _ _ _ _ _ x x2 _ (runs_seq prog _ _ _ _ _ x x1 x2 a0 a1) (oF x2)) rfl)))
    | true =>
      have a2 := run1_pop_cons prog (o + 5) 5 (o + 0) (o + 9) (o + 7) (hf 5 _ rfl) x2 b0 [] k5
      let x3 := upd x2 5 []
      cases b0 with
      | false =>
        exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl 5) (And.intro
          (runs_seq prog _ _ _ _ _ x x3 _ (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 a0 a1) a2) (oF x3))
          rfl)))
      | true =>
        exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl 5) (And.intro
          (runs_seq prog _ _ _ _ _ x x3 _ (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 a0 a1) a2) (oT x3))
          rfl)))

def FinS : List Ins :=
  (Found.Pnp71.unencP 13 2).map (shift 0) ++ ((Found.Pnp71.unencP 13 1).map (shift 7) ++
  ((Found.Pnp71.unencP 13 4).map (shift 14) ++ ((Found.Pnp71.unencP 13 5).map (shift 21) ++ BR.map (shift 28))))

def finB (n : Nat) : Nat := (4 * n + 2) + 6 + 6 + 6 + 5

theorem fins_res (n : Nat) (v0 v1 b0 : Bool) (q : List Bool) (t : Nat) (ht : finB n <= t) :
    resRM FinS t (enc (tr n) (enc [v0] (enc [v1] (enc [b0] q)))) = some [cond (xb v0 v1) v1 b0] := by
  let prog := FinS
  let x0 := inpR (enc (tr n) (enc [v0] (enc [v1] (enc [b0] q))))
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have f0 : Frag prog 0 (Found.Pnp71.unencP 13 2) := sub_frag _ _ _ s0
  have f1 : Frag prog 7 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s1
  have f2 : Frag prog 14 (Found.Pnp71.unencP 13 4) := sub_frag _ _ _ s2
  have f3 : Frag prog 21 (Found.Pnp71.unencP 13 5) := sub_frag _ _ _ s3
  have f4 : Frag prog 28 BR := sub_frag _ _ _ r3
  have u1 := unR prog 0 2 f0 rfl (tr n) _ x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 2 x0 (tr n) (enc [v0] (enc [v1] (enc [b0] q)))
  have u2 := unR prog 7 1 f1 rfl [v0] _ U1 (uo_S 13 2 rfl x0 _ _)
  let U2 := Found.Pnp71.unOut 13 1 U1 [v0] (enc [v1] (enc [b0] q))
  have u3 := unR prog 14 4 f2 rfl [v1] _ U2 (uo_S 13 1 rfl U1 _ _)
  let U3 := Found.Pnp71.unOut 13 4 U2 [v1] (enc [b0] q)
  have u4 := unR prog 21 5 f3 rfl [b0] _ U3 (uo_S 13 4 rfl U2 _ _)
  let U4 := Found.Pnp71.unOut 13 5 U3 [b0] q
  have z1 : forall i, Nat.beq i 2 = false -> Nat.beq i 13 = false -> U1 i = [] := fun i h2 h13 =>
    (uo_o 13 2 i h2 h13 x0 _ _).trans (inp_other _ i h13)
  have e1 : U4 1 = [v0] := (uo_o 13 5 1 rfl rfl U3 _ _).trans ((uo_o 13 4 1 rfl rfl U2 _ _).trans
    ((uo_X 13 1 U1 _ _).trans (congrArg (revApp [v0]) (z1 1 rfl rfl))))
  have e4 : U4 4 = [v1] := (uo_o 13 5 4 rfl rfl U3 _ _).trans ((uo_X 13 4 U2 _ _).trans
    (congrArg (revApp [v1]) ((uo_o 13 1 4 rfl rfl U1 _ _).trans (z1 4 rfl rfl))))
  have e5 : U4 5 = [b0] := (uo_X 13 5 U3 _ _).trans (congrArg (revApp [b0])
    ((uo_o 13 4 5 rfl rfl U2 _ _).trans ((uo_o 13 1 5 rfl rfl U1 _ _).trans (z1 5 rfl rfl))))
  have e16 : U4 16 = [] := (uo_o 13 5 16 rfl rfl U3 _ _).trans ((uo_o 13 4 16 rfl rfl U2 _ _).trans
    ((uo_o 13 1 16 rfl rfl U1 _ _).trans (z1 16 rfl rfl)))
  obtain ⟨N, R, hR⟩ := br_run prog 28 f4 U4 v0 v1 b0 e1 e4 e5
  have all := runs_seq prog _ _ 0 28 39 _ U4 R
    (runs_seq prog _ _ 0 21 28 _ U3 U4 (runs_seq prog _ _ 0 14 21 _ U2 U3
      (runs_seq prog _ _ 0 7 14 x0 U1 U2 u1 u2) u3) u4) hR.2.1
  have e : 39 = prog.length := rfl
  rw [e] at all
  rw [res_of_runs prog _ t _ _ all ?_, hR.2.2, e16]
  refine Nat.le_trans ?_ ht
  have t1 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [Found.Owf137.tr_len])
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 (Nat.le_refl 6)) (Nat.le_refl 6))
    (Nat.le_refl 6)) hR.1

end Found.Owf164

#print axioms Found.Owf164.br_run
#print axioms Found.Owf164.fins_res
