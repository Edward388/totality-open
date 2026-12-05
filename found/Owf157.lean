/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 157. found/Owf157 -- the prefix stage (T332L, the run laws, 3).

  TKS reads enc y (1^n) and writes tk n y (the first n bits of y):
    * CM (6 instructions): while register 13 (holding 1^k) and register 4 are nonempty, move
      one bit of 4 onto 5; cm_run: register 5 gets the first k bits of 4, reversed, in front;
    * TKS = UNENC 13 1, MOVE 1 4, CM, MOVE 5 16; tks_res: the result within tkB steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf156

namespace Found.Owf157

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev revApp_len res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other)
open Found.Owf140 (uo_X uo_S uo_o)
open Found.Owf141 (tk)
open Found.Owf143 (tk_len)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR)

def CM : List Ins := [.pop 13 6 1 1, .pop 4 6 2 4, .push 5 false, .jmp 0, .push 5 true, .jmp 0]

theorem cm_run (prog : List Ins) (o : Nat) (hf : Frag prog o CM) : forall (k : Nat) (y : List Bool) (x : Nat -> List Bool),
    x 13 = tr k -> x 4 = y ->
    Exists fun N => Exists fun R => N <= 4 * k + 2 /\ Runs prog N o x (o + 6) R /\ R 5 = revApp (tk k y) (x 5) /\
      (forall i, Nat.beq i 4 = false -> Nat.beq i 5 = false -> Nat.beq i 13 = false -> R i = x i)
  | 0, y, x, h13, _ => by
    have s0 := run1_pop_nil prog o 13 (o + 6) (o + 1) (o + 1) (by have a := hf 0 _ rfl; rw [Nat.add_zero] at a; exact a) x h13
    have e : x 5 = revApp (tk 0 y) (x 5) := by cases y <;> rfl
    exact Exists.intro 1 (Exists.intro x (And.intro (Nat.le_add_left 1 _) (And.intro s0 (And.intro e
      (fun _ _ _ _ => rfl)))))
  | k + 1, y, x, h13, h4 => by
    have s0 := run1_pop_cons prog o 13 (o + 6) (o + 1) (o + 1) (by have a := hf 0 _ rfl; rw [Nat.add_zero] at a; exact a)
      x true (tr k) h13
    let x1 := upd x 13 (tr k)
    cases y with
    | nil =>
      have s1 := run1_pop_nil prog (o + 1) 4 (o + 6) (o + 2) (o + 4) (hf 1 _ rfl) x1 h4
      refine Exists.intro (1 + 1) (Exists.intro x1 (And.intro (Nat.le_add_left 2 _) (And.intro
        (runs_seq prog _ _ _ _ _ x x1 x1 s0 s1) (And.intro rfl (fun i _ _ a13 => upd_other x 13 i _ a13)))))
    | cons b y =>
      have s1 := run1_pop_cons prog (o + 1) 4 (o + 6) (o + 2) (o + 4) (hf 1 _ rfl) x1 b y h4
      let x2 := upd x1 4 y
      let x3 := upd x2 5 (b :: x2 5)
      have s23 : Runs prog (1 + 1) (Found.Pnp70.bsel b (o + 4) (o + 2)) x2 o x3 := by
        cases b with
        | false =>
          have a := runs_seq prog _ _ _ _ _ x2 x3 x3 (run1_push prog (o + 2) 5 false (hf 2 _ rfl) x2)
            (run1_jmp prog (o + 3) (o + 0) (hf 3 _ rfl) x3)
          exact a
        | true =>
          have a := runs_seq prog _ _ _ _ _ x2 x3 x3 (run1_push prog (o + 4) 5 true (hf 4 _ rfl) x2)
            (run1_jmp prog (o + 5) (o + 0) (hf 5 _ rfl) x3)
          exact a
      cases cm_run prog o hf k y x3 rfl rfl with
      | intro N hN =>
        cases hN with
        | intro R hR =>
          refine Exists.intro (1 + 1 + (1 + 1) + N) (Exists.intro R (And.intro ?_ (And.intro
            (runs_seq prog _ _ _ _ _ x x3 R (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s23) hR.2.1)
            (And.intro hR.2.2.1 ?_))))
          · rw [Nat.add_comm (1 + 1 + (1 + 1)) N]
            exact Nat.add_le_add_right hR.1 4
          · intro i a4 a5 a13
            rw [hR.2.2.2 i a4 a5 a13]
            show upd x2 5 _ i = x i
            rw [upd_other x2 5 i _ a5]
            exact (upd_other x1 4 i y a4).trans (upd_other x 13 i _ a13)

def TKS : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((move 1 4).map (shift 7) ++ (CM.map (shift 12) ++ (move 5 16).map (shift 18)))

def tkB (Y n : Nat) : Nat := (4 * Y + 2) + (3 * Y + 1) + (4 * n + 2) + (3 * n + 1)

theorem tks_res (n : Nat) (y : List Bool) (t : Nat) (ht : tkB y.length n <= t) :
    resRM TKS t (enc y (tr n)) = some (tk n y) := by
  let prog := TKS
  let x0 := inpR (enc y (tr n))
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have f0 : Frag prog 0 (Found.Pnp71.unencP 13 1) := sub_frag _ _ _ s0
  have f1 : Frag prog 7 (move 1 4) := sub_frag _ _ _ s1
  have f2 : Frag prog 12 CM := sub_frag _ _ _ s2
  have f3 : Frag prog 18 (move 5 16) := sub_frag _ _ _ r2
  have u1 := unR prog 0 1 f0 rfl y (tr n) x0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 1 x0 y (tr n)
  have a1 : U1 1 = revApp y [] := (uo_X 13 1 x0 y _).trans (congrArg (revApp y) (inp_other _ 1 rfl))
  have a13 : U1 13 = tr n := uo_S 13 1 rfl x0 y _
  have z1 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> U1 i = [] := fun i h1 h13 =>
    (uo_o 13 1 i h1 h13 x0 y _).trans (inp_other _ i h13)
  obtain ⟨M1, hM1⟩ := mvR prog 7 1 4 f1 rfl (revApp y []) U1 a1 (z1 4 rfl rfl)
  have b4 : M1 4 = y := hM1.2.1.trans (rev_rev y)
  have b13 : M1 13 = tr n := (hM1.2.2.2 13 rfl rfl).trans a13
  have b5 : M1 5 = [] := (hM1.2.2.2 5 rfl rfl).trans (z1 5 rfl rfl)
  have b16 : M1 16 = [] := (hM1.2.2.2 16 rfl rfl).trans (z1 16 rfl rfl)
  obtain ⟨N, R, hR⟩ := cm_run prog 12 f2 n y M1 b13 b4
  have r5 : R 5 = revApp (tk n y) [] := hR.2.2.1.trans (by rw [b5])
  have r16 : R 16 = [] := (hR.2.2.2 16 rfl rfl rfl).trans b16
  obtain ⟨M2, hM2⟩ := mvR prog 18 5 16 f3 rfl (revApp (tk n y) []) R r5 r16
  have all := runs_seq prog _ _ 0 18 23 _ R M2
    (runs_seq prog _ _ 0 12 18 _ M1 R (runs_seq prog _ _ 0 7 12 x0 U1 M1 u1 hM1.1) hR.2.1) hM2.1
  have e : 23 = prog.length := rfl
  rw [e] at all
  rw [res_of_runs prog _ t _ _ all ?_, hM2.2.1, rev_rev]
  refine Nat.le_trans ?_ ht
  have t2 : 3 * (revApp y []).length + 1 <= 3 * y.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
  have t4 : 3 * (revApp (tk n y) []).length + 1 <= 3 * n + 1 := by
    rw [len_revApp_nil]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (tk_len n y)) 1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) t2) hR.1) t4

end Found.Owf157

#print axioms Found.Owf157.cm_run
#print axioms Found.Owf157.tks_res
