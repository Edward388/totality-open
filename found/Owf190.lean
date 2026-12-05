/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 190. found/Owf190 -- the stage computing the seed split point n = nOf (Nl kI) N
  (T332L, computing FG, 6).

  NS (40 instructions) reads enc (1^N) p and writes enc (1^n) p, where n is the number with
  (n + 1)^2 <= N + 1 < (n + 2)^2: UNENC puts 1^N on register 1, one more mark on 1 and the odd
  number 1 on 2 start the square root block SQ (Owf189), which ends with 1^(n+1) on 4; one pop
  leaves 1^n, and p is moved to 16 and encoded behind 1^n.
    * nOf_char: (n + 1)^2 <= N + 1 < (n + 2)^2 gives n = nOf (Nl kI) N;
    * ns_res: the result within nsB steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf189
import found.Owf123

namespace Found.Owf190

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push run1_pop_cons)
open Found.Owf4 (resRM)
open Found.Owf48 (nOf nOf_ge nOf_le)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR unR)
open Found.Owf187 (CompR compR_stage)
open Found.Owf189 (SQ sq_run)

theorem nOf_char (N n : Nat) (h1 : (n + 1) * (n + 1) <= N + 1) (h2 : N + 1 < (n + 2) * (n + 2)) :
    nOf (Nl kI) N = n := by
  have eL : forall m, (m + 1) * (m + 1) = Nl kI m + 1 := by
    intro m
    show _ = m + (m + 1) * m + 1
    lib_nat
  have hl : Nl kI n <= N := by
    rw [eL n] at h1
    exact Nat.le_of_succ_le_succ h1
  have hg : N < Nl kI (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, eL (n + 1)] at h2
    exact Nat.lt_of_succ_lt_succ h2
  have hn : n <= N := Nat.le_trans (Nat.le_add_right n _) hl
  refine Nat.le_antisymm ?_ (nOf_ge (Nl kI) N n hl hn)
  cases Nat.lt_or_ge (nOf (Nl kI) N) (n + 1) with
  | inl h => exact Nat.le_of_succ_le_succ h
  | inr h =>
    have a := Nat.le_trans (Found.Owf123.Nl_mono _ _ h) (nOf_le (Nl kI) N (Nat.zero_le _))
    exact absurd (Nat.lt_of_lt_of_le hg a) (Nat.lt_irrefl N)

def NS : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ([.push 1 true, .push 2 true] ++ (SQ.map (shift 9) ++
    ([.pop 4 21 21 21] ++ ((move 13 12).map (shift 21) ++ ((move 12 16).map (shift 26) ++
    (pushI TT ++ (loopP 4 D0 D1).map (shift 33)))))))

def nsB (N P : Nat) : Nat :=
  (4 * N + 2) + 1 + 1 + (N + 1 + 1) * (14 * (0 + (N + 1)) + 20) + 1 + (3 * P + 1) + (3 * P + 1) + 2 +
    (N * (2 + 2) + 1)

theorem ns_res (N : Nat) (p : List Bool) (t : Nat) (ht : nsB N p.length <= t) :
    resRM NS t (enc (tr N) p) = some (enc (tr (nOf (Nl kI) N)) p) := by
  let prog := NS
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub prog 7 [.push 1 true, .push 2 true] := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub prog 9 (SQ.map (shift 9)) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog 20 [.pop 4 21 21 21] := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub prog 21 ((move 13 12).map (shift 21)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub prog 26 ((move 12 16).map (shift 26)) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog 31 (pushI TT) := sub_app_l _ _ _ _ r5
  have s7 : Sub prog 33 ((loopP 4 D0 D1).map (shift 33)) := sub_app_r _ _ _ _ r5
  let x0 := inpR (enc (tr N) p)
  have u1 := unR prog 0 1 (sub_frag _ _ _ s0) rfl (tr N) p x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 (tr N) p
  have k1 : forall i, Nat.beq i 1 = false -> Nat.beq i 13 = false -> x1 i = [] := fun i a b =>
    (uo_o 13 1 i a b x0 _ _).trans (inp_other _ i b)
  have a1 : x1 1 = tr N := (uo_X 13 1 x0 (tr N) p).trans ((congrArg (revApp (tr N)) (inp_other _ 1 rfl)).trans (revApp_tr N))
  have a13 : x1 13 = p := uo_S 13 1 rfl x0 _ _
  have q1 := run1_push prog (7 + 0) 1 true (s1 0 _ rfl) x1
  let x2 := upd x1 1 (true :: x1 1)
  have q2 := run1_push prog (7 + 1) 2 true (s1 1 _ rfl) x2
  let x3 := upd x2 2 (true :: x2 2)
  have k3 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> x3 i = x1 i := fun i a b =>
    (upd_other x2 2 i _ b).trans (upd_other x1 1 i _ a)
  have b1 : x3 1 = tr (N + 1) := by
    show upd x2 2 _ 1 = true :: tr N
    rw [upd_other x2 2 1 _ rfl]
    show upd x1 1 (true :: x1 1) 1 = _
    rw [upd_same, a1]
  have b2 : x3 2 = tr (2 * 0 + 1) := by
    show upd x2 2 (true :: x2 2) 2 = true :: []
    rw [upd_same]
    exact congrArg (true :: ·) ((upd_other x1 1 2 _ rfl).trans (k1 2 rfl rfl))
  have ⟨j, NQ, y, hy⟩ := sq_run prog 9 (sub_frag _ _ _ s2) (N + 1) (N + 1) 0 x3 (Nat.le_refl _) b1 b2
    ((k3 3 rfl rfl).trans (k1 3 rfl rfl)) ((k3 4 rfl rfl).trans (k1 4 rfl rfl))
  cases j with
  | zero => exact absurd (Nat.le_of_succ_le_succ hy.2.2.2.2.1) (Nat.not_succ_le_zero _)
  | succ n =>
    have y4 : y 4 = true :: tr n := hy.2.2.1.trans (congrArg tr (Nat.zero_add (n + 1)))
    have hq := run1_pop_cons prog (20 + 0) 4 21 21 21 (s3 0 _ rfl) y true (tr n) y4
    let z1 := upd y 4 (tr n)
    have kz : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
        Nat.beq i 13 = false -> z1 i = [] := fun i a b c d e =>
      (upd_other y 4 i _ d).trans ((hy.2.2.2.2.2 i a b c d).trans ((k3 i a b).trans (k1 i a e)))
    have z13 : z1 13 = p := (upd_other y 4 13 _ rfl).trans ((hy.2.2.2.2.2 13 rfl rfl rfl rfl).trans ((k3 13 rfl rfl).trans a13))
    have ⟨m1, hm1⟩ := mvR prog 21 13 12 (sub_frag _ _ _ s4) rfl p z1 z13 (kz 12 rfl rfl rfl rfl rfl)
    have ⟨m2, hm2⟩ := mvR prog 26 12 16 (sub_frag _ _ _ s5) rfl (revApp p []) m1 hm1.2.1
      ((hm1.2.2.2 16 rfl rfl).trans (kz 16 rfl rfl rfl rfl rfl))
    have m2_4 : m2 4 = tr n := (hm2.2.2.2 4 rfl rfl).trans ((hm1.2.2.2 4 rfl rfl).trans (upd_same y 4 _))
    have pp := pushes_run prog TT 31 m2 s6
    let m3 := pushL TT m2
    have lp := loop_run prog 33 4 D0 D1 (lpAt_of prog _ 4 D0 D1 s7)
      (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) m3
      ((tt_other m2 4 rfl).trans m2_4)
    have out : loopF 4 D0 D1 (tr n) m3 16 = enc (tr n) p := by
      rw [dbl16 4 rfl, revDbl_tr]
      show dbl (tr n) ++ pushL TT m2 16 = _
      rw [tt_val, hm2.2.1, rev_rev]
      rfl
    have all := runs_seq prog _ _ 0 33 40 _ m3 _
      (runs_seq prog _ _ 0 31 33 _ m2 m3
      (runs_seq prog _ _ 0 26 31 _ m1 m2
      (runs_seq prog _ _ 0 21 26 _ z1 m1
      (runs_seq prog _ _ 0 20 21 _ y z1
      (runs_seq prog _ _ 0 9 20 _ x3 y
      (runs_seq prog _ _ 0 8 9 _ x2 x3
      (runs_seq prog _ _ 0 7 8 x0 x1 x2 u1 q1) q2) hy.2.1) hq) hm1.1) hm2.1) pp) lp
    have e40 : 40 = prog.length := rfl
    rw [e40] at all
    have hn : nOf (Nl kI) N = n := by
      refine nOf_char N n ?_ ?_
      · have a := hy.2.2.2.1
        rw [Nat.zero_add (n + 1), Nat.zero_mul 0, Nat.zero_add (N + 1)] at a
        exact a
      · have a := hy.2.2.2.2.1
        rw [Nat.zero_mul 0, Nat.zero_add (N + 1), Nat.zero_add (n + 1)] at a
        exact a
    rw [hn, res_of_runs prog _ t _ _ all ?_, out]
    refine Nat.le_trans ?_ ht
    have hnN : n <= N := by
      have a := hy.2.2.2.1
      rw [Nat.zero_add (n + 1), Nat.zero_mul 0, Nat.zero_add (N + 1)] at a
      have b : n + 1 <= N + 1 := Nat.le_trans (Nat.le.intro (k := n * (n + 1)) (by lib_nat)) a
      exact Nat.le_of_succ_le_succ b
    have kc : costL D0 D1 (tr n) <= N * (2 + 2) + 1 := by
      have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
      rw [tr_len] at a
      exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnN) 1)
    have c1 : 3 * (revApp p []).length + 1 = 3 * p.length + 1 := by rw [len_revApp_nil]
    rw [c1]
    have e2 : 4 * (tr N).length + 2 = 4 * N + 2 := by rw [tr_len]
    rw [e2]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left hy.1 _) 1) _) _) 2) kc

end Found.Owf190

#print axioms Found.Owf190.nOf_char
#print axioms Found.Owf190.ns_res
