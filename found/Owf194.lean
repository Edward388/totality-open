/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 194. found/Owf194 -- the stage putting 1^(lgC n) in front (T332L, computing FG, 10).

  LGS (70 instructions) reads enc x (enc (1^n) R) and writes enc (1^L) (enc x (enc (1^n) R)) with
  L = lgC n: UNENC twice, two copies of 1^n, the logarithm block LG (Owf193) from D = 1^n,
  O = 1, K = [], one more mark on K, and the output encoded from the end.
    * lgs_res: the result within lgsB steps;
    * compR_lgs: the stage as a staged computation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf193

namespace Found.Owf194

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push)
open Found.Owf4 (resRM)
open Found.Owf123 (lgC)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le revDbl_eq dup_val loopF_other)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR unR)
open Found.Owf187 (CompR compR_stage)
open Found.Owf193 (LG lg_run lgC_eq)

def C0' : List (Nat × Bool) := [(1, false), (5, false)]
def C1' : List (Nat × Bool) := [(1, true), (5, true)]

def LGS : List Ins :=
  (Found.Pnp71.unencP 13 6).map (shift 0) ++ ((Found.Pnp71.unencP 13 7).map (shift 7) ++
  ((loopP 7 C0' C1').map (shift 14) ++ ([.push 2 true] ++ (LG.map (shift 22) ++ ([.push 4 true] ++
  ((move 13 12).map (shift 33) ++ ((move 12 16).map (shift 38) ++ (pushI TT ++ ((loopP 5 D0 D1).map (shift 45) ++
  (pushI TT ++ ((loopP 6 D0 D1).map (shift 54) ++ (pushI TT ++ (loopP 4 D0 D1).map (shift 63)))))))))))))

def lgsB (X N P : Nat) : Nat :=
  (4 * X + 2) + (4 * N + 2) + (N * (2 + 2) + 1) + 1 + (N + 1) * (8 * (N + 1) + 12) + 1 + (3 * P + 1) + (3 * P + 1) +
    2 + (N * (2 + 2) + 1) + 2 + (X * (2 + 2) + 1) + 2 + ((N + 2) * (2 + 2) + 1)

theorem j_le (n j : Nat) (h : pow2 j <= n + 1) : j + 1 <= n + 2 :=
  Nat.add_le_add_right (Nat.le_trans (Found.Owf73.le_pow2 j) h) 1

theorem lgs_res (x : List Bool) (n : Nat) (R : List Bool) (t : Nat) (ht : lgsB x.length n R.length <= t) :
    resRM LGS t (enc x (enc (tr n) R)) = some (enc (tr (lgC n)) (enc x (enc (tr n) R))) := by
  let prog := LGS
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub prog 7 ((Found.Pnp71.unencP 13 7).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub prog 14 ((loopP 7 C0' C1').map (shift 14)) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog 21 [.push 2 true] := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub prog 22 (LG.map (shift 22)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub prog 32 [.push 4 true] := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog 33 ((move 13 12).map (shift 33)) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 : Sub prog 38 ((move 12 16).map (shift 38)) := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 : Sub prog 43 (pushI TT) := sub_app_l _ _ _ _ r7
  have r8 := sub_app_r _ _ _ _ r7
  have s9 : Sub prog 45 ((loopP 5 D0 D1).map (shift 45)) := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 : Sub prog 52 (pushI TT) := sub_app_l _ _ _ _ r9
  have r10 := sub_app_r _ _ _ _ r9
  have s11 : Sub prog 54 ((loopP 6 D0 D1).map (shift 54)) := sub_app_l _ _ _ _ r10
  have r11 := sub_app_r _ _ _ _ r10
  have s12 : Sub prog 61 (pushI TT) := sub_app_l _ _ _ _ r11
  have s13 : Sub prog 63 ((loopP 4 D0 D1).map (shift 63)) := sub_app_r _ _ _ _ r11
  let x0 := inpR (enc x (enc (tr n) R))
  -- unpack
  have u1 := unR prog 0 6 (sub_frag _ _ _ s0) rfl x (enc (tr n) R) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 6 x0 x (enc (tr n) R)
  have u2 := unR prog 7 7 (sub_frag _ _ _ s1) rfl (tr n) R x1 (uo_S 13 6 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 7 x1 (tr n) R
  have k2 : forall i, Nat.beq i 6 = false -> Nat.beq i 7 = false -> Nat.beq i 13 = false -> x2 i = [] := fun i a b c =>
    (uo_o 13 7 i b c x1 _ _).trans ((uo_o 13 6 i a c x0 _ _).trans (inp_other _ i c))
  have a6 : x2 6 = revApp x [] := (uo_o 13 7 6 rfl rfl x1 _ _).trans ((uo_X 13 6 x0 x _).trans
    (congrArg (revApp x) (inp_other _ 6 rfl)))
  have a7 : x2 7 = tr n := (uo_X 13 7 x1 (tr n) R).trans ((congrArg (revApp (tr n))
    ((uo_o 13 6 7 rfl rfl x0 _ _).trans (inp_other _ 7 rfl))).trans (revApp_tr n))
  have a13 : x2 13 = R := uo_S 13 7 rfl x1 _ _
  -- two copies of 1^n
  have l2 := loop_run prog 14 7 C0' C1' (lpAt_of prog _ 7 C0' C1' s2)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) x2 a7
  let m1 := loopF 7 C0' C1' (tr n) x2
  have dv := dup_val 7 1 5 rfl rfl rfl (tr n) x2
  have k3 : forall i, Nat.beq i 7 = false -> Nat.beq i 1 = false -> Nat.beq i 5 = false -> m1 i = x2 i :=
    fun i a b c => loopF_other 7 C0' C1' i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ x2
  have m1_1 : m1 1 = tr n := dv.1.trans ((congrArg (revApp (tr n)) (k2 1 rfl rfl rfl)).trans (revApp_tr n))
  have m1_5 : m1 5 = tr n := dv.2.trans ((congrArg (revApp (tr n)) (k2 5 rfl rfl rfl)).trans (revApp_tr n))
  -- O = 1
  have q3 := run1_push prog (21 + 0) 2 true (s3 0 _ rfl) m1
  let m2 := upd m1 2 (true :: m1 2)
  have k4 : forall i, Nat.beq i 2 = false -> m2 i = m1 i := fun i a => upd_other m1 2 i _ a
  have m2_2 : m2 2 = tr (pow2 0) := by
    show upd m1 2 (true :: m1 2) 2 = true :: []
    rw [upd_same]
    exact congrArg (true :: ·) ((k3 2 rfl rfl rfl).trans (k2 2 rfl rfl rfl))
  -- the logarithm block
  have ⟨j, NL, y, hy⟩ := lg_run prog 22 (sub_frag _ _ _ s4) n n 0 m2 (Nat.le_refl _)
    ((k4 1 rfl).trans m1_1) m2_2 ((k4 3 rfl).trans ((k3 3 rfl rfl rfl).trans (k2 3 rfl rfl rfl)))
    ((k4 4 rfl).trans ((k3 4 rfl rfl rfl).trans (k2 4 rfl rfl rfl)))
  have hL : lgC n = j + 1 := by
    refine lgC_eq n j ?_ ?_
    · have a := hy.2.2.2.1
      rw [Nat.zero_add j] at a
      exact a
    · have a := hy.2.2.2.2.1
      rw [Nat.zero_add j] at a
      exact a
  have ky : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 7 = false -> Nat.beq i 5 = false -> y i = x2 i := fun i a b c d e f =>
    (hy.2.2.2.2.2 i a b c d).trans ((k4 i b).trans (k3 i e a f))
  have q5 := run1_push prog (32 + 0) 4 true (s5 0 _ rfl) y
  let z1 := upd y 4 (true :: y 4)
  have z1_4 : z1 4 = tr (lgC n) := by
    show upd y 4 (true :: y 4) 4 = _
    rw [upd_same, hy.2.2.1, hL, Nat.zero_add j]
    rfl
  have kz : forall i, Nat.beq i 4 = false -> z1 i = y i := fun i a => upd_other y 4 i _ a
  have z13 : z1 13 = R := (kz 13 rfl).trans ((ky 13 rfl rfl rfl rfl rfl rfl).trans a13)
  have z12 : z1 12 = [] := (kz 12 rfl).trans ((ky 12 rfl rfl rfl rfl rfl rfl).trans (k2 12 rfl rfl rfl))
  -- R onto 16
  have ⟨w1, hw1⟩ := mvR prog 33 13 12 (sub_frag _ _ _ s6) rfl R z1 z13 z12
  have ⟨w2, hw2⟩ := mvR prog 38 12 16 (sub_frag _ _ _ s7) rfl (revApp R []) w1 hw1.2.1
    ((hw1.2.2.2 16 rfl rfl).trans ((kz 16 rfl).trans ((ky 16 rfl rfl rfl rfl rfl rfl).trans (k2 16 rfl rfl rfl))))
  have kw : forall i, Nat.beq i 12 = false -> Nat.beq i 13 = false -> Nat.beq i 16 = false -> w2 i = z1 i :=
    fun i a b c => (hw2.2.2.2 i a c).trans (hw1.2.2.2 i b a)
  -- encode 1^n
  have p8 := pushes_run prog TT 43 w2 s8
  let w3 := pushL TT w2
  have l9 := loop_run prog 45 5 D0 D1 (lpAt_of prog _ 5 D0 D1 s9)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) w3
    ((tt_other w2 5 rfl).trans ((kw 5 rfl rfl rfl).trans ((kz 5 rfl).trans ((hy.2.2.2.2.2 5 rfl rfl rfl rfl).trans
      ((k4 5 rfl).trans m1_5)))))
  let w4 := loopF 5 D0 D1 (tr n) w3
  have v4 : w4 16 = enc (tr n) R := by
    show loopF 5 D0 D1 (tr n) w3 16 = _
    rw [dbl16 5 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT w2 16 = _
    rw [tt_val, hw2.2.1, rev_rev]
    rfl
  have o4 : forall i, Nat.beq i 5 = false -> Nat.beq i 16 = false -> w4 i = w2 i := fun i a b =>
    (loopF_other 5 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ w3).trans
      (tt_other w2 i b)
  -- encode x
  have p10 := pushes_run prog TT 52 w4 s10
  let w5 := pushL TT w4
  have l11 := loop_run prog 54 6 D0 D1 (lpAt_of prog _ 6 D0 D1 s11)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp x []) w5
    ((tt_other w4 6 rfl).trans ((o4 6 rfl rfl).trans ((kw 6 rfl rfl rfl).trans ((kz 6 rfl).trans
      ((ky 6 rfl rfl rfl rfl rfl rfl).trans a6)))))
  let w6 := loopF 6 D0 D1 (revApp x []) w5
  have v6 : w6 16 = enc x (enc (tr n) R) := by
    show loopF 6 D0 D1 (revApp x []) w5 16 = _
    rw [dbl16 6 rfl, revDbl_eq]
    show dbl x ++ pushL TT w4 16 = _
    rw [tt_val, v4]
    rfl
  have o6 : forall i, Nat.beq i 6 = false -> Nat.beq i 16 = false -> w6 i = w4 i := fun i a b =>
    (loopF_other 6 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ w5).trans
      (tt_other w4 i b)
  -- encode 1^L
  have p12 := pushes_run prog TT 61 w6 s12
  let w7 := pushL TT w6
  have l13 := loop_run prog 63 4 D0 D1 (lpAt_of prog _ 4 D0 D1 s13)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr (lgC n)) w7
    ((tt_other w6 4 rfl).trans ((o6 4 rfl rfl).trans ((o4 4 rfl rfl).trans ((kw 4 rfl rfl rfl).trans z1_4))))
  have out : loopF 4 D0 D1 (tr (lgC n)) w7 16 = enc (tr (lgC n)) (enc x (enc (tr n) R)) := by
    rw [dbl16 4 rfl, revDbl_tr]
    show dbl (tr (lgC n)) ++ pushL TT w6 16 = _
    rw [tt_val, v6]
    rfl
  have all := runs_seq prog _ _ 0 63 70 _ w7 _
    (runs_seq prog _ _ 0 61 63 _ w6 w7
    (runs_seq prog _ _ 0 54 61 _ w5 w6
    (runs_seq prog _ _ 0 52 54 _ w4 w5
    (runs_seq prog _ _ 0 45 52 _ w3 w4
    (runs_seq prog _ _ 0 43 45 _ w2 w3
    (runs_seq prog _ _ 0 38 43 _ w1 w2
    (runs_seq prog _ _ 0 33 38 _ z1 w1
    (runs_seq prog _ _ 0 32 33 _ y z1
    (runs_seq prog _ _ 0 22 32 _ m2 y
    (runs_seq prog _ _ 0 21 22 _ m1 m2
    (runs_seq prog _ _ 0 14 21 _ x2 m1
    (runs_seq prog _ _ 0 7 14 x0 x1 x2 u1 u2) l2) q3) hy.2.1) q5) hw1.1) hw2.1) p8) l9) p10) l11) p12) l13
  have e70 : 70 = prog.length := rfl
  rw [e70] at all
  rw [res_of_runs prog _ t _ _ all ?_, out]
  refine Nat.le_trans ?_ ht
  have hjn : j + 1 <= n + 2 := by
    have a := hy.2.2.2.1
    rw [Nat.zero_add j] at a
    exact j_le n j a
  have c2 : costL C0' C1' (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le C0' C1' 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have c9 : costL D0 D1 (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have c11 : costL D0 D1 (revApp x []) <= x.length * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp x [])
    rw [len_revApp_nil] at a
    exact a
  have c13 : costL D0 D1 (tr (lgC n)) <= (n + 2) * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr (lgC n))
    rw [tr_len] at a
    have hl2 : lgC n <= n + 2 := by
      rw [hL]
      exact hjn
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl2) 1)
  have cL : NL <= (n + 1) * (8 * (n + 1) + 12) := by
    have a := hy.1
    exact a
  have t1 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [tr_len])
  have t6 : 3 * R.length + 1 <= 3 * R.length + 1 := Nat.le_refl _
  have t7 : 3 * (revApp R []).length + 1 <= 3 * R.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl (4 * x.length + 2)) t1) c2) (Nat.le_refl 1)) cL) (Nat.le_refl 1)) t6) t7)
    (Nat.le_refl 2)) c9) (Nat.le_refl 2)) c11) (Nat.le_refl 2)) c13

theorem lgs_ar (X n P Z : Nat) (hZ : X + X + 2 + (n + n + 2 + P) = Z) :
    lgsB X n P <= (Z + 1) * (8 * Z + 20) + (20 * Z + 20) := by
  have hn : n <= Z := by
    rw [<- hZ]
    exact Nat.le.intro (k := X + X + 2 + n + 2 + P) (by lib_nat)
  have h1 : (n + 1) * (8 * (n + 1) + 12) <= (Z + 1) * (8 * Z + 20) := by
    have e : 8 * (n + 1) + 12 = 8 * n + 20 := by lib_nat
    rw [e]
    exact Nat.mul_le_mul (Nat.add_le_add_right hn 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hn) 20)
  have h2 : (4 * X + 2) + (4 * n + 2) + (n * (2 + 2) + 1) + 1 + 1 + (3 * P + 1) + (3 * P + 1) +
      2 + (n * (2 + 2) + 1) + 2 + (X * (2 + 2) + 1) + 2 + ((n + 2) * (2 + 2) + 1) <= 20 * Z + 20 := by
    rw [<- hZ]
    exact Nat.le.intro (k := 32 * X + 24 * n + 14 * P + 74) (by lib_nat)
  show (4 * X + 2) + (4 * n + 2) + (n * (2 + 2) + 1) + 1 + (n + 1) * (8 * (n + 1) + 12) + 1 + (3 * P + 1) +
    (3 * P + 1) + 2 + (n * (2 + 2) + 1) + 2 + (X * (2 + 2) + 1) + 2 + ((n + 2) * (2 + 2) + 1) <= _
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add h1 h2)
  generalize (n + 1) * (8 * (n + 1) + 12) = Q
  lib_nat

def cLG : PE := .add (.mul (.add .x (.c 1)) (.add (.mul (.c 8) .x) (.c 20))) (.add (.mul (.c 20) .x) (.c 20))

theorem compR_lgs : CompR (fun z y => Exists fun x => Exists fun n => Exists fun R =>
    z = enc x (enc (tr n) R) /\ y = enc (tr (lgC n)) (enc x (enc (tr n) R))) := by
  refine compR_stage LGS cLG _ ?_
  intro z y hzy t ht
  have ⟨x, n, R, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  refine lgs_res x n R t (Nat.le_trans ?_ ht)
  rw [enc_len, enc_len, tr_len]
  exact lgs_ar x.length n R.length _ rfl

end Found.Owf194

#print axioms Found.Owf194.j_le
#print axioms Found.Owf194.lgs_res
#print axioms Found.Owf194.lgs_ar
#print axioms Found.Owf194.compR_lgs
