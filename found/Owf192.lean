/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 192. found/Owf192 -- the split stage of FG (T332L, computing FG, 8).

  SP (64 instructions) reads enc (1^n) (enc w []) and writes enc x (enc (1^n) (enc s [])) with
  x = tk n w and s = dp n w (Owf37): UNENC twice, MOVE w into place, two copies of 1^n, the
  counted move CMg (Owf158) takes the first n bits of w, and the output is encoded from the end.
    * sp_res: the result within spB steps;
    * compR_split: the stage as a staged computation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf191

namespace Found.Owf192

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf37 (tk dp)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le revDbl_eq dup_val loopF_r loopF_other)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 revDbl_tr inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR unR)
open Found.Owf158 (CMg cmg_run)
open Found.Owf187 (CompR compR_stage)

def C0 : List (Nat × Bool) := [(3, false), (5, false)]
def C1 : List (Nat × Bool) := [(3, true), (5, true)]

def SP : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
  ((move 2 4).map (shift 14) ++ ((loopP 1 C0 C1).map (shift 19) ++ ((CMg 3 4 6).map (shift 26) ++
  ((move 4 7).map (shift 32) ++ (pushI TT ++ ((loopP 7 D0 D1).map (shift 39) ++ (pushI TT ++
  ((loopP 5 D0 D1).map (shift 48) ++ (pushI TT ++ (loopP 6 D0 D1).map (shift 57)))))))))))

def spB (n W : Nat) : Nat :=
  (4 * n + 2) + (4 * W + 2) + (3 * W + 1) + (n * (2 + 2) + 1) + (4 * n + 2) + (3 * W + 1) + 2 + (W * (2 + 2) + 1) + 2 +
    (n * (2 + 2) + 1) + 2 + (W * (2 + 2) + 1)

theorem len_tk_le : forall (n : Nat) (w : List Bool), (tk n w).length <= w.length
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: w => Nat.succ_le_succ (len_tk_le n w)

theorem len_dp_le : forall (n : Nat) (w : List Bool), (dp n w).length <= w.length
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: w => Nat.le_trans (len_dp_le n w) (Nat.le_succ _)

theorem sp_res (n : Nat) (w : List Bool) (t : Nat) (ht : spB n w.length <= t) :
    resRM SP t (enc (tr n) (enc w [])) = some (enc (tk n w) (enc (tr n) (enc (dp n w) []))) := by
  let prog := SP
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub prog 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub prog 14 ((move 2 4).map (shift 14)) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog 19 ((loopP 1 C0 C1).map (shift 19)) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  have s4 : Sub prog 26 ((CMg 3 4 6).map (shift 26)) := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub prog 32 ((move 4 7).map (shift 32)) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog 37 (pushI TT) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 : Sub prog 39 ((loopP 7 D0 D1).map (shift 39)) := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 : Sub prog 46 (pushI TT) := sub_app_l _ _ _ _ r7
  have r8 := sub_app_r _ _ _ _ r7
  have s9 : Sub prog 48 ((loopP 5 D0 D1).map (shift 48)) := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 : Sub prog 55 (pushI TT) := sub_app_l _ _ _ _ r9
  have s11 : Sub prog 57 ((loopP 6 D0 D1).map (shift 57)) := sub_app_r _ _ _ _ r9
  let x0 := inpR (enc (tr n) (enc w []))
  -- unpack
  have u1 := unR prog 0 1 (sub_frag _ _ _ s0) rfl (tr n) (enc w []) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 (tr n) (enc w [])
  have u2 := unR prog 7 2 (sub_frag _ _ _ s1) rfl w [] x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 w []
  have k2 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 13 = false -> x2 i = [] := fun i a b c =>
    (uo_o 13 2 i b c x1 _ _).trans ((uo_o 13 1 i a c x0 _ _).trans (inp_other _ i c))
  have a1 : x2 1 = tr n := (uo_o 13 2 1 rfl rfl x1 _ _).trans ((uo_X 13 1 x0 (tr n) _).trans
    ((congrArg (revApp (tr n)) (inp_other _ 1 rfl)).trans (revApp_tr n)))
  have a2 : x2 2 = revApp w [] := (uo_X 13 2 x1 w []).trans (congrArg (revApp w) ((uo_o 13 1 2 rfl rfl x0 _ _).trans (inp_other _ 2 rfl)))
  -- w onto 4
  have ⟨m1, hm1⟩ := mvR prog 14 2 4 (sub_frag _ _ _ s2) rfl (revApp w []) x2 a2 (k2 4 rfl rfl rfl)
  have m1_4 : m1 4 = w := hm1.2.1.trans (rev_rev w)
  have m1o : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 4 = false -> Nat.beq i 13 = false -> m1 i = [] :=
    fun i a b c d => (hm1.2.2.2 i b c).trans (k2 i a b d)
  have m1_1 : m1 1 = tr n := (hm1.2.2.2 1 rfl rfl).trans a1
  -- two copies of 1^n
  have l3 := loop_run prog 19 1 C0 C1 (lpAt_of prog _ 1 C0 C1 s3)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) m1 m1_1
  let m2 := loopF 1 C0 C1 (tr n) m1
  have dv := dup_val 1 3 5 rfl rfl rfl (tr n) m1
  have k3 : forall i, Nat.beq i 1 = false -> Nat.beq i 3 = false -> Nat.beq i 5 = false -> m2 i = m1 i :=
    fun i a b c => loopF_other 1 C0 C1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ m1
  have m2_3 : m2 3 = tr n := dv.1.trans ((congrArg (revApp (tr n)) (m1o 3 rfl rfl rfl rfl)).trans (revApp_tr n))
  have m2_5 : m2 5 = tr n := dv.2.trans ((congrArg (revApp (tr n)) (m1o 5 rfl rfl rfl rfl)).trans (revApp_tr n))
  have m2_4 : m2 4 = w := (k3 4 rfl rfl rfl).trans m1_4
  -- the counted move
  have ⟨NC, m3, hm3⟩ := cmg_run prog 26 3 4 6 (sub_frag _ _ _ s4) rfl rfl rfl n w m2 m2_3 m2_4
  have m3_6 : m3 6 = revApp (tk n w) [] := hm3.2.2.1.trans (congrArg (revApp (tk n w))
    ((k3 6 rfl rfl rfl).trans (m1o 6 rfl rfl rfl rfl)))
  have m3_4 : m3 4 = dp n w := hm3.2.2.2.1
  have m3_5 : m3 5 = tr n := (hm3.2.2.2.2 5 rfl rfl rfl).trans m2_5
  have m3o : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 6 = false -> Nat.beq i 13 = false -> m3 i = [] := fun i a b c d e f g =>
    (hm3.2.2.2.2 i c d f).trans ((k3 i a c e).trans (m1o i a b d g))
  -- s reversed onto 7
  have ⟨m4, hm4⟩ := mvR prog 32 4 7 (sub_frag _ _ _ s5) rfl (dp n w) m3 m3_4 (m3o 7 rfl rfl rfl rfl rfl rfl rfl)
  have m4_16 : m4 16 = [] := (hm4.2.2.2 16 rfl rfl).trans (m3o 16 rfl rfl rfl rfl rfl rfl rfl)
  -- encode
  have p6 := pushes_run prog TT 37 m4 s6
  let m5 := pushL TT m4
  have l7 := loop_run prog 39 7 D0 D1 (lpAt_of prog _ 7 D0 D1 s7)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp (dp n w) []) m5
    ((tt_other m4 7 rfl).trans hm4.2.1)
  let m6 := loopF 7 D0 D1 (revApp (dp n w) []) m5
  have w6 : m6 16 = enc (dp n w) [] := by
    show loopF 7 D0 D1 (revApp (dp n w) []) m5 16 = _
    rw [dbl16 7 rfl, revDbl_eq]
    show dbl (dp n w) ++ pushL TT m4 16 = _
    rw [tt_val, m4_16]
    rfl
  have o6 : forall i, Nat.beq i 7 = false -> Nat.beq i 16 = false -> m6 i = m4 i := fun i a b =>
    (loopF_other 7 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ m5).trans
      (tt_other m4 i b)
  have p8 := pushes_run prog TT 46 m6 s8
  let m7 := pushL TT m6
  have l9 := loop_run prog 48 5 D0 D1 (lpAt_of prog _ 5 D0 D1 s9)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) m7
    ((tt_other m6 5 rfl).trans ((o6 5 rfl rfl).trans ((hm4.2.2.2 5 rfl rfl).trans m3_5)))
  let m8 := loopF 5 D0 D1 (tr n) m7
  have w8 : m8 16 = enc (tr n) (enc (dp n w) []) := by
    show loopF 5 D0 D1 (tr n) m7 16 = _
    rw [dbl16 5 rfl, revDbl_tr]
    show dbl (tr n) ++ pushL TT m6 16 = _
    rw [tt_val, w6]
    rfl
  have o8 : forall i, Nat.beq i 5 = false -> Nat.beq i 16 = false -> m8 i = m6 i := fun i a b =>
    (loopF_other 5 D0 D1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ m7).trans
      (tt_other m6 i b)
  have p10 := pushes_run prog TT 55 m8 s10
  let m9 := pushL TT m8
  have l11 := loop_run prog 57 6 D0 D1 (lpAt_of prog _ 6 D0 D1 s11)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp (tk n w) []) m9
    ((tt_other m8 6 rfl).trans ((o8 6 rfl rfl).trans ((o6 6 rfl rfl).trans ((hm4.2.2.2 6 rfl rfl).trans m3_6))))
  have out : loopF 6 D0 D1 (revApp (tk n w) []) m9 16 = enc (tk n w) (enc (tr n) (enc (dp n w) [])) := by
    rw [dbl16 6 rfl, revDbl_eq]
    show dbl (tk n w) ++ pushL TT m8 16 = _
    rw [tt_val, w8]
    rfl
  have all := runs_seq prog _ _ 0 57 64 _ m9 _
    (runs_seq prog _ _ 0 55 57 _ m8 m9
    (runs_seq prog _ _ 0 48 55 _ m7 m8
    (runs_seq prog _ _ 0 46 48 _ m6 m7
    (runs_seq prog _ _ 0 39 46 _ m5 m6
    (runs_seq prog _ _ 0 37 39 _ m4 m5
    (runs_seq prog _ _ 0 32 37 _ m3 m4
    (runs_seq prog _ _ 0 26 32 _ m2 m3
    (runs_seq prog _ _ 0 19 26 _ m1 m2
    (runs_seq prog _ _ 0 14 19 _ x2 m1
    (runs_seq prog _ _ 0 7 14 x0 x1 x2 u1 u2) hm1.1) l3) hm3.2.1) hm4.1) p6) l7) p8) l9) p10) l11
  have e64 : 64 = prog.length := rfl
  rw [e64] at all
  rw [res_of_runs prog _ t _ _ all ?_, out]
  refine Nat.le_trans ?_ ht
  have hs : (dp n w).length <= w.length := len_dp_le n w
  have hx : (tk n w).length <= w.length := len_tk_le n w
  have c3 : costL C0 C1 (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le C0 C1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have c7 : costL D0 D1 (revApp (dp n w) []) <= w.length * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp (dp n w) [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) 1)
  have c9 : costL D0 D1 (tr n) <= n * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    rw [tr_len] at a
    exact a
  have c11 : costL D0 D1 (revApp (tk n w) []) <= w.length * (2 + 2) + 1 := by
    have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp (tk n w) [])
    rw [len_revApp_nil] at a
    exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) 1)
  have t1 : 4 * (tr n).length + 2 <= 4 * n + 2 := Nat.le_of_eq (by rw [tr_len])
  have t2 : 3 * (revApp w []).length + 1 <= 3 * w.length + 1 := Nat.le_of_eq (by rw [len_revApp_nil])
  have t5 : 3 * (dp n w).length + 1 <= 3 * w.length + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) 1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 (Nat.le_refl _)) t2) c3)
    hm3.1) t5) (Nat.le_refl 2)) c7) (Nat.le_refl 2)) c9) (Nat.le_refl 2)) c11

def cSP : PE := .add (.mul (.c 38) .x) (.c 18)

theorem compR_split : CompR (fun z y => Exists fun n => Exists fun w =>
    z = enc (tr n) (enc w []) /\ y = enc (tk n w) (enc (tr n) (enc (dp n w) []))) := by
  refine compR_stage SP cSP _ ?_
  intro z y hzy t ht
  have ⟨n, w, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  refine sp_res n w t (Nat.le_trans ?_ ht)
  rw [enc_len, tr_len, enc_len]
  show _ <= 38 * (n + n + 2 + (w.length + w.length + 2 + 0)) + 18
  exact Nat.le.intro (k := 60 * n + 58 * w.length + 152) (by
    show spB n w.length + _ = _
    show (4 * n + 2) + (4 * w.length + 2) + (3 * w.length + 1) + (n * (2 + 2) + 1) + (4 * n + 2) + (3 * w.length + 1) + 2 +
      (w.length * (2 + 2) + 1) + 2 + (n * (2 + 2) + 1) + 2 + (w.length * (2 + 2) + 1) + _ = _
    generalize w.length = W
    lib_nat)

end Found.Owf192

#print axioms Found.Owf192.len_tk_le
#print axioms Found.Owf192.len_dp_le
#print axioms Found.Owf192.sp_res
#print axioms Found.Owf192.compR_split
