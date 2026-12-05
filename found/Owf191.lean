/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 191. found/Owf191 -- the first stages of FG: w goes to enc (1^n) (enc w [])
  with n = nOf (Nl kI) |w| (T332L, computing FG, 7).

    * Wrap (14 instructions): w goes to enc w [] (MOVE 13 1, push 1 1, DBL 1); wrap_res;
    * compR_wrap, compR_ref (Owf137.Ref), compR_ns (Owf190.NS);
    * compR_head: the three stages together.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf190

namespace Found.Owf191

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le revDbl_eq)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other Ref ref_res)
open Found.Owf140 (enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR)
open Found.Owf187 (CompR compR_stage compR_comp)
open Found.Owf188 (compR_mono R1 ref_R)
open Found.Owf190 (NS ns_res nsB)

def Wrap : List Ins := (move 13 1).map (shift 0) ++ (pushI TT ++ (loopP 1 D0 D1).map (shift 7))

theorem wrap_res (w : List Bool) (t : Nat) (ht : (3 * w.length + 1) + 2 + (w.length * (2 + 2) + 1) <= t) :
    resRM Wrap t w = some (enc w []) := by
  let prog := Wrap
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub prog 5 (pushI TT) := sub_app_l _ _ _ _ r0
  have s2 : Sub prog 7 ((loopP 1 D0 D1).map (shift 7)) := sub_app_r _ _ _ _ r0
  let x0 := inpR w
  have ⟨m1, hm1⟩ := mvR prog 0 13 1 (sub_frag _ _ _ s0) rfl w x0 (inpR_13 w) (inp_other w 1 rfl)
  have pp := pushes_run prog TT 5 m1 s1
  let m2 := pushL TT m1
  have lp := loop_run prog 7 1 D0 D1 (lpAt_of prog _ 1 D0 D1 s2)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp w []) m2
    ((tt_other m1 1 rfl).trans hm1.2.1)
  have out : loopF 1 D0 D1 (revApp w []) m2 16 = enc w [] := by
    rw [dbl16 1 rfl, revDbl_eq]
    show dbl w ++ pushL TT m1 16 = _
    rw [tt_val, (hm1.2.2.2 16 rfl rfl).trans (inp_other w 16 rfl)]
    rfl
  have all := runs_seq prog _ _ 0 7 14 x0 m2 _ (runs_seq prog _ _ 0 5 7 x0 m1 m2 hm1.1 pp) lp
  have e14 : 14 = prog.length := rfl
  rw [e14] at all
  rw [res_of_runs prog _ t _ _ all ?_, out]
  refine Nat.le_trans ?_ ht
  have a := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp w [])
  rw [len_revApp_nil] at a
  exact Nat.add_le_add_left a _

theorem compR_wrap : CompR (fun z y => y = enc z []) := by
  refine compR_stage Wrap (.add (.mul (.c 7) .x) (.c 4)) _ ?_
  intro z y hy t ht
  rw [hy]
  refine wrap_res z t (Nat.le_trans (Nat.le_of_eq ?_) ht)
  show _ = 7 * z.length + 4
  lib_nat

def cNS : PE := .add (.mul (.add .x (.c 2)) (.add (.mul (.c 14) (.add .x (.c 1))) (.c 20))) (.add (.mul (.c 14) .x) (.c 14))

theorem compR_ns : CompR (fun z y => Exists fun N => Exists fun p => z = enc (tr N) p /\ y = enc (tr (nOf (Nl kI) N)) p) := by
  refine compR_stage NS cNS _ ?_
  intro z y hzy t ht
  have ⟨N, p, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  refine ns_res N p t (Nat.le_trans ?_ ht)
  rw [enc_len, tr_len]
  show _ <= (N + N + 2 + p.length + 2) * (14 * (N + N + 2 + p.length + 1) + 20) + (14 * (N + N + 2 + p.length) + 14)
  have h1 : (N + 1 + 1) * (14 * (0 + (N + 1)) + 20) <= (N + N + 2 + p.length + 2) * (14 * (N + N + 2 + p.length + 1) + 20) :=
    Nat.mul_le_mul (Nat.le.intro (k := N + 2 + p.length) (by lib_nat))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 14 (Nat.le.intro (k := N + 2 + p.length) (by lib_nat))) 20)
  have h2 : (4 * N + 2) + 1 + 1 + 1 + (3 * p.length + 1) + (3 * p.length + 1) + 2 + (N * (2 + 2) + 1) <=
      14 * (N + N + 2 + p.length) + 14 := Nat.le.intro (k := 20 * N + 8 * p.length + 32) (by lib_nat)
  show (4 * N + 2) + 1 + 1 + (N + 1 + 1) * (14 * (0 + (N + 1)) + 20) + 1 + (3 * p.length + 1) + (3 * p.length + 1) + 2 +
    (N * (2 + 2) + 1) <= _
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add h1 h2)
  generalize (N + 1 + 1) * (14 * (0 + (N + 1)) + 20) = Q
  lib_nat

/-- w goes to enc (1^n) (enc w []), n = nOf (Nl kI) |w|. -/
theorem compR_head : CompR (fun w y => y = enc (tr (nOf (Nl kI) w.length)) (enc w [])) := by
  refine compR_mono _ _ (compR_comp _ _ (compR_comp _ _ compR_wrap ref_R) compR_ns) ?_
  intro w y hy
  refine Exists.intro (enc (tr w.length) (enc w [])) (And.intro ?_ ?_)
  · exact Exists.intro (enc w []) (And.intro rfl (Exists.intro w (Exists.intro [] (And.intro rfl rfl))))
  · exact Exists.intro w.length (Exists.intro (enc w []) (And.intro rfl hy))

end Found.Owf191

#print axioms Found.Owf191.wrap_res
#print axioms Found.Owf191.compR_wrap
#print axioms Found.Owf191.compR_ns
#print axioms Found.Owf191.compR_head
