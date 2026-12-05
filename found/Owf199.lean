/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 199. found/Owf199 -- the last stage of FG (T332L, computing FG, 15).

  FIN (49 instructions) reads enc (1^n) (enc fx (enc s (enc h []))) and writes
  1^n ++ false :: (s ++ (fx ++ h)): UNENC four times, then the fields are moved back onto the
  output register from the end (each move reverses a reversed field).
    * mvG: the move with a non-empty target;
    * fin_res: the result within 7 (n + |fx| + |s| + |h|) + 13 steps;
    * compR_fin: the stage as a staged computation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf198

namespace Found.Owf199

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg run upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp70 (run1_push)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev revApp_rr res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (regs_of)
open Found.Owf137 (inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (unR byR)
open Found.Owf187 (CompR compR_stage)

theorem mvG (prog : List Ins) (o r s : Nat) (hf : Frag prog o (move r s)) (hrs : Nat.beq r s = false)
    (l m : List Bool) (x : Nat -> List Bool) (hr : x r = l) (hs : x s = m) :
    Exists fun y => Runs prog (3 * l.length + 1) o x (o + 5) y /\ y s = revApp l m /\ y r = [] /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i) :=
  have h := frag_move_run prog o r s hf hrs l m x hr hs
  Exists.intro (fun i => (run prog (3 * l.length + 1) (Cfg.mk o x)).regs i)
    (And.intro (regs_of prog _ _ _ x h.1) (And.intro h.2.2.1 (And.intro h.2.1 h.2.2.2)))

def FIN : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
  ((Found.Pnp71.unencP 13 3).map (shift 14) ++ ((Found.Pnp71.unencP 13 4).map (shift 21) ++
  ((move 4 16).map (shift 28) ++ ((move 2 16).map (shift 33) ++ ((move 3 16).map (shift 38) ++
  ([.push 16 false] ++ (move 1 16).map (shift 44))))))))

theorem fin_res (n : Nat) (fx s h : List Bool) (t : Nat)
    (ht : 7 * (n + fx.length + s.length + h.length) + 13 <= t) :
    resRM FIN t (enc (tr n) (enc fx (enc s (enc h [])))) = some (tr n ++ false :: (s ++ (fx ++ h))) := by
  let prog := FIN
  have r0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ r0
  have r7 := sub_app_r _ _ _ _ r0
  have s7 : Sub prog 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r7
  have r14 := sub_app_r _ _ _ _ r7
  have s14 : Sub prog 14 ((Found.Pnp71.unencP 13 3).map (shift 14)) := sub_app_l _ _ _ _ r14
  have r21 := sub_app_r _ _ _ _ r14
  have s21 : Sub prog 21 ((Found.Pnp71.unencP 13 4).map (shift 21)) := sub_app_l _ _ _ _ r21
  have r28 := sub_app_r _ _ _ _ r21
  have s28 : Sub prog 28 ((move 4 16).map (shift 28)) := sub_app_l _ _ _ _ r28
  have r33 := sub_app_r _ _ _ _ r28
  have s33 : Sub prog 33 ((move 2 16).map (shift 33)) := sub_app_l _ _ _ _ r33
  have r38 := sub_app_r _ _ _ _ r33
  have s38 : Sub prog 38 ((move 3 16).map (shift 38)) := sub_app_l _ _ _ _ r38
  have r43 := sub_app_r _ _ _ _ r38
  have s43 : Sub prog 43 [.push 16 false] := sub_app_l _ _ _ _ r43
  have s44 : Sub prog 44 ((move 1 16).map (shift 44)) := sub_app_r _ _ _ _ r43
  let x0 := inpR (enc (tr n) (enc fx (enc s (enc h []))))
  have u1 := unR prog 0 1 (sub_frag _ _ _ s0) rfl (tr n) (enc fx (enc s (enc h []))) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 (tr n) (enc fx (enc s (enc h [])))
  have u2 := unR prog 7 2 (sub_frag _ _ _ s7) rfl fx (enc s (enc h [])) x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 fx (enc s (enc h []))
  have u3 := unR prog 14 3 (sub_frag _ _ _ s14) rfl s (enc h []) x2 (uo_S 13 2 rfl x1 _ _)
  let x3 := Found.Pnp71.unOut 13 3 x2 s (enc h [])
  have u4 := unR prog 21 4 (sub_frag _ _ _ s21) rfl h [] x3 (uo_S 13 3 rfl x2 _ _)
  let x4 := Found.Pnp71.unOut 13 4 x3 h []
  have x4_1 : x4 1 = tr n := (uo_o 13 4 1 rfl rfl x3 _ _).trans ((uo_o 13 3 1 rfl rfl x2 _ _).trans
    ((uo_o 13 2 1 rfl rfl x1 _ _).trans ((uo_X 13 1 x0 (tr n) _).trans
    ((congrArg (revApp (tr n)) (inp_other _ 1 rfl)).trans (revApp_tr n)))))
  have x4_2 : x4 2 = revApp fx [] := (uo_o 13 4 2 rfl rfl x3 _ _).trans ((uo_o 13 3 2 rfl rfl x2 _ _).trans
    ((uo_X 13 2 x1 fx _).trans (congrArg (revApp fx) ((uo_o 13 1 2 rfl rfl x0 _ _).trans (inp_other _ 2 rfl)))))
  have x4_3 : x4 3 = revApp s [] := (uo_o 13 4 3 rfl rfl x3 _ _).trans ((uo_X 13 3 x2 s _).trans
    (congrArg (revApp s) ((uo_o 13 2 3 rfl rfl x1 _ _).trans ((uo_o 13 1 3 rfl rfl x0 _ _).trans (inp_other _ 3 rfl)))))
  have x4_4 : x4 4 = revApp h [] := (uo_X 13 4 x3 h []).trans (congrArg (revApp h) ((uo_o 13 3 4 rfl rfl x2 _ _).trans
    ((uo_o 13 2 4 rfl rfl x1 _ _).trans ((uo_o 13 1 4 rfl rfl x0 _ _).trans (inp_other _ 4 rfl)))))
  have x4_16 : x4 16 = [] := (uo_o 13 4 16 rfl rfl x3 _ _).trans ((uo_o 13 3 16 rfl rfl x2 _ _).trans
    ((uo_o 13 2 16 rfl rfl x1 _ _).trans ((uo_o 13 1 16 rfl rfl x0 _ _).trans (inp_other _ 16 rfl))))
  have ⟨w1, hw1⟩ := mvG prog 28 4 16 (sub_frag _ _ _ s28) rfl (revApp h []) [] x4 x4_4 x4_16
  have ⟨w2, hw2⟩ := mvG prog 33 2 16 (sub_frag _ _ _ s33) rfl (revApp fx []) h w1
    ((hw1.2.2.2 2 rfl rfl).trans x4_2) (hw1.2.1.trans (rev_rev h))
  have ⟨w3, hw3⟩ := mvG prog 38 3 16 (sub_frag _ _ _ s38) rfl (revApp s []) (fx ++ h) w2
    ((hw2.2.2.2 3 rfl rfl).trans ((hw1.2.2.2 3 rfl rfl).trans x4_3)) (hw2.2.1.trans (revApp_rr fx [] h))
  have q43 := run1_push prog (43 + 0) 16 false (s43 0 _ rfl) w3
  let w4 := upd w3 16 (false :: w3 16)
  have w4_16 : w4 16 = false :: (s ++ (fx ++ h)) := by
    show upd w3 16 (false :: w3 16) 16 = _
    rw [upd_same, hw3.2.1]
    exact congrArg (false :: ·) (revApp_rr s [] (fx ++ h))
  have w4_1 : w4 1 = tr n := (upd_other w3 16 1 _ rfl).trans ((hw3.2.2.2 1 rfl rfl).trans ((hw2.2.2.2 1 rfl rfl).trans
    ((hw1.2.2.2 1 rfl rfl).trans x4_1)))
  have ⟨w5, hw5⟩ := mvG prog 44 1 16 (sub_frag _ _ _ s44) rfl (tr n) (false :: (s ++ (fx ++ h))) w4 w4_1 w4_16
  have all := runs_seq prog _ _ 0 44 49 _ w4 w5
    (runs_seq prog _ _ 0 43 44 _ w3 w4
    (runs_seq prog _ _ 0 38 43 _ w2 w3
    (runs_seq prog _ _ 0 33 38 _ w1 w2
    (runs_seq prog _ _ 0 28 33 _ x4 w1
    (runs_seq prog _ _ 0 21 28 _ x3 x4
    (runs_seq prog _ _ 0 14 21 _ x2 x3
    (runs_seq prog _ _ 0 7 14 x0 x1 x2 u1 u2) u3) u4) hw1.1) hw2.1) hw3.1) q43) hw5.1
  have e49 : 49 = prog.length := rfl
  rw [e49] at all
  rw [res_of_runs prog _ t _ _ all ?_, hw5.2.1, Found.Pnp23.revApp_tr]
  refine Nat.le_trans (Nat.le_of_eq ?_) ht
  rw [tr_len, len_revApp_nil, len_revApp_nil, len_revApp_nil]
  generalize fx.length = F
  generalize s.length = S
  generalize h.length = H
  lib_nat

theorem compR_fin : CompR (fun z y => Exists fun n => Exists fun fx => Exists fun s => Exists fun h =>
    z = enc (tr n) (enc fx (enc s (enc h []))) /\ y = tr n ++ false :: (s ++ (fx ++ h))) := by
  refine compR_stage FIN (.mul (.c 4) .x) _ ?_
  intro z y hzy t ht
  have ⟨n, fx, s, h, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  refine fin_res n fx s h t (Nat.le_trans ?_ ht)
  rw [enc_len, enc_len, enc_len, enc_len, tr_len]
  show _ <= 4 * (n + n + 2 + (fx.length + fx.length + 2 + (s.length + s.length + 2 + (h.length + h.length + 2 + 0))))
  exact Nat.le.intro (k := n + fx.length + s.length + h.length + 19) (by
    generalize fx.length = F
    generalize s.length = S
    generalize h.length = H
    lib_nat)

end Found.Owf199

#print axioms Found.Owf199.mvG
#print axioms Found.Owf199.fin_res
#print axioms Found.Owf199.compR_fin
