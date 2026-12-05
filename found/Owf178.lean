/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 178. found/Owf178 -- the decoder as one register-machine program (T332L, the
  Goldreich--Levin law, 11).

  The first 21 instructions (prepP) unpack the input enc fx (enc (1^m) (enc S (encT toks))):
  register 5 gets the reverse of fx, 2 gets 1^m, 4 the reverse of S, and 13 the token stream.
  This is the decoder state at the dispatcher, so the program glP IP IF = GP 21 prepP IP IF
  returns interp pbM okM toks [] [].
    * prepP, prep_run: the unpacking;
    * gp_res: the result of glP IP IF on its input.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf177

namespace Found.Owf178

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf140 (uo_X uo_S uo_o)
open Found.Owf148 (unR)
open Found.Owf163 (an_cons)
open Found.Owf168 (Tok interp)
open Found.Owf171 (gst gst_val pt_of)
open Found.Owf176 (encT GP gp_parts gp_len hE)
open Found.Owf177 (pbM okM costS loop_run)

def prepP : List Ins :=
  (Found.Pnp71.unencP 13 5).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
    (Found.Pnp71.unencP 13 4).map (shift 14))

def glP (IP IF : List Ins) : List Ins := GP 21 prepP IP IF

theorem prep_run (prog : List Ins) (hs : Sub prog 0 prepP) (fx S : List Bool) (m : Nat) (T : List Bool) :
    Exists fun y => Runs prog ((4 * fx.length + 2) + (4 * (tr m).length + 2) + (4 * S.length + 2)) 0
      (inpR (enc fx (enc (tr m) (enc S T)))) 21 y /\
      forall i, y i = gst T (tr m) (revApp S []) (revApp fx []) [] [] i := by
  have s0 := sub_app_l _ _ _ _ hs
  have r0 := sub_app_r _ _ _ _ hs
  have s1 : Sub prog 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r0
  have s2 : Sub prog 14 ((Found.Pnp71.unencP 13 4).map (shift 14)) := sub_app_r _ _ _ _ r0
  let x0 := inpR (enc fx (enc (tr m) (enc S T)))
  have u1 := unR prog 0 5 (sub_frag _ _ _ s0) rfl fx (enc (tr m) (enc S T)) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 5 x0 fx (enc (tr m) (enc S T))
  have u2 := unR prog 7 2 (sub_frag _ _ _ s1) rfl (tr m) (enc S T) x1 (uo_S 13 5 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 (tr m) (enc S T)
  have u3 := unR prog 14 4 (sub_frag _ _ _ s2) rfl S T x2 (uo_S 13 2 rfl x1 _ _)
  let x3 := Found.Pnp71.unOut 13 4 x2 S T
  refine Exists.intro x3 (And.intro (runs_seq prog _ _ 0 14 21 x0 x2 x3 (runs_seq prog _ _ 0 7 14 x0 x1 x2 u1 u2) u3) ?_)
  refine pt_of x3 _ [13, 2, 4, 5] (And.intro (uo_S 13 4 rfl x2 S T) (And.intro ?_ (And.intro ?_ (And.intro ?_ True.intro)))) ?_
  · exact (uo_o 13 4 2 rfl rfl x2 S T).trans ((uo_X 13 2 x1 (tr m) (enc S T)).trans
      ((congrArg (revApp (tr m)) (uo_o 13 5 2 rfl rfl x0 _ _)).trans (Found.Owf137.revApp_tr m)))
  · exact (uo_X 13 4 x2 S T).trans (congrArg (revApp S) ((uo_o 13 2 4 rfl rfl x1 _ _).trans (uo_o 13 5 4 rfl rfl x0 _ _)))
  · exact (uo_o 13 4 5 rfl rfl x2 S T).trans ((uo_o 13 2 5 rfl rfl x1 _ _).trans (uo_X 13 5 x0 fx _))
  · intro i hi
    have c1 := an_cons i 13 _ hi
    have c2 := an_cons i 2 _ c1.2
    have c3 := an_cons i 4 _ c2.2
    have c4 := an_cons i 5 _ c3.2
    refine ((uo_o 13 4 i c3.1 c1.1 x2 S T).trans ((uo_o 13 2 i c2.1 c1.1 x1 _ _).trans (uo_o 13 5 i c4.1 c1.1 x0 _ _))).trans ?_
    rw [gst_val]
    show selR (Nat.beq i 13) _ [] = _
    rw [c1.1, c2.1, c3.1, c4.1]
    cases Nat.beq i 7 with
    | true => rfl
    | false =>
      cases Nat.beq i 8 with
      | true => rfl
      | false => rfl

def glB (IP IF : List Ins) (m : Nat) (fx S : List Bool) (toks : List Tok) : Nat :=
  (4 * fx.length + 2) + (4 * (tr m).length + 2) + (4 * S.length + 2) +
    costS IP IF m (revApp S []) (revApp fx []) toks [] []

theorem gp_res (IP IF : List Ins) (m : Nat) (fx S : List Bool) (toks : List Tok) (t : Nat)
    (ht : glB IP IF m fx S toks <= t) :
    resRM (glP IP IF) t (enc fx (enc (tr m) (enc S (encT toks)))) =
      some (interp (pbM IP m (revApp S []) (revApp fx [])) (okM IF m (revApp S []) (revApp fx [])) toks [] []) := by
  have hp := gp_parts 21 prepP IP IF rfl
  have h0 : Sub (glP IP IF) 0 (glP IP IF) := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have ⟨y1, hy1⟩ := prep_run (glP IP IF) (sub_app_l _ _ _ _ h0) fx S m (encT toks)
  have ⟨K, y, hy⟩ := loop_run (glP IP IF) 21 IP IF hp m (revApp S []) (revApp fx []) toks [] [] y1 hy1.2
  have r := runs_seq (glP IP IF) _ K 0 21 (hE 21 IP IF) _ y1 y hy1.1 hy.2.1
  rw [<- gp_len 21 prepP IP IF rfl] at r
  rw [Found.Owf125.res_of_runs (glP IP IF) _ t _ y r (Nat.le_trans (Nat.add_le_add_left hy.1 _) ht), hy.2.2]

end Found.Owf178

#print axioms Found.Owf178.prep_run
#print axioms Found.Owf178.gp_res
