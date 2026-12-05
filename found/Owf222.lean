/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 222. found/Owf222 -- the cons stage and two constant-shape maps (T332L, the general
  generator, P5b 8).

    * Cons: enc a (enc b []) to enc a b (cons_res, cf_cons);
    * cf_len: z to 1^|z| (Wrap, Ref, Fst);
    * cf_nil: z to [] (Wrap, Drop).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf221

namespace Found.Owf222

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run pushes_run cost_le revDbl_eq)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (D0 D1 TT tt_val tt_other dbl16 inp_other)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR)
open Found.Owf187 (compR_stage compR_drop)
open Found.Owf188 (compR_mono ref_R)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_ext IsE cf_fst)

def Cons : List Ins :=
  (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((Found.Pnp71.unencP 13 2).map (shift 7) ++
    ((move 2 16).map (shift 14) ++ (pushI TT ++ (loopP 1 D0 D1).map (shift 21))))

theorem cons_res (a b : List Bool) (t : Nat)
    (ht : (4 * a.length + 2) + (4 * b.length + 2) + (3 * b.length + 1) + 2 + (a.length * (2 + 2) + 1) <= t) :
    resRM Cons t (enc a (enc b [])) = some (enc a b) := by
  have h0 : Sub Cons 0 Cons := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub Cons 7 ((Found.Pnp71.unencP 13 2).map (shift 7)) := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 : Sub Cons 14 ((move 2 16).map (shift 14)) := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub Cons 19 (pushI TT) := sub_app_l _ _ _ _ r2
  have s4 : Sub Cons 21 ((loopP 1 D0 D1).map (shift 21)) := sub_app_r _ _ _ _ r2
  let x0 := inpR (enc a (enc b []))
  have u1 := Found.Owf148.unR Cons 0 1 (sub_frag _ _ _ s0) rfl a (enc b []) x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 a (enc b [])
  have u2 := Found.Owf148.unR Cons 7 2 (sub_frag _ _ _ s1) rfl b [] x1 (uo_S 13 1 rfl x0 _ _)
  let x2 := Found.Pnp71.unOut 13 2 x1 b []
  have x2_2 : x2 2 = revApp b [] :=
    (uo_X 13 2 x1 b []).trans (congrArg (revApp b) ((uo_o 13 1 2 rfl rfl x0 _ _).trans (inp_other _ 2 rfl)))
  have x2_1 : x2 1 = revApp a [] :=
    (uo_o 13 2 1 rfl rfl x1 b []).trans ((uo_X 13 1 x0 a _).trans (congrArg (revApp a) (inp_other _ 1 rfl)))
  have x2_16 : x2 16 = [] :=
    (uo_o 13 2 16 rfl rfl x1 b []).trans ((uo_o 13 1 16 rfl rfl x0 _ _).trans (inp_other _ 16 rfl))
  have ⟨y1, hy1⟩ := mvR Cons 14 2 16 (sub_frag _ _ _ s2) rfl (revApp b []) x2 x2_2 x2_16
  have pp := pushes_run Cons TT 19 y1 s3
  have lp := loop_run Cons 21 1 D0 D1 (lpAt_of Cons _ 1 D0 D1 s4)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp a []) (pushL TT y1)
    ((tt_other y1 1 rfl).trans ((hy1.2.2.2 1 rfl rfl).trans x2_1))
  have out : loopF 1 D0 D1 (revApp a []) (pushL TT y1) 16 = enc a b := by
    rw [dbl16 1 rfl, revDbl_eq, tt_val, hy1.2.1, rev_rev]
    rfl
  have all : Runs Cons _ 0 x0 Cons.length (loopF 1 D0 D1 (revApp a []) (pushL TT y1)) :=
    runs_seq Cons _ _ _ _ _ x0 _ _ (runs_seq Cons _ _ _ _ _ x0 y1 _ (runs_seq Cons _ _ _ _ _ x0 x2 y1
      (runs_seq Cons _ _ _ _ _ x0 x1 x2 u1 u2) hy1.1) pp) lp
  rw [res_of_runs Cons _ t _ _ all ?_, out]
  refine Nat.le_trans ?_ ht
  have c := cost_le D0 D1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp a [])
  rw [len_revApp_nil] at c
  rw [len_revApp_nil]
  exact Nat.add_le_add_left c _

def IsP (z : List Bool) : Prop := Exists fun a => Exists fun b => z = enc a (enc b [])

theorem cf_cons : CompF IsP (fun z => enc (fE z) (fE (sE z))) := by
  refine compR_stage Cons (.mul (.c 8) .x) _ ?_
  intro z y hzy t ht
  have ⟨⟨a, b, hz⟩, hy0⟩ := hzy
  have hy : y = enc (fE z) (fE (sE z)) := hy0
  rw [hy, hz, fE_enc, sE_enc, fE_enc]
  rw [hz, enc_len, enc_len] at ht
  refine cons_res a b t (Nat.le_trans ?_ ht)
  show _ <= 8 * (a.length + a.length + 2 + (b.length + b.length + 2 + 0))
  exact Nat.le.intro (k := 8 * a.length + 9 * b.length + 24) (by
    generalize a.length = p
    generalize b.length = q
    lib_nat)

theorem cf_wrap (P : List Bool -> Prop) : CompF P (fun z => enc z []) :=
  compR_mono _ _ Found.Owf191.compR_wrap (fun _ _ h => h.2)

theorem cf_ref : CompF IsE (fun z => enc (tr (fE z).length) z) :=
  compR_mono _ _ ref_R (fun z y h => by
    have ⟨⟨u, r, hz⟩, hy0⟩ := h
    have hy : y = enc (tr (fE z).length) z := hy0
    refine Exists.intro u (Exists.intro r (And.intro hz ?_))
    rw [hy, hz, fE_enc])

theorem cf_len (P : List Bool -> Prop) : CompF P (fun z => tr z.length) := by
  have c1 : CompF P (fun z => enc (tr (fE (enc z [])).length) (enc z [])) :=
    cf_comp P IsE (fun z => enc z []) _ (cf_wrap P) cf_ref (fun z _ => Exists.intro z (Exists.intro [] rfl))
  have c2 : CompF P (fun z => fE (enc (tr (fE (enc z [])).length) (enc z []))) :=
    cf_comp P IsE _ fE c1 cf_fst (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  refine cf_ext P _ _ c2 (fun z _ => ?_)
  show tr z.length = fE (enc (tr (fE (enc z [])).length) (enc z []))
  rw [fE_enc, fE_enc]

theorem cf_nil (P : List Bool -> Prop) : CompF P (fun _ => []) := by
  have c1 : CompF P (fun z => sE (enc z [])) :=
    cf_comp P IsE (fun z => enc z []) sE (cf_wrap P) Found.Owf219.cf_drop (fun z _ => Exists.intro z (Exists.intro [] rfl))
  refine cf_ext P _ _ c1 (fun z _ => ?_)
  show [] = sE (enc z [])
  rw [sE_enc]

end Found.Owf222

#print axioms Found.Owf222.cons_res
#print axioms Found.Owf222.cf_cons
#print axioms Found.Owf222.cf_wrap
#print axioms Found.Owf222.cf_ref
#print axioms Found.Owf222.cf_len
#print axioms Found.Owf222.cf_nil
