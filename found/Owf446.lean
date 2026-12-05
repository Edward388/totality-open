/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 446. found/Owf446 -- a staged program as one self-clocked register program
  (toward the bridge from the RMN chain to P differs from NP on the register machine).

  SP As e = ELEN (Owf445) followed by the clocked one-stage form CompN As e (Owf132), shifted
  by 21.  On input x, ELEN writes enc x 1^|x|, and CompN runs As with clock pe e |x|.
    * runs_eqv: runs from pointwise equal registers end at the same counter with pointwise
      equal registers;
    * sp_res: frun As (pe e |x|) x = some z gives resRM (SP As e) t x = some z from
      t >= 14 |x| + 5 + bndN |As| e |x| |x|;
    * spE: that bound as a polynomial expression;
    * comp_rm: a function computed by a staged program (Owf185.Comp) is computed by one
      register program in the sense of Owf4.CompRM.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf445
import found.Owf185

namespace Found.Owf446

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg nthI run run_eqv)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr tr_len)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside frag_runs)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM CompRM)
open Found.Owf125 (frun res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (len_app map_len)
open Found.Owf132 (CompN bndN compN_some)
open Found.Owf445 (elP el_run)
open Found.Owf444 (res_runs comp_rm_of_res)

theorem runs_eqv (P : List Ins) (n o o' : Nat) (x x' y : Nat -> List Bool) (h : Runs P n o x o' y)
    (hx : forall i, x' i = x i) :
    (run P n (Cfg.mk o x')).pc = o' /\ forall i, (run P n (Cfg.mk o x')).regs i = y i := by
  have e := run_eqv P n (Cfg.mk o x') (Cfg.mk o x) (And.intro rfl hx)
  exact And.intro (e.1.trans h.1) (fun i => (e.2 i).trans (h.2 i))

def SP (As : List (List Ins)) (e : PE) : List Ins :=
  elP.map (shift 0) ++ (CompN As e).map (shift 21)

theorem sp_len (As : List (List Ins)) (e : PE) : (SP As e).length = 21 + (CompN As e).length := by
  show (elP.map (shift 0) ++ (CompN As e).map (shift 21)).length = _
  rw [len_app, map_len, map_len]
  rfl

theorem sub_sp (As : List (List Ins)) (e : PE) : Sub (SP As e) 0 (elP.map (shift 0) ++ (CompN As e).map (shift 21)) := by
  intro i ins h
  rw [Nat.zero_add]
  exact h

theorem frag_el (As : List (List Ins)) (e : PE) : Frag (SP As e) 0 elP :=
  sub_frag _ _ _ (sub_app_l _ _ _ _ (sub_sp As e))

theorem frag_c (As : List (List Ins)) (e : PE) : Frag (SP As e) 21 (CompN As e) := by
  have a := sub_app_r _ _ _ _ (sub_sp As e)
  rw [map_len] at a
  exact sub_frag _ _ _ a

theorem sp_res (As : List (List Ins)) (e : PE) (x z : List Bool) (h : frun As (pe e x.length) x = some z) (t : Nat)
    (ht : 14 * x.length + 5 + bndN As.length e x.length x.length <= t) :
    resRM (SP As e) t x = some z := by
  have ⟨R, s1, hR⟩ := el_run (SP As e) 0 (frag_el As e) x
  have hc := compN_some As e x.length x z (bndN As.length e x.length x.length) (Nat.le_refl _) h
  have ⟨N1, y, hN1, hr, hin, hy⟩ := res_runs (CompN As e) _ _ z hc
  have fr := frag_runs (SP As e) 21 (CompN As e) (frag_c As e) N1 _ y hr hin
  have fr' := runs_eqv (SP As e) N1 21 _ _ R y fr hR
  have s2 : Runs (SP As e) N1 21 R (21 + (CompN As e).length) (run (SP As e) N1 (Cfg.mk 21 R)).regs :=
    And.intro fr'.1 (fun _ => rfl)
  have tot := runs_seq (SP As e) _ _ 0 21 _ _ _ _ s1 s2
  rw [(sp_len As e).symm] at tot
  rw [res_of_runs (SP As e) _ t x _ tot (Nat.le_trans (Nat.add_le_add_left hN1 _) ht), fr'.2 16, hy]

def spE (k : Nat) (e : PE) : PE :=
  .add (.add (.mul (.c 14) .x) (.c 5))
    (.add (.add (.add (.add (.mul (.c 4) .x) (.c 2)) (.mul (.c k) (Found.Pnp42.ecP e))) (.add (.mul (.c 3) .x) (.c 1)))
      (.mul (.c k) (.add (.mul (.c 8) e) (.c 3))))

theorem spE_pe (k : Nat) (e : PE) (n : Nat) : pe (spE k e) n = 14 * n + 5 + bndN k e n n := by
  show 14 * n + 5 + ((4 * n + 2) + k * pe (Found.Pnp42.ecP e) n + (3 * n + 1) + k * (8 * pe e n + 3)) = _
  rw [Found.Pnp42.ecP_pe]
  rfl

theorem comp_rm (Fs : List (List Ins)) (cf : PE) (f : List Bool -> List Bool)
    (hF : forall z, frun Fs (pe cf z.length) z = some (f z)) : CompRM (SP Fs cf) (spE Fs.length cf) f :=
  comp_rm_of_res (SP Fs cf) (spE Fs.length cf) f
    (fun x => sp_res Fs cf x (f x) (hF x) _ (Nat.le_of_eq (spE_pe Fs.length cf x.length).symm))

theorem comp_rm' (f : List Bool -> List Bool) (h : Found.Owf185.Comp f) :
    Exists fun F => Exists fun e => CompRM F e f :=
  match h with
  | Exists.intro Fs (Exists.intro cf hF) => Exists.intro _ (Exists.intro _ (comp_rm Fs cf f hF))

end Found.Owf446

#print axioms Found.Owf446.runs_eqv
#print axioms Found.Owf446.sp_len
#print axioms Found.Owf446.frag_el
#print axioms Found.Owf446.frag_c
#print axioms Found.Owf446.sp_res
#print axioms Found.Owf446.spE_pe
#print axioms Found.Owf446.comp_rm
#print axioms Found.Owf446.comp_rm'
