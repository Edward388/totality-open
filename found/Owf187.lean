/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 187. found/Owf187 -- staged computation of relations, and the drop stage
  (T332L, computing FG, 3).

  CompR R: one stage list sends every z to every y with R z y (so R is a partial function on its
  domain) within pe c |z| fuel. Relations compose like functions (Owf185.comp_comp); a single
  register program with a polynomial step bound is a stage.
    * CompR, compR_comp, comp_of_R, compR_stage;
    * Drop (17 instructions): enc a r goes to r; drop_res, compR_drop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf186

namespace Found.Owf187

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp20 (Ins revApp move)
open Found.Pnp21 (Runs runs_seq shift)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf4 (resRM)
open Found.Owf125 (frun frun_len rev_rev res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf137 (inp_other)
open Found.Owf139 (frun_app frun_le)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil)
open Found.Owf148 (mvR unR)
open Found.Owf185 (Comp)

def CompR (R : List Bool -> List Bool -> Prop) : Prop :=
  Exists fun Fs : List (List Ins) => Exists fun cf : PE =>
    forall z y, R z y -> frun Fs (pe cf z.length) z = some y

theorem compR_comp (R S : List Bool -> List Bool -> Prop) (hR : CompR R) (hS : CompR S) :
    CompR (fun z w => Exists fun y => R z y /\ S y w) := by
  have ⟨Fs, cf, hF⟩ := hR
  have ⟨Hs, ch, hH⟩ := hS
  refine Exists.intro (Fs ++ Hs) (Exists.intro (.add cf (Found.Pnp3.comp ch (.add cf .x))) ?_)
  intro z w hzw
  have ⟨y, hy⟩ := hzw
  show frun (Fs ++ Hs) (pe cf z.length + pe (Found.Pnp3.comp ch (.add cf .x)) z.length) z = some w
  rw [pe_comp]
  show frun (Fs ++ Hs) (pe cf z.length + pe ch (pe cf z.length + z.length)) z = some w
  have h1 : frun Fs (pe cf z.length + pe ch (pe cf z.length + z.length)) z = some y :=
    frun_le Fs _ _ z y (hF z y hy.1) (Nat.le_add_right _ _)
  rw [frun_app Fs Hs _ z y h1]
  have hl : y.length <= pe cf z.length + z.length := frun_len Fs _ z y (hF z y hy.1)
  exact frun_le Hs _ _ y w (hH y w hy.2) (Nat.le_trans (pe_mono _ _ hl ch) (Nat.le_add_left _ _))

theorem comp_of_R (g : List Bool -> List Bool) (h : CompR (fun z y => y = g z)) : Comp g := by
  have ⟨Fs, cf, hF⟩ := h
  exact Exists.intro Fs (Exists.intro cf (fun z => hF z (g z) rfl))

theorem compR_stage (I : List Ins) (c : PE) (R : List Bool -> List Bool -> Prop)
    (h : forall z y, R z y -> forall t, pe c z.length <= t -> resRM I t z = some y) : CompR R := by
  refine Exists.intro [I] (Exists.intro c ?_)
  intro z y hzy
  show Found.Owf124.pick (resRM I (pe c z.length) z) (frun [] (pe c z.length)) none = some y
  rw [h z y hzy (pe c z.length) (Nat.le_refl _)]
  rfl

/-! ## The drop stage -/

def Drop : List Ins := (Found.Pnp71.unencP 13 1).map (shift 0) ++ ((move 13 5).map (shift 7) ++ (move 5 16).map (shift 12))

theorem drop_res (a r : List Bool) (t : Nat) (ht : (4 * a.length + 2) + (3 * r.length + 1) + (3 * r.length + 1) <= t) :
    resRM Drop t (enc a r) = some r := by
  have h0 : Sub Drop 0 Drop := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 : Sub Drop 7 ((move 13 5).map (shift 7)) := sub_app_l _ _ _ _ r0
  have s2 : Sub Drop 12 ((move 5 16).map (shift 12)) := sub_app_r _ _ _ _ r0
  let x0 := inpR (enc a r)
  have u1 := unR Drop 0 1 (sub_frag _ _ _ s0) rfl a r x0 (inpR_13 _)
  let x1 := Found.Pnp71.unOut 13 1 x0 a r
  have x13 : x1 13 = r := uo_S 13 1 rfl x0 a r
  have x5 : x1 5 = [] := (uo_o 13 1 5 rfl rfl x0 a r).trans (inp_other _ 5 rfl)
  have x16 : x1 16 = [] := (uo_o 13 1 16 rfl rfl x0 a r).trans (inp_other _ 16 rfl)
  have ⟨y1, hy1⟩ := mvR Drop 7 13 5 (sub_frag _ _ _ s1) rfl r x1 x13 x5
  have y16 : y1 16 = [] := (hy1.2.2.2 16 rfl rfl).trans x16
  have ⟨y2, hy2⟩ := mvR Drop 12 5 16 (sub_frag _ _ _ s2) rfl (revApp r []) y1 hy1.2.1 y16
  have all := runs_seq Drop _ _ 0 12 17 x0 y1 y2 (runs_seq Drop _ _ 0 7 12 x0 x1 y1 u1 hy1.1) hy2.1
  rw [len_revApp_nil] at all
  have e : 17 = Drop.length := rfl
  rw [e] at all
  rw [res_of_runs Drop _ t _ y2 all ht, hy2.2.1, rev_rev]

theorem compR_drop : CompR (fun z y => Exists fun a => z = enc a y) := by
  refine compR_stage Drop (.add (.mul (.c 10) .x) (.c 4)) _ ?_
  intro z y hzy t ht
  have ⟨a, ha⟩ := hzy
  rw [ha]
  rw [ha, enc_len] at ht
  refine drop_res a y t (Nat.le_trans ?_ ht)
  show _ <= 10 * (a.length + a.length + 2 + y.length) + 4
  exact Nat.le.intro (k := 16 * a.length + 4 * y.length + 20) (by
    generalize a.length = p
    generalize y.length = q
    lib_nat)

end Found.Owf187

#print axioms Found.Owf187.compR_comp
#print axioms Found.Owf187.comp_of_R
#print axioms Found.Owf187.compR_stage
#print axioms Found.Owf187.drop_res
#print axioms Found.Owf187.compR_drop
