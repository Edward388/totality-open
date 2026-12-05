/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 185. found/Owf185 -- functions computed by staged programs, closed under
  composition (T332L, computing FG, 1).

  Comp g: some stage list Fs computes g on every z within pe cf |z| fuel. Every stage of a
  staged run gets the same fuel, so the composite of Fs and Hs runs at
  pe cf |z| + pe ch (pe cf |z| + |z|) (the output of Fs has length at most pe cf |z| + |z|).
    * Comp, comp_id, comp_comp;
    * gl_law_comp: Comp f gives the Goldreich--Levin law in RMN (Owf184).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf184

namespace Found.Owf185

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp20 (Ins)
open Found.Pnp4 (enc)
open Found.Owf125 (frun frun_len)
open Found.Owf139 (frun_app frun_le)
open Found.Owf155 (RMN)

def Comp (g : List Bool -> List Bool) : Prop :=
  Exists fun Fs : List (List Ins) => Exists fun cf : PE => forall z, frun Fs (pe cf z.length) z = some (g z)

theorem comp_id : Comp (fun z => z) := Exists.intro [] (Exists.intro (.c 0) (fun _ => rfl))

theorem comp_comp (g h : List Bool -> List Bool) (hg : Comp g) (hh : Comp h) : Comp (fun z => h (g z)) := by
  have ⟨Fs, cf, hF⟩ := hg
  have ⟨Hs, ch, hH⟩ := hh
  refine Exists.intro (Fs ++ Hs) (Exists.intro (.add cf (Found.Pnp3.comp ch (.add cf .x))) ?_)
  intro z
  show frun (Fs ++ Hs) (pe cf z.length + pe (Found.Pnp3.comp ch (.add cf .x)) z.length) z = some (h (g z))
  rw [pe_comp]
  show frun (Fs ++ Hs) (pe cf z.length + pe ch (pe cf z.length + z.length)) z = some (h (g z))
  have h1 : frun Fs (pe cf z.length + pe ch (pe cf z.length + z.length)) z = some (g z) :=
    frun_le Fs _ _ z (g z) (hF z) (Nat.le_add_right _ _)
  rw [frun_app Fs Hs _ z (g z) h1]
  have hl : (g z).length <= pe cf z.length + z.length := frun_len Fs _ z (g z) (hF z)
  exact frun_le Hs _ _ (g z) (h (g z)) (hH (g z))
    (Nat.le_trans (pe_mono _ _ hl ch) (Nat.le_add_left _ _))

theorem gl_law_comp (f : List Bool -> List Bool) (hf : Comp f) : Found.Owf27.GLLaw RMN (fun a u => enc u a) f := by
  have ⟨Fs, cf, hF⟩ := hf
  exact Found.Owf184.gl_law_n f Fs cf hF

end Found.Owf185

#print axioms Found.Owf185.comp_id
#print axioms Found.Owf185.comp_comp
#print axioms Found.Owf185.gl_law_comp
