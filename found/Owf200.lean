/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 200. found/Owf200 -- FG (kfG lgC) f is computed by register stages, so the
  Goldreich-Levin law holds for it without assumption (T332L, computing FG, 16).

  The seven stages head (Owf191), split (Owf192), LGS (Owf194), KV (Owf197), HT (Owf198), the
  context call of f (Owf188) and FIN (Owf199) send w through
    enc (1^n) (enc w []), enc x (enc (1^n) (enc s [])), enc (1^(lgC n)) (...), enc (1^k) (...),
    enc x (enc (1^n) (enc s (enc h []))), enc (1^n) (enc (f x) (enc s (enc h []))),
    1^n ++ false :: (s ++ (f x ++ h)) = FG (kfG lgC) f w.
    * ones_tr: Owf58.ones n = 1^n;
    * comp_FG: Comp f gives Comp (FG (kfG lgC) f);
    * gl_law_FG: Comp f gives GLLaw RMN for FG (kfG lgC) f (Owf185.gl_law_comp).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf199

namespace Found.Owf200

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf58 (ones Nl)
open Found.Owf81 (kI)
open Found.Owf91 (hG FG)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp gl_law_comp)
open Found.Owf187 (CompR compR_comp comp_of_R)
open Found.Owf188 (compR_mono ctx_comp)

theorem ones_tr : forall n : Nat, ones n = tr n
  | 0 => rfl
  | n + 1 => congrArg (true :: ·) (ones_tr n)

theorem comp_FG (f : List Bool -> List Bool) (hf : Comp f) : Comp (FG (kfG lgC) f) := by
  refine comp_of_R _ (compR_mono _ _ (compR_comp _ _ (compR_comp _ _ (compR_comp _ _ (compR_comp _ _
    (compR_comp _ _ (compR_comp _ _ Found.Owf191.compR_head Found.Owf192.compR_split) Found.Owf194.compR_lgs)
    Found.Owf197.compR_kv) Found.Owf198.compR_ht) (ctx_comp f hf)) Found.Owf199.compR_fin) ?_)
  intro w y hy
  let n := nOf (Nl kI) w.length
  let x := tk n w
  let s := dp n w
  let H := hG (kfG lgC) n x s
  refine Exists.intro (enc (tr n) (enc (f x) (enc s (enc H [])))) (And.intro ?_ ?_)
  · refine Exists.intro (enc x (enc (tr n) (enc s (enc H [])))) (And.intro ?_ ?_)
    · refine Exists.intro (enc (tr (kfG lgC n s)) (enc x (enc (tr n) (enc s [])))) (And.intro ?_ ?_)
      · refine Exists.intro (enc (tr (lgC n)) (enc x (enc (tr n) (enc s [])))) (And.intro ?_ ?_)
        · refine Exists.intro (enc x (enc (tr n) (enc s []))) (And.intro ?_ ?_)
          · refine Exists.intro (enc (tr n) (enc w [])) (And.intro rfl ?_)
            exact Exists.intro n (Exists.intro w (And.intro rfl rfl))
          · exact Exists.intro x (Exists.intro n (Exists.intro (enc s []) (And.intro rfl rfl)))
        · exact Exists.intro x (Exists.intro n (Exists.intro s (And.intro rfl rfl)))
      · exact Exists.intro x (Exists.intro n (Exists.intro s (And.intro rfl rfl)))
    · exact Exists.intro x (Exists.intro (tr n) (Exists.intro (enc s (enc H [])) (And.intro rfl rfl)))
  · refine Exists.intro n (Exists.intro (f x) (Exists.intro s (Exists.intro H (And.intro rfl ?_))))
    rw [hy]
    show ones n ++ false :: (s ++ (f x ++ H)) = _
    rw [ones_tr]

theorem gl_law_FG (f : List Bool -> List Bool) (hf : Comp f) :
    Found.Owf27.GLLaw RMN (fun a u => enc u a) (FG (kfG lgC) f) :=
  gl_law_comp _ (comp_FG f hf)

end Found.Owf200

#print axioms Found.Owf200.ones_tr
#print axioms Found.Owf200.comp_FG
#print axioms Found.Owf200.gl_law_FG
