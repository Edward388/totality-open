/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 333. found/Owf333 -- the padding of a computed function is computed (T332L, weak to
  strong, 16).

  padF c g w (Owf318) is padTo K (enc (g w) []) with K = pe c |w| + pe c |w| + 2; when
  |g w| <= pe c |w| this is tk K (enc (g w) [] ++ 0^K) (Owf319.padTo_tk), built from the length,
  a polynomial (Owf220.cf_poly), zeros (Owf280.cf_zsU), the wrapping (Owf222.cf_wrap),
  concatenation and take (Owf274, Owf275).
    * ccP, padF_tk, cf_padF, comp_padF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf332

namespace Found.Owf333

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (tk)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU cf_poly)
open Found.Owf222 (cf_len cf_wrap)
open Found.Owf274 (cf_app2)
open Found.Owf275 (cf_tk2)
open Found.Owf318 (padF enc_le)

def ccP (c : PE) : PE := .add (.add c c) (.c 2)

theorem padF_tk (c : PE) (g : List Bool -> List Bool) (hb : forall w, (g w).length <= pe c w.length)
    (w : List Bool) : padF c g w = tk (pe (ccP c) w.length) (enc (g w) [] ++ zs (pe (ccP c) w.length)) :=
  Found.Owf319.padTo_tk _ _ _ (enc_le c g hb w) (Nat.le_add_left _ _)

theorem cf_padF (c : PE) (g : List Bool -> List Bool) (hg : Comp g)
    (hb : forall w, (g w).length <= pe c w.length) : CompF (fun _ => True) (padF c g) := by
  let P : List Bool -> Prop := fun _ => True
  have cK : CompF P (fun w => tr (pe (ccP c) w.length)) :=
    cf_ext P _ _ (cf_comp P IsU (fun w => tr w.length) (fun z => tr (pe (ccP c) z.length)) (cf_len P)
      (cf_poly (ccP c)) (fun w _ => Exists.intro _ rfl)) (fun w _ => by
        show tr (pe (ccP c) w.length) = tr (pe (ccP c) (tr w.length).length)
        rw [tr_len])
  have cZ : CompF P (fun w => zs (pe (ccP c) w.length)) :=
    cf_ext P _ _ (cf_comp P IsU (fun w => tr (pe (ccP c) w.length)) (fun z => zs z.length) cK
      Found.Owf280.cf_zsU (fun w _ => Exists.intro _ rfl)) (fun w _ => by
        show zs (pe (ccP c) w.length) = zs (tr (pe (ccP c) w.length)).length
        rw [tr_len])
  have cE : CompF P (fun w => enc (g w) []) :=
    cf_comp P (fun _ => True) g (fun z => enc z []) (Found.Owf225.comp_cf P g hg) (cf_wrap _)
      (fun _ _ => True.intro)
  have cA := cf_app2 P _ _ cE cZ
  have cT := cf_tk2 P (fun w => tr (pe (ccP c) w.length)) (fun w => enc (g w) [] ++ zs (pe (ccP c) w.length))
    cK cA (fun w => pe (ccP c) w.length) (fun _ _ => rfl)
  exact cf_ext P _ _ cT (fun w _ => padF_tk c g hb w)

theorem comp_padF (c : PE) (g : List Bool -> List Bool) (hg : Comp g)
    (hb : forall w, (g w).length <= pe c w.length) : Comp (padF c g) :=
  Found.Owf307.comp_of_cf _ (cf_padF c g hg hb)

end Found.Owf333

#print axioms Found.Owf333.padF_tk
#print axioms Found.Owf333.cf_padF
#print axioms Found.Owf333.comp_padF
