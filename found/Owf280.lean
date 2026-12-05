/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 280. found/Owf280 -- the loop parameters from 1^N (T332L, P5e computability, C4).

  On unary inputs 1^N the maps to 1^(tOf N + 1) = 1^(pL N pG N) (a polynomial), 1^(tOf N) (one
  tail), 0^N (the XOR of 1^N with itself), 1^(LFG N) (run FG on 0^N, Owf200.comp_FG, and take the
  length) and 1^(Cc f N (tOf N)) (a unary product) are computed.
    * cf_t1U, cf_tU, cf_zsU, cf_LFGU, cf_CcU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf279

namespace Found.Owf280

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf9 (tl)
open Found.Owf20 (zs)
open Found.Owf91 (FG)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf195 (tr_app)
open Found.Owf211 (pG pL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU cf_poly)
open Found.Owf222 (cf_len)
open Found.Owf238 (xorP QX xorP_val cf_xorP)
open Found.Owf256 (Cc)
open Found.Owf262 (tOf tOf_eq)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tl2)

theorem cf_t1U : CompF IsU (fun z => tr (pL z.length * pG z.length)) :=
  cf_poly (.mul Found.Owf260.pLP Found.Owf260.pGP)

theorem cf_tU : CompF IsU (fun z => tr (tOf z.length)) :=
  cf_ext IsU _ _ (cf_tl2 IsU _ cf_t1U) (fun _ _ => (Found.Owf272.tl_tr _).symm)

set_option maxHeartbeats 0 in
theorem cf_zsU : CompF IsU (fun z => zs z.length) := by
  have c := cf_comp IsU QX _ xorP (cf_cons2 IsU _ _ (Found.Owf219.cf_id IsU)
    (cf_cons2 IsU _ _ (Found.Owf219.cf_id IsU) (Found.Owf222.cf_nil IsU))) cf_xorP
    (fun z _ => Exists.intro _ (Exists.intro _ (And.intro rfl rfl)))
  refine cf_ext IsU _ _ c (fun z h => ?_)
  have ⟨n, hn⟩ := h
  show zs z.length = xorP (enc z (enc z []))
  rw [xorP_val z z rfl, hn, tr_len, Found.Owf278.xorL_tr]

theorem cf_LFGU (f : List Bool -> List Bool) (hf : Comp f) :
    CompF IsU (fun z => tr (LFG (kfG lgC) f z.length)) :=
  cf_comp IsU (fun _ => True) _ (fun x => tr x.length)
    (cf_comp IsU (fun _ => True) _ (FG (kfG lgC) f) cf_zsU (Found.Owf225.comp_cf _ _ (Found.Owf200.comp_FG f hf))
      (fun _ _ => True.intro))
    (cf_len _) (fun _ _ => True.intro)

set_option maxHeartbeats 0 in
theorem cf_CcU (f : List Bool -> List Bool) (hf : Comp f) :
    CompF IsU (fun z => tr (Cc f z.length (tOf z.length))) := by
  have cA : CompF IsU (fun z => tr (LFG (kfG lgC) f z.length) ++ (z ++ tr 1)) :=
    cf_app2 IsU _ _ (cf_LFGU f hf) (cf_app2 IsU _ _ (Found.Owf219.cf_id IsU) (cf_one IsU))
  have c := cf_mul2 IsU _ _ cA cf_t1U (fun z => LFG (kfG lgC) f z.length + (z.length + 1))
    (fun z => pL z.length * pG z.length)
    (fun z h => by
      have ⟨n, hn⟩ := h
      show tr (LFG (kfG lgC) f z.length) ++ (z ++ tr 1) = tr (LFG (kfG lgC) f z.length + (z.length + 1))
      rw [<- tr_app, <- tr_app, hn, tr_len])
    (fun _ _ => rfl)
  refine cf_ext IsU _ _ c (fun z _ => ?_)
  show tr ((tOf z.length + 1) * (LFG (kfG lgC) f z.length + (z.length + 1))) = _
  rw [tOf_eq]

end Found.Owf280

#print axioms Found.Owf280.cf_t1U
#print axioms Found.Owf280.cf_tU
#print axioms Found.Owf280.cf_zsU
#print axioms Found.Owf280.cf_LFGU
#print axioms Found.Owf280.cf_CcU
