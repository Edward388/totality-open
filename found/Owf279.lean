/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 279. found/Owf279 -- the logarithm and the block parameter N as computed maps
  (T332L, P5e computability, C4).

  The LGS stage (Owf194.compR_lgs) gives the computed map 1^n |-> 1^(lgC n) on unary inputs
  (cf_lgU), and with a unary polynomial and concatenation 1^n |-> 1^(Nb n) (cf_NbU),
  Nb n = (n + (n+1) n) + lgC n.
    * lgH, cf_lgs, cf_lgU, nlP, cf_NbU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf278

namespace Found.Owf279

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf195 (tr_app)
open Found.Owf214 (Nb)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_ext IsE cf_fst)
open Found.Owf220 (IsU cf_poly)
open Found.Owf274 (cf_cons2 cf_app2)

def IsLg (z : List Bool) : Prop := Exists fun x => Exists fun n => Exists fun R => z = enc x (enc (tr n) R)

def lgH (z : List Bool) : List Bool := enc (tr (lgC (fE (sE z)).length)) z

theorem cf_lgs : CompF IsLg lgH :=
  Found.Owf188.compR_mono _ _ Found.Owf194.compR_lgs (fun z y hzy => by
    have ⟨⟨x, n, R, hz⟩, hy⟩ := hzy
    refine Exists.intro x (Exists.intro n (Exists.intro R (And.intro hz ?_)))
    rw [hy, hz]
    show enc (tr (lgC (fE (sE (enc x (enc (tr n) R)))).length)) (enc x (enc (tr n) R)) = _
    rw [sE_enc, fE_enc, tr_len])

set_option maxHeartbeats 0 in
theorem cf_lgU : CompF IsU (fun z => tr (lgC z.length)) := by
  have cIn : CompF IsU (fun z => enc [] (enc z [])) :=
    cf_cons2 IsU _ _ (Found.Owf222.cf_nil IsU) (Found.Owf222.cf_wrap IsU)
  have c1 := cf_comp IsU IsLg _ lgH cIn cf_lgs (fun z h => by
    have ⟨n, hn⟩ := h
    exact Exists.intro [] (Exists.intro n (Exists.intro [] (by rw [hn]))))
  have c2 := cf_comp IsU IsE _ fE c1 cf_fst (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  refine cf_ext IsU _ _ c2 (fun z _ => ?_)
  show tr (lgC z.length) = fE (enc (tr (lgC (fE (sE (enc [] (enc z [])))).length)) (enc [] (enc z [])))
  rw [sE_enc, fE_enc, fE_enc]

/-- n + (n + 1) n as a polynomial. -/
def nlP : PE := .add .x (.mul (.add .x (.c 1)) .x)

set_option maxHeartbeats 0 in
theorem cf_NbU : CompF IsU (fun z => tr (Nb z.length)) := by
  have c := cf_app2 IsU _ _ (cf_poly nlP) cf_lgU
  refine cf_ext IsU _ _ c (fun z _ => ?_)
  show tr (pe nlP z.length + lgC z.length) = tr (pe nlP z.length) ++ tr (lgC z.length)
  rw [tr_app]

end Found.Owf279

#print axioms Found.Owf279.cf_lgs
#print axioms Found.Owf279.cf_lgU
#print axioms Found.Owf279.cf_NbU
