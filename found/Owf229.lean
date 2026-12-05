/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 229. found/Owf229 -- iterates are computed, in general (T332L, the general
  generator, P5c 2).

  If g is computed on the states S, the start state x0 z and the count 1^(jl z) are computed
  from z, and the first jl z iterates are states of length at most pe B |z|, then
  z to iterL g (jl z) (x0 z) is computed: the stages build enc (1^(pe B |z|)) (enc 1^j x0) and
  run IterO (Owf216.iter_comp).
    * cf_iterG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf228

namespace Found.Owf229

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf147 (tr_len)
open Found.Owf187 (compR_comp)
open Found.Owf188 (compR_mono)
open Found.Owf215 (iterL)
open Found.Owf216 (IterR iter_comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair)
open Found.Owf220 (IsU cf_poly)
open Found.Owf222 (IsP cf_cons cf_len)
open Found.Owf227 (consF consF_val)

theorem cf_iterG (R S : List Bool -> Prop) (g x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat)
    (hg : CompF S g) (hx0 : CompF R x0) (hj : CompF R jf) (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (htraj : forall z, R z -> forall i, i < jl z -> S (iterL g i (x0 z)) /\ (iterL g i (x0 z)).length <= pe B z.length) :
    CompF R (fun z => iterL g (jl z) (x0 z)) := by
  let nN : List Bool -> List Bool := fun z => tr (pe B (tr z.length).length)
  have cN : CompF R nN := cf_comp R IsU (fun z => tr z.length) _ (cf_len R) (cf_poly B) (fun z _ => Exists.intro _ rfl)
  let inner : List Bool -> List Bool := fun z => consF (enc (jf z) (enc (x0 z) []))
  have cI : CompF R inner := cf_comp R IsP _ consF (cf_pair R jf x0 hj hx0) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  let all : List Bool -> List Bool := fun z => consF (enc (nN z) (enc (inner z) []))
  have cA : CompF R all := cf_comp R IsP _ consF (cf_pair R nN inner cN cI) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have vA : forall z, R z -> all z = enc (tr (pe B z.length)) (enc (tr (jl z)) (x0 z)) := by
    intro z h
    show consF (enc (nN z) (enc (consF (enc (jf z) (enc (x0 z) []))) [])) = _
    rw [consF_val, consF_val, hjn z h]
    show enc (tr (pe B (tr z.length).length)) _ = _
    rw [tr_len]
  refine compR_mono _ _ (compR_comp _ _ cA (iter_comp g S hg)) ?_
  intro z y hzy
  have hR := hzy.1
  have hy : y = iterL g (jl z) (x0 z) := hzy.2
  refine Exists.intro (all z) (And.intro (And.intro hR rfl) ?_)
  refine Exists.intro (pe B z.length) (Exists.intro (jl z) (Exists.intro (x0 z) (And.intro (htraj z hR)
    (And.intro (vA z hR) hy))))

end Found.Owf229

#print axioms Found.Owf229.cf_iterG
