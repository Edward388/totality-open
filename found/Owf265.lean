/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 265. found/Owf265 -- the padding law in RMN at every larger fuel (T332L, P5e padding).

  For D with fuel pe b: there are D' and b' such that, for every index k, input u, padding w and
  advice a with |u| <= k + 1 and |w| <= k, and every fuel t >= pe b' k,
      acc D' t (encN (encPQu k [] [] (enc w a)) u) = acc D (pe b k) (encN a (u ++ w))
  (Owf264.law_adv_ge with Phi = appF on IsE2 and c = x + 1).
    * pad_law.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf264

namespace Found.Owf265

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf3 (acc)
open Found.Owf143 (encPQu)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf219 (IsE2 cf_app)
open Found.Owf221 (appF)

theorem pad_law (D : RMN.Prog) (b : PE) :
    Exists fun D' : RMN.Prog => Exists fun b' : PE =>
      forall (k : Nat) (u w a : List Bool) (t : Nat), u.length <= k + 1 -> w.length <= k -> pe b' k <= t ->
        acc RMN D' t (encN (encPQu k [] [] (enc w a)) u) = acc RMN D (pe b k) (encN a (u ++ w)) := by
  have ⟨D', b', h⟩ := Found.Owf264.law_adv_ge IsE2 appF cf_app (.add .x (.c 1)) D b
  refine Exists.intro D' (Exists.intro b' (fun k u w a t hu hw ht => ?_))
  have e := h k u w a t (Exists.intro u (Exists.intro w (Exists.intro [] rfl))) hu
    (Nat.le_trans hw (Nat.le_add_right k 1)) ht
  rw [Found.Owf227.appF_val] at e
  exact e

end Found.Owf265

#print axioms Found.Owf265.pad_law
