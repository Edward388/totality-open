/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 268. found/Owf268 -- the padded combined generator stretches by one bit
  (T332L, P5e).

  (Gpad f w).length = w.length + 1 for every w: below lenF 0 it appends one bit; otherwise the
  combined generator turns the first lenF n bits into lenF n + 1 bits (Owf267.len_Gfin) and the
  rest is copied.
    * len_Gpad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf267

namespace Found.Owf268

open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf48 (nOf)
open Found.Owf214 (Nb)
open Found.Owf262 (tOf)
open Found.Owf266 (lenF)
open Found.Owf267 (Gpad len_Gfin)

theorem len_GpadL (L0 : Nat) (f : List Bool -> List Bool) (hL : lenF f 0 <= L0) (w : List Bool) :
    (Found.Owf267.GpadL L0 f w).length = w.length + 1 := by
  unfold Found.Owf267.GpadL
  cases e : Nat.ble L0 w.length with
  | false => exact len_app w [false]
  | true =>
    have h0 := Found.Owf48.ble_t _ _ e
    have hle := Found.Owf48.nOf_le (lenF f) w.length (Nat.le_trans hL h0)
    generalize nOf (lenF f) w.length = n at hle ⊢
    have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
    have hw : w.length = lenF f n + r := hr.symm
    show (Found.Owf256.Gfin f (Nb n) (tOf (Nb n)) (lenF f n + 1) (tk (lenF f n) w) ++ dp (lenF f n) w).length =
      w.length + 1
    rw [len_app, len_Gfin, len_dp _ _ w hw, hw]
    generalize lenF f n = A
    lib_nat

theorem len_Gpad (f : List Bool -> List Bool) (w : List Bool) : (Gpad f w).length = w.length + 1 :=
  len_GpadL (lenF f 0) f (Nat.le_refl _) w

end Found.Owf268

#print axioms Found.Owf268.len_GpadL
#print axioms Found.Owf268.len_Gpad
