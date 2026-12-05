/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 287. found/Owf287 -- appending stages to a staged run (T332L, tools for PRG to OWF
  in RMN).

  For staged runs at one fuel t: a run that fails stays failed when more stages follow
  (frun_app_none), and a run that succeeds with y continues as the further stages on y
  (frun_app_some); a failed run gives the bit false (bitOut_none).
    * frun_app_none, frun_app_some, bitOut_none.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf286

namespace Found.Owf287

open Found.Pnp20 (Ins)
open Found.Owf4 (resRM)
open Found.Owf124 (pick)
open Found.Owf125 (frun)

theorem frun_app_none (Gs : List (List Ins)) (t : Nat) :
    forall (Fs : List (List Ins)) (z : List Bool), frun Fs t z = none -> frun (Fs ++ Gs) t z = none
  | [], _, h => by cases h
  | I :: Fs, z, h => by
    show pick (resRM I t z) (frun (Fs ++ Gs) t) none = none
    have h' : pick (resRM I t z) (frun Fs t) none = none := h
    cases e : resRM I t z with
    | none => rfl
    | some y =>
      rw [e] at h'
      exact frun_app_none Gs t Fs y h'

theorem frun_app_some (Gs : List (List Ins)) (t : Nat) :
    forall (Fs : List (List Ins)) (z y : List Bool), frun Fs t z = some y -> frun (Fs ++ Gs) t z = frun Gs t y
  | [], z, y, h => by
    cases h
    rfl
  | I :: Fs, z, y, h => by
    show pick (resRM I t z) (frun (Fs ++ Gs) t) none = frun Gs t y
    have h' : pick (resRM I t z) (frun Fs t) none = some y := h
    cases e : resRM I t z with
    | none =>
      rw [e] at h'
      cases h'
    | some w =>
      rw [e] at h'
      exact frun_app_some Gs t Fs w y h'

theorem bitOut_none : Found.Owf3.bitOut none = false := rfl

end Found.Owf287

#print axioms Found.Owf287.frun_app_none
#print axioms Found.Owf287.frun_app_some
#print axioms Found.Owf287.bitOut_none
