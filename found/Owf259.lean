/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 259. found/Owf259 -- the total seed length of all candidates (T332L, P5e).

  Every candidate i <= K + 1 has seed length at most B = (K+1) C + (K0 + (K+1) K0) (Owf257), so
  the c candidates i, ..., i + c - 1 (i + c <= K + 2) have total seed length at most c B
  (sumN_lsFrom_le); in particular the total seed length S of Owf256 is at most (K0 + 2) B (S_le),
  and it is at least the seed length of candidate 0 (S_ge).
    * sumN_lsFrom_le, S_le, S_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf258

namespace Found.Owf259

open Found.Owf252 (sumN)
open Found.Owf255 (slen lsFrom)
open Found.Owf256 (K0 Cc lsAll)

theorem sumN_lsFrom_le (C K0' K : Nat) :
    forall (c i : Nat), i + c <= K + 2 ->
      sumN (lsFrom C K0' K i c) <= c * ((K + 1) * C + (K0' + (K + 1) * K0')) := by
  intro c
  induction c with
  | zero => intro i _; exact Nat.zero_le _
  | succ c ih =>
    intro i h
    have hi : i <= K + 1 := by
      have h1 : i + 1 <= K + 2 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 c) i) h
      exact Nat.le_of_succ_le_succ h1
    have h2 : i + 1 + c <= K + 2 := by
      have e : i + 1 + c = i + (c + 1) := by lib_nat
      rw [e]
      exact h
    show slen C K0' K i + sumN (lsFrom C K0' K (i + 1) c) <= (c + 1) * ((K + 1) * C + (K0' + (K + 1) * K0'))
    have e2 : (c + 1) * ((K + 1) * C + (K0' + (K + 1) * K0')) =
        ((K + 1) * C + (K0' + (K + 1) * K0')) + c * ((K + 1) * C + (K0' + (K + 1) * K0')) := by
      generalize (K + 1) * C + (K0' + (K + 1) * K0') = B
      lib_nat
    rw [e2]
    exact Nat.add_le_add (Found.Owf257.slen_le C K0' K i hi) (ih (i + 1) h2)

theorem S_le (f : List Bool -> List Bool) (N t : Nat) :
    sumN (lsAll f N t) <= (K0 N t + 2) * ((K0 N t + 1) * Cc f N t + (K0 N t + (K0 N t + 1) * K0 N t)) :=
  sumN_lsFrom_le (Cc f N t) (K0 N t) (K0 N t) (K0 N t + 1 + 1) 0
    (Nat.le_of_eq (Nat.zero_add _))

theorem S_ge (f : List Bool -> List Bool) (N t : Nat) :
    slen (Cc f N t) (K0 N t) (K0 N t) 0 <= sumN (lsAll f N t) :=
  Nat.le_add_right _ _

end Found.Owf259

#print axioms Found.Owf259.sumN_lsFrom_le
#print axioms Found.Owf259.S_le
#print axioms Found.Owf259.S_ge
