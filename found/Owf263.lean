/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 263. found/Owf263 -- clocked stage programs give the same answer with more fuel
  (T332L, P5e padding).

  Owf139.pre_clock / pre_acc are stated at the fuel pe (preB r c b |A|) n.  The same proof works at
  every larger fuel t: the prefix stages Rs still finish (frun_le) and the clocked last stage
  CompN A b still runs A for exactly pe b n steps (clockN_rmf).
    * pre_clock_ge, pre_acc_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf262

namespace Found.Owf263

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf125 (frun RMF)
open Found.Owf132 (CompN clockN_rmf)
open Found.Owf139 (preB frun_le frun_app bnd_ok)

theorem pre_clock_ge (Rs : List (List Ins)) (r c : PE) (rho : List Bool -> List Bool) (P : Nat -> List Bool -> Prop)
    (hR : forall n x, P n x -> frun Rs (pe r n) x = some (enc (rho x) (tr n)))
    (hl : forall n x, P n x -> (rho x).length <= pe c n) (A : List (List Ins)) (b : PE) :
    forall n x t, P n x -> pe (preB r c b A.length) n <= t ->
      frun (Rs ++ [CompN A b]) t x = frun A (pe b n) (rho x) := by
  intro n x t hx ht
  have h1 : frun Rs t x = some (enc (rho x) (tr n)) :=
    frun_le Rs _ _ x _ (hR n x hx) (Nat.le_trans (Nat.le_add_right _ _) ht)
  rw [frun_app Rs [CompN A b] _ x _ h1]
  exact clockN_rmf A b n (rho x) _
    (Nat.le_trans (Nat.le_trans (bnd_ok A.length b c n (rho x).length (hl n x hx)) (Nat.le_add_left _ _)) ht)

theorem pre_acc_ge (Rs : List (List Ins)) (r c : PE) (rho : List Bool -> List Bool) (P : Nat -> List Bool -> Prop)
    (hR : forall n x, P n x -> frun Rs (pe r n) x = some (enc (rho x) (tr n)))
    (hl : forall n x, P n x -> (rho x).length <= pe c n) (A : List (List Ins)) (b : PE) :
    forall n x t, P n x -> pe (preB r c b A.length) n <= t ->
      Found.Owf3.acc RMF (Rs ++ [CompN A b]) t x = Found.Owf3.acc RMF A (pe b n) (rho x) := by
  intro n x t hx ht
  show Found.Owf3.bitOut (frun (Rs ++ [CompN A b]) t x) = Found.Owf3.bitOut (frun A (pe b n) (rho x))
  rw [pre_clock_ge Rs r c rho P hR hl A b n x t hx ht]

end Found.Owf263

#print axioms Found.Owf263.pre_clock_ge
#print axioms Found.Owf263.pre_acc_ge
