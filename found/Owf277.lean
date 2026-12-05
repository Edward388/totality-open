/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 277. found/Owf277 -- the states of the candidate loop (T332L, P5e computability).

  Every iterate of the candidate loop from <N, t1, K0+1, 0, C, K0, l, 0^l, w> for at most K0 + 1
  steps is a state in IsXst (its accumulator keeps length l) of length at most
  bndX N t1 C K0 l |w| (traj_gX), the side condition of the general iteration rule
  (Owf229.cf_iterG).
    * dpS_le, len_xst, two_le, bndX, isX_it, traj_gX.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf276

namespace Found.Owf277

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf255 (subR lsFrom)
open Found.Owf270 (foldX)
open Found.Owf271 (dpS)
open Found.Owf272 (xst gX Gc it_gX)
open Found.Owf276 (IsXst)

theorem dpS_le : forall (ls : List Nat) (w : List Bool), (dpS ls w).length <= w.length
  | [], _ => Nat.le_refl _
  | n :: ls, w => Nat.le_trans (dpS_le ls (dp n w)) (Found.Owf192.len_dp_le n w)

theorem len_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    (xst N t1 m1 m2 C K0 l acc rest).length =
      (N + N + 2) + ((t1 + t1 + 2) + ((m1 + m1 + 2) + ((m2 + m2 + 2) + ((C + C + 2) + ((K0 + K0 + 2) +
        ((l + l + 2) + ((acc.length + acc.length + 2) + ((rest.length + rest.length + 2) + 0)))))))) := by
  unfold xst
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len,
    tr_len, tr_len, tr_len, tr_len]
  rfl

theorem two_le {x y : Nat} (h : x <= y) : x + x + 2 <= y + y + 2 :=
  Nat.add_le_add_right (Nat.add_le_add h h) 2

def bndX (N t1 C K0 l W : Nat) : Nat :=
  (N + N + 2) + ((t1 + t1 + 2) + (((K0 + 1) + (K0 + 1) + 2) + (((K0 + 1) + (K0 + 1) + 2) + ((C + C + 2) +
    ((K0 + K0 + 2) + ((l + l + 2) + ((l + l + 2) + ((W + W + 2) + 0))))))))

theorem isX_it (F : List Bool -> List Bool) (N t1 C K0 l : Nat) (w : List Bool) (j : Nat) :
    IsXst (iterL (gX F) j (xst N t1 (K0 + 1) 0 C K0 l (zs l) w)) := by
  rw [it_gX]
  have hA : Found.Owf240.AllLen l (Found.Owf252.outs (Gc F N t1 C K0 l) 0 (lsFrom C K0 K0 0 j) w) :=
    Found.Owf253.allLen_outs _ l (fun _ s => Found.Owf11.Gk_len _ l s) _ 0 w
  have hl : (foldX (zs l) (Found.Owf252.outs (Gc F N t1 C K0 l) 0 (lsFrom C K0 K0 0 j) w)).length = l := by
    rw [Found.Owf270.foldX_zs l _ hA]
    exact Found.Owf240.len_xorAll l _ hA
  exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
    (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl hl)))))))))

theorem traj_gX (F : List Bool -> List Bool) (N t1 C K0 l : Nat) (w : List Bool) (j : Nat) (hj : j <= K0 + 1) :
    IsXst (iterL (gX F) j (xst N t1 (K0 + 1) 0 C K0 l (zs l) w)) /\
    (iterL (gX F) j (xst N t1 (K0 + 1) 0 C K0 l (zs l) w)).length <= bndX N t1 C K0 l w.length := by
  rw [it_gX]
  have hA : Found.Owf240.AllLen l (Found.Owf252.outs (Gc F N t1 C K0 l) 0 (lsFrom C K0 K0 0 j) w) :=
    Found.Owf253.allLen_outs _ l (fun _ s => Found.Owf11.Gk_len _ l s) _ 0 w
  have hl : (foldX (zs l) (Found.Owf252.outs (Gc F N t1 C K0 l) 0 (lsFrom C K0 K0 0 j) w)).length = l := by
    rw [Found.Owf270.foldX_zs l _ hA]
    exact Found.Owf240.len_xorAll l _ hA
  refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
    (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl hl)))))))))) ?_
  rw [len_xst, hl]
  unfold bndX
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (two_le (Found.Owf257.subR_le j K0))
    (Nat.add_le_add (two_le hj) (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_right (two_le (dpS_le _ w)) 0) _) _) _) _)) ) _) _

end Found.Owf277

#print axioms Found.Owf277.dpS_le
#print axioms Found.Owf277.len_xst
#print axioms Found.Owf277.two_le
#print axioms Found.Owf277.isX_it
#print axioms Found.Owf277.traj_gX
