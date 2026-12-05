/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 271. found/Owf271 -- one more candidate at the end (T332L, P5e computability).

  For the stage iteration over the candidates: dpS ls w drops the blocks of the lengths ls; the
  outputs of ls ++ [n] are those of ls followed by the candidate at position |ls| on the next block
  (outs_snoc); the running XOR takes one more entry (foldX_snoc); and the list of candidate seed
  lengths grows by one (lsFrom_snoc).
    * dpS, outs_snoc, foldX_snoc, lsFrom_snoc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf270

namespace Found.Owf271

open Found.Owf19 (xorL)
open Found.Owf37 (tk dp)
open Found.Owf252 (outs)
open Found.Owf255 (slen lsFrom lsFrom_split)
open Found.Owf270 (foldX)

def dpS : List Nat -> List Bool -> List Bool
  | [], w => w
  | n :: ls, w => dpS ls (dp n w)

theorem outs_snoc (Gi : Nat -> List Bool -> List Bool) (n : Nat) :
    forall (ls : List Nat) (i : Nat) (w : List Bool),
      outs Gi i (ls ++ [n]) w = outs Gi i ls w ++ [Gi (i + ls.length) (tk n (dpS ls w))]
  | [], _, _ => rfl
  | n0 :: ls, i, w => by
    show Gi i (tk n0 w) :: outs Gi (i + 1) (ls ++ [n]) (dp n0 w) =
      Gi i (tk n0 w) :: (outs Gi (i + 1) ls (dp n0 w) ++ [Gi (i + (ls.length + 1)) (tk n (dpS ls (dp n0 w)))])
    rw [outs_snoc Gi n ls (i + 1) (dp n0 w), Found.Owf255.add_succ_r]

theorem foldX_snoc (y : List Bool) : forall (ys : List (List Bool)) (acc : List Bool),
    foldX acc (ys ++ [y]) = xorL y (foldX acc ys)
  | [], _ => rfl
  | z :: ys, acc => foldX_snoc y ys (xorL z acc)

theorem lsFrom_snoc (C K0 K j : Nat) : lsFrom C K0 K 0 (j + 1) = lsFrom C K0 K 0 j ++ [slen C K0 K j] := by
  have e := lsFrom_split C K0 K 0 j 0
  rw [Nat.zero_add j, Nat.zero_add 1] at e
  exact e

end Found.Owf271

#print axioms Found.Owf271.outs_snoc
#print axioms Found.Owf271.foldX_snoc
#print axioms Found.Owf271.lsFrom_snoc
