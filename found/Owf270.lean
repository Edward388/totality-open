/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 270. found/Owf270 -- the XOR of a list as a running accumulator (T332L, P5e
  computability).

  foldX acc ys XORs the entries of ys into acc one at a time (the form a stage iteration computes).
  When acc and every entry have length L, foldX acc ys = xorAll L ys XOR acc (foldX_eq); from the
  zero string it is the XOR of the list (foldX_zs).
    * foldX, foldX_eq, foldX_zs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf269

namespace Found.Owf270

open Found.Owf19 (xorL len_xorL)
open Found.Owf20 (zs len_zs xorL_comm)
open Found.Owf146 (xorL_assoc xorL_zs_l xorL_zs_r)
open Found.Owf240 (xorAll AllLen len_xorAll)

def foldX : List Bool -> List (List Bool) -> List Bool
  | acc, [] => acc
  | acc, y :: ys => foldX (xorL y acc) ys

theorem foldX_eq (L : Nat) : forall (ys : List (List Bool)) (acc : List Bool), acc.length = L -> AllLen L ys ->
    foldX acc ys = xorL (xorAll L ys) acc
  | [], acc, h, _ => (xorL_zs_l L acc (Nat.le_of_eq h)).symm
  | y :: ys, acc, h, hy => by
    have h1 : (xorL y acc).length = L := (len_xorL y acc (hy.1.trans h.symm)).trans h
    show foldX (xorL y acc) ys = xorL (xorL y (xorAll L ys)) acc
    rw [foldX_eq L ys (xorL y acc) h1 hy.2, <- xorL_assoc, xorL_comm (xorAll L ys) y]

theorem foldX_zs (L : Nat) (ys : List (List Bool)) (hy : AllLen L ys) : foldX (zs L) ys = xorAll L ys := by
  rw [foldX_eq L ys (zs L) (len_zs L) hy]
  exact xorL_zs_r L _ (Nat.le_of_eq (len_xorAll L ys hy))

end Found.Owf270

#print axioms Found.Owf270.foldX_eq
#print axioms Found.Owf270.foldX_zs
