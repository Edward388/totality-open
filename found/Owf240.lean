/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 240. found/Owf240 -- XOR of a list of strings (T332L, P5d).

  xorAll L ys folds xorL over the list, starting from the zero string of length L.  Moving one
  entry y to the outside, xorAll L (pre ++ y :: post) = xorL (xorAll L (pre ++ post)) y, so the
  XOR of all candidates is the good candidate XORed with the XOR of the others (the B q of
  Owf237.xor_sec).  If every entry has length L, so does the XOR.
    * xorAll, AllLen, xorAll_pull, len_xorAll.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf238

namespace Found.Owf240

open Found.Owf19 (xorL len_xorL)
open Found.Owf20 (zs len_zs xorL_comm)
open Found.Owf146 (xorL_assoc)

/-- XOR of a list of strings, starting from zs L. -/
def xorAll (L : Nat) : List (List Bool) -> List Bool
  | [] => zs L
  | y :: ys => xorL y (xorAll L ys)

/-- Every entry has length L. -/
def AllLen (L : Nat) : List (List Bool) -> Prop
  | [] => True
  | y :: ys => y.length = L /\ AllLen L ys

/-- Pull one entry out of the XOR. -/
theorem xorAll_pull (L : Nat) (y : List Bool) :
    forall (pre post : List (List Bool)), xorAll L (pre ++ y :: post) = xorL (xorAll L (pre ++ post)) y
  | [], post => xorL_comm y (xorAll L post)
  | p :: pre, post => by
    show xorL p (xorAll L (pre ++ y :: post)) = xorL (xorL p (xorAll L (pre ++ post))) y
    rw [xorAll_pull L y pre post, xorL_assoc]

/-- The XOR of strings of length L has length L. -/
theorem len_xorAll (L : Nat) : forall ys : List (List Bool), AllLen L ys -> (xorAll L ys).length = L
  | [], _ => len_zs L
  | y :: ys, h => by
    have hr := len_xorAll L ys h.2
    show (xorL y (xorAll L ys)).length = L
    exact (len_xorL y _ (h.1.trans hr.symm)).trans hr

end Found.Owf240

#print axioms Found.Owf240.xorAll_pull
#print axioms Found.Owf240.len_xorAll
