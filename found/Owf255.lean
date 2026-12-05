/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 255. found/Owf255 -- the list of all candidates without subtraction (T332L, P5d).

  Candidate i (0 <= i <= K + 1) has m2 = i and m1 = m1Of K i, where m1Of is K + 1 - i written by
  structural recursion (m1Of_add: m1Of K i + i = K + 1).  Its seed length is
  slen C K0 K i = m1Of K i * C + (K0 + i * K0); lsFrom lists the seed lengths of candidates
  i, i+1, ..., and splits at any position (lsFrom_split, len_lsFrom).
    * m1Of, m1Of_add, slen, lsFrom, len_lsFrom, lsFrom_split.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf254

namespace Found.Owf255

/-- K + 1 - i, by structural recursion. -/
def subR : Nat -> Nat -> Nat
  | 0, K => K + 1
  | _ + 1, 0 => 0
  | i + 1, K + 1 => subR i K

def m1Of (K i : Nat) : Nat := subR i K

theorem subR_add : forall (i K : Nat), i <= K + 1 -> subR i K + i = K + 1
  | 0, _, _ => rfl
  | 0 + 1, 0, _ => rfl
  | j + 1 + 1, 0, h => by
    have h' : j + 1 <= 0 := Nat.le_of_succ_le_succ h
    cases h'
  | i + 1, K + 1, h => congrArg Nat.succ (subR_add i K (Nat.le_of_succ_le_succ h))

theorem m1Of_add (K i : Nat) (h : i <= K + 1) : m1Of K i + i = K + 1 := subR_add i K h

def slen (C K0 K i : Nat) : Nat := m1Of K i * C + (K0 + i * K0)

def lsFrom (C K0 K : Nat) : Nat -> Nat -> List Nat
  | _, 0 => []
  | i, c + 1 => slen C K0 K i :: lsFrom C K0 K (i + 1) c

theorem len_lsFrom (C K0 K : Nat) : forall (c i : Nat), (lsFrom C K0 K i c).length = c
  | 0, _ => rfl
  | c + 1, i => congrArg Nat.succ (len_lsFrom C K0 K c (i + 1))

theorem add_succ_r (i a : Nat) : i + 1 + a = i + (a + 1) := by
  lib_nat

theorem lsFrom_split (C K0 K c : Nat) : forall (a i : Nat),
    lsFrom C K0 K i (a + (c + 1)) = lsFrom C K0 K i a ++ slen C K0 K (i + a) :: lsFrom C K0 K (i + a + 1) c
  | 0, i => by
    have h := congrArg (lsFrom C K0 K i) (Nat.zero_add (c + 1))
    exact h
  | a + 1, i => by
    have e : a + 1 + (c + 1) = (a + (c + 1)) + 1 := by lib_nat
    rw [e]
    show slen C K0 K i :: lsFrom C K0 K (i + 1) (a + (c + 1)) =
      slen C K0 K i :: (lsFrom C K0 K (i + 1) a ++ slen C K0 K (i + (a + 1)) :: lsFrom C K0 K (i + (a + 1) + 1) c)
    have h := lsFrom_split C K0 K c a (i + 1)
    have h2 := add_succ_r i a
    rw [h2] at h
    exact congrArg (List.cons (slen C K0 K i)) h

end Found.Owf255

#print axioms Found.Owf255.subR_add
#print axioms Found.Owf255.m1Of_add
#print axioms Found.Owf255.len_lsFrom
#print axioms Found.Owf255.add_succ_r
#print axioms Found.Owf255.lsFrom_split
