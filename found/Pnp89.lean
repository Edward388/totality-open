/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 89. found/Pnp89 -- all pigeon maps as a finite list (proof complexity ladder,
  step 1: general resolution).

  To count the pigeons that a clause can "lose" without classical logic, the critical
  assignments are searched in a finite list. A pigeon map is a list of entries none or
  some j (j < n); allMaps n k lists all of length k. Proved:
    * nthO, the map of a list; opts_mem: every entry none / some j (j < n) is an option;
    * allMaps_complete: every list of length k with entries in range is in allMaps n k;
    * anyM_true, anyM_of: a Bool search through a list of maps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp88
import found.Pnp76

namespace Found.Pnp89

def nthO : List (Option Nat) -> Nat -> Option Nat
  | [], _ => none
  | o :: _, 0 => o
  | _ :: l, k + 1 => nthO l k

def someUp : Nat -> List (Option Nat)
  | 0 => []
  | j + 1 => some j :: someUp j

def opts (n : Nat) : List (Option Nat) := none :: someUp n

def consAll (o : Option Nat) : List (List (Option Nat)) -> List (List (Option Nat))
  | [] => []
  | l :: ls => (o :: l) :: consAll o ls

def bindO : List (Option Nat) -> List (List (Option Nat)) -> List (List (Option Nat))
  | [], _ => []
  | o :: os, ls => consAll o ls ++ bindO os ls

def allMaps (n : Nat) : Nat -> List (List (Option Nat))
  | 0 => [[]]
  | k + 1 => bindO (opts n) (allMaps n k)

def InO (o : Option Nat) : List (Option Nat) -> Prop
  | [] => False
  | p :: ps => o = p \/ InO o ps

def InM (l : List (Option Nat)) : List (List (Option Nat)) -> Prop
  | [] => False
  | m :: ms => l = m \/ InM l ms

def okE (n : Nat) : Option Nat -> Prop
  | none => True
  | some j => j < n

def allOk (n : Nat) : List (Option Nat) -> Prop
  | [] => True
  | o :: l => okE n o /\ allOk n l

theorem someUp_mem (j : Nat) : forall n, j < n -> InO (some j) (someUp n)
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h =>
    Or.elim (Nat.lt_or_ge j n) (fun h' => Or.inr (someUp_mem j n h'))
      (fun h' => Or.inl (congrArg some (Nat.le_antisymm (Nat.le_of_lt_succ h) h')))

theorem opts_mem (n : Nat) : forall o, okE n o -> InO o (opts n)
  | none, _ => Or.inl rfl
  | some j, h => Or.inr (someUp_mem j n h)

theorem InM_app_l (l : List (Option Nat)) (B : List (List (Option Nat))) : forall A, InM l A -> InM l (A ++ B)
  | [], h => False.elim h
  | _ :: A, h => Or.elim h (fun e => Or.inl e) (fun h' => Or.inr (InM_app_l l B A h'))

theorem InM_app_r (l : List (Option Nat)) (B : List (List (Option Nat))) : forall A, InM l B -> InM l (A ++ B)
  | [], h => h
  | _ :: A, h => Or.inr (InM_app_r l B A h)

theorem consAll_mem (o : Option Nat) (l : List (Option Nat)) : forall ls, InM l ls -> InM (o :: l) (consAll o ls)
  | [], h => False.elim h
  | _ :: ms, h => Or.elim h (fun e => Or.inl (congrArg (fun t => o :: t) e)) (fun h' => Or.inr (consAll_mem o l ms h'))

theorem bindO_mem (o : Option Nat) (l : List (Option Nat)) (ls : List (List (Option Nat))) (hl : InM l ls) :
    forall os, InO o os -> InM (o :: l) (bindO os ls)
  | [], h => False.elim h
  | p :: os, h =>
    Or.elim h (fun e => by rw [e]; exact InM_app_l _ _ _ (consAll_mem p l ls hl))
      (fun h' => InM_app_r _ _ _ (bindO_mem o l ls hl os h'))

theorem allMaps_complete (n : Nat) : forall l : List (Option Nat), allOk n l -> InM l (allMaps n l.length)
  | [], _ => Or.inl rfl
  | o :: l, h => bindO_mem o l _ (allMaps_complete n l h.2) (opts n) (opts_mem n o h.1)

def anyM (g : List (Option Nat) -> Bool) : List (List (Option Nat)) -> Bool
  | [] => false
  | l :: ls => g l || anyM g ls

theorem anyM_true (g : List (Option Nat) -> Bool) : forall ls, anyM g ls = true ->
    Exists fun l => InM l ls /\ g l = true
  | [], h => Bool.noConfusion h
  | l :: ls, h =>
    Or.elim (Found.Pnp76.or_true_cases _ _ h) (fun h1 => Exists.intro l (And.intro (Or.inl rfl) h1))
      (fun h2 => match anyM_true g ls h2 with
        | Exists.intro m hm => Exists.intro m (And.intro (Or.inr hm.1) hm.2))

theorem anyM_of (g : List (Option Nat) -> Bool) (l : List (Option Nat)) (hg : g l = true) :
    forall ls, InM l ls -> anyM g ls = true
  | [], h => False.elim h
  | m :: ms, h =>
    Or.elim h (fun e => Found.Pnp76.or_true_l _ _ (by rw [e.symm]; exact hg))
      (fun h' => Found.Pnp76.or_true_r _ _ (anyM_of g l hg ms h'))

end Found.Pnp89

#print axioms Found.Pnp89.someUp_mem
#print axioms Found.Pnp89.opts_mem
#print axioms Found.Pnp89.InM_app_l
#print axioms Found.Pnp89.InM_app_r
#print axioms Found.Pnp89.consAll_mem
#print axioms Found.Pnp89.bindO_mem
#print axioms Found.Pnp89.allMaps_complete
#print axioms Found.Pnp89.anyM_true
#print axioms Found.Pnp89.anyM_of
