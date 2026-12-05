/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 266. found/Owf266 -- the seed-length function of the combined generator
  (T332L, P5e padding).

  lenF f n = S(Nb n) is the seed length of the combined generator at index n.  It is at least n
  (lenF_ge), and the next one is bounded polynomially in Nb n: Nb (n+1) <= pe nbU n (nb_succ),
  so lenF f (n+1) <= pe (uP cf) (Nb n) (lenF_succ).
    * nbU, uP, lenF, nb_succ, lenF_ge, lenF_succ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf265

namespace Found.Owf266

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Owf214 (Nb nb_ge lgC_le)
open Found.Owf252 (sumN)
open Found.Owf256 (lsAll K0)
open Found.Owf260 (sP)
open Found.Owf262 (tOf tOf_eq)

def nbU : PE := .add (.add (.add .x (.c 1)) (.mul (.add .x (.c 2)) (.add .x (.c 1)))) (.add .x (.c 3))

def uP (cf : PE) : PE := comp (sP cf) nbU

def lenF (f : List Bool -> List Bool) (n : Nat) : Nat := sumN (lsAll f (Nb n) (tOf (Nb n)))

theorem nb_succ (n : Nat) : Nb (n + 1) <= pe nbU n :=
  Nat.add_le_add_left (lgC_le (n + 1)) _

theorem lenF_ge (f : List Bool -> List Bool) (n : Nat) : n <= lenF f n := by
  have h1 : Nb n <= K0 (Nb n) (tOf (Nb n)) := by
    show Nb n <= (Nb n + Nb n) + Found.Owf83.bl (Nb n + Nb n) (tOf (Nb n))
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine Nat.le_trans (nb_ge n) (Nat.le_trans h1 (Nat.le_trans ?_ (Found.Owf259.S_ge f _ _)))
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem lenF_succ (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) (n : Nat) :
    lenF f (n + 1) <= pe (uP cf) (Nb n) := by
  refine Nat.le_trans (Found.Owf260.S_poly f Lf hlf cf hLf (Nb (n + 1)) (tOf (Nb (n + 1))) (tOf_eq _)) ?_
  rw [uP, pe_comp]
  exact pe_mono _ _ (Nat.le_trans (nb_succ n) (pe_mono _ _ (nb_ge n) nbU)) (sP cf)

end Found.Owf266

#print axioms Found.Owf266.nb_succ
#print axioms Found.Owf266.lenF_ge
#print axioms Found.Owf266.lenF_succ
