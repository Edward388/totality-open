/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 260. found/Owf260 -- a polynomial bound for the total seed length (T332L, P5e).

  The parameter polynomials pDl, pB, pG, pL of Owf211 are PE values (pLP, pGP).  With
  t + 1 = pL N * pG N: K0 N t = pe kP N exactly (K0_eq), C <= pe cP N (Cc_le, from the FG length
  bound of Owf152 at the all-zero input), and the total seed length S of Owf256 is at most
  pe (sP cf) N (S_poly).
    * pDlP, pBP, pGP, pLP, kP, cP, sP, pLG_eq, K0_eq, LFG_le, Cc_le, S_poly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf259

namespace Found.Owf260

open Found.Pnp3 (PE pe)
open Found.Owf20 (zs len_zs)
open Found.Owf110 (kfG kfG_le)
open Found.Owf111 (LFG)
open Found.Owf123 (lgC)
open Found.Owf152 (cFG FG_bound)
open Found.Owf211 (pDl pB pG pL)
open Found.Owf252 (sumN)
open Found.Owf256 (K0 Cc lsAll bl_mul)

def pDlP : PE := .mul (.c 4) (.add .x (.c 2))
def pBP : PE := .mul (.add (.mul (.c 4) .x) (.c 1)) pDlP
def pGP : PE := .add (.mul (.mul (.c 3) pBP) .x) (.c 3)
def pLP : PE := .mul (.mul (.c 18) (.mul pBP pBP)) pGP

def kP : PE := .mul (.mul pLP pGP) (.add .x .x)
def cP (cf : PE) : PE := .mul (.mul pLP pGP) (.add (cFG cf) (.add .x (.c 1)))
def sP (cf : PE) : PE :=
  .mul (.add kP (.c 2)) (.add (.mul (.add kP (.c 1)) (cP cf)) (.add kP (.mul (.add kP (.c 1)) kP)))

theorem pLG_eq (N : Nat) : pe (.mul pLP pGP) N = pL N * pG N := rfl

theorem K0_eq (N t : Nat) (ht : t + 1 = pL N * pG N) : K0 N t = pe kP N := by
  show Found.Owf83.bl (N + N) (t + 1) = pL N * pG N * (N + N)
  exact (bl_mul (N + N) (t + 1)).trans (congrArg (fun x => x * (N + N)) ht)

theorem LFG_le (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (N : Nat) : LFG (kfG lgC) f N <= pe (cFG cf) N := by
  have h := FG_bound f Lf hlf cf hLf (kfG lgC) (kfG_le lgC) (zs N)
  rw [len_zs] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem Cc_le (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (N t : Nat) (ht : t + 1 = pL N * pG N) :
    Cc f N t <= pe (cP cf) N := by
  show (t + 1) * (LFG (kfG lgC) f N + (N + 1)) <= pL N * pG N * (pe (cFG cf) N + (N + 1))
  rw [ht]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (LFG_le f Lf hlf cf hLf N) _)

theorem S_poly (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (N t : Nat) (ht : t + 1 = pL N * pG N) :
    sumN (lsAll f N t) <= pe (sP cf) N := by
  refine Nat.le_trans (Found.Owf259.S_le f N t) ?_
  rw [K0_eq N t ht]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Cc_le f Lf hlf cf hLf N t ht)) _)

end Found.Owf260

#print axioms Found.Owf260.pLG_eq
#print axioms Found.Owf260.K0_eq
#print axioms Found.Owf260.LFG_le
#print axioms Found.Owf260.Cc_le
#print axioms Found.Owf260.S_poly
