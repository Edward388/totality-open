/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 261. found/Owf261 -- the side conditions of Owf256 as polynomials (T332L, P5e).

  With output length l <= pe lP N (lP = sP + 1), slack F = pe e0 N + 2 and t + 1 = pL N * pG N:
    * side_e: 2 (l F + 2)(t + 1) <= pe (eP e0) N + 2;
    * side_K: 10 (l F + 2) <= 2^N for all large N (Owf17.eventually_pow2);
    * side_P, side_S: every candidate i <= K0 + 1 has |pAt i| + l <= pe LP N and
      slen i + 1 <= pe LP N.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf260

namespace Found.Owf261

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Owf211 (pG pL)
open Found.Owf255 (slen)
open Found.Owf256 (K0 Cc pAt)
open Found.Owf260 (pLP pGP kP cP sP K0_eq Cc_le)

def lP (cf : PE) : PE := .add (sP cf) (.c 1)
def eP (cf e0 : PE) : PE := .mul (.mul (.c 2) (.add (.mul (lP cf) (.add e0 (.c 2))) (.c 2))) (.mul pLP pGP)
def tenP (cf e0 : PE) : PE := .mul (.c 10) (.add (.mul (lP cf) (.add e0 (.c 2))) (.c 2))
def aP (cf : PE) : PE :=
  .add (.mul (.c 2) (.add (.add (.add (.add (.add .x (.mul pLP pGP)) (.add kP (.c 1))) (.add kP (.c 1)))
    (.mul (.add kP (.c 1)) (cP cf))) kP)) (.c 12)
def bP (cf : PE) : PE := .add (.mul (.add kP (.c 1)) (cP cf)) (.add kP (.mul (.add kP (.c 1)) kP))
def LP (cf : PE) : PE := .add (.add (aP cf) (lP cf)) (.add (bP cf) (.c 1))

theorem side_e (cf e0 : PE) (N t l : Nat) (hl : l <= pe (lP cf) N) (ht : t + 1 = pL N * pG N) :
    2 * (l * (pe e0 N + 2) + 2) * (t + 1) <= pe (eP cf e0) N + 2 := by
  rw [ht]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 2))) (Nat.le_add_right _ 2)

theorem side_K (cf e0 : PE) : Exists fun n0 => forall N l, n0 <= N -> l <= pe (lP cf) N ->
    10 * (l * (pe e0 N + 2) + 2) <= pow2 N := by
  have ⟨n0, h0⟩ := Found.Owf17.eventually_pow2 (tenP cf e0)
  exact Exists.intro n0 (fun N l hN hl => Nat.le_trans (Nat.mul_le_mul_left 10
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 2)) (h0 N hN))

theorem side_P (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (N t l i : Nat) (ht : t + 1 = pL N * pG N)
    (hl : l <= pe (lP cf) N) (hi : i <= K0 N t + 1) :
    (pAt f N t i).length + l <= pe (LP cf) N := by
  have h := Found.Owf257.pAt_le f N t i hi
  rw [K0_eq N t ht, ht] at h
  have hC := Cc_le f Lf hlf cf hLf N t ht
  have h2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left (pe kP N + 1) hC) (N + pL N * pG N + (pe kP N + 1) + (pe kP N + 1)))
    (pe kP N))) 12
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans h h2) hl) (Nat.le_add_right _ _)

theorem side_S (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (N t i : Nat) (ht : t + 1 = pL N * pG N)
    (hi : i <= K0 N t + 1) :
    slen (Cc f N t) (K0 N t) (K0 N t) i + 1 <= pe (LP cf) N := by
  have h := Found.Owf257.slen_le (Cc f N t) (K0 N t) (K0 N t) i hi
  have hC := Cc_le f Lf hlf cf hLf N t ht
  rw [K0_eq N t ht] at h ⊢
  have h2 := Nat.add_le_add_right (Nat.mul_le_mul_left (pe kP N + 1) hC) (pe kP N + (pe kP N + 1) * pe kP N)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h h2) 1) (Nat.le_add_left _ _)

end Found.Owf261

#print axioms Found.Owf261.side_e
#print axioms Found.Owf261.side_K
#print axioms Found.Owf261.side_P
#print axioms Found.Owf261.side_S
