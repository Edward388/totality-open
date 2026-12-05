/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 211. found/Owf211 -- polynomial parameters for the good candidate (T332L, the
  general generator, P5a 1).

  For the block input length N take j = ee = N, Lr = 1, R = L G and
      Dl = 4 (N + 2),  B = (4 N + 1) Dl,  G = 3 B N + 3,  d = 6 B G,  L = 18 B B G.
  Then every arithmetic condition of Owf210.cand_goodL holds:
      2 L G <= d d,  L G <= 1 * (L G),
      (2 ((N + N)(G d + N L)) + 1 + 4 N + 3 + G d + N L) Dl <= L G
  (the left side is B (G d + N L) + (4 N + 4) Dl = 36 B^3 N G + 18 B^2 G + (4 N + 4) Dl, the right
  side 54 B^3 N G + 54 B^2 G).
    * pDl, pB, pG, pd, pL: the parameters;
    * sub1: X - 1 + 1 = X for 1 <= X;
    * one_le_B, one_le_G, one_le_d, one_le_LG, dd_ok, main_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf210

namespace Found.Owf211

def pDl (N : Nat) : Nat := 4 * (N + 2)
def pB (N : Nat) : Nat := (4 * N + 1) * pDl N
def pG (N : Nat) : Nat := 3 * pB N * N + 3
def pd (N : Nat) : Nat := 6 * pB N * pG N
def pL (N : Nat) : Nat := 18 * (pB N * pB N) * pG N

theorem sub1 : forall X : Nat, 1 <= X -> X - 1 + 1 = X
  | 0, h => nomatch h
  | _ + 1, _ => rfl

theorem one_le_mul {a b : Nat} (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul ha hb)

theorem one_le_B (N : Nat) : 1 <= pB N :=
  one_le_mul (Nat.le_add_left 1 _) (one_le_mul (Nat.le_add_left 1 3) (Nat.le_add_left 1 (N + 1)))

theorem one_le_G (N : Nat) : 1 <= pG N := Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_left 3 _)

theorem one_le_d (N : Nat) : 1 <= pd N :=
  one_le_mul (one_le_mul (Nat.le_add_left 1 5) (one_le_B N)) (one_le_G N)

theorem one_le_L (N : Nat) : 1 <= pL N :=
  one_le_mul (one_le_mul (Nat.le_add_left 1 17) (one_le_mul (one_le_B N) (one_le_B N))) (one_le_G N)

theorem one_le_LG (N : Nat) : 1 <= pL N * pG N := one_le_mul (one_le_L N) (one_le_G N)

theorem dd_ok (N : Nat) : 2 * pL N * pG N <= pd N * pd N := by
  refine Nat.le_of_eq ?_
  show 2 * (18 * (pB N * pB N) * pG N) * pG N = 6 * pB N * pG N * (6 * pB N * pG N)
  generalize pB N = B
  generalize pG N = G
  lib_nat

/-- The final identity with B, N, G atoms (G = 3 B N + 3 used once on each side). -/
theorem fin_id (B N G : Nat) :
    B * ((3 * B * N + 3) * (6 * B * G) + N * (18 * (B * B) * G)) + 36 * B * B * G + 18 * B * B * B * N * G =
      18 * (B * B) * G * (3 * B * N + 3) := by
  lib_nat

set_option maxHeartbeats 0 in
theorem main_ok (N : Nat) :
    (2 * ((N + N) * (pG N * pd N + N * pL N)) + 1 + 4 * N + 3 + pG N * pd N + N * pL N) * pDl N <=
      pL N * pG N := by
  have hB1 := one_le_B N
  have hG1 := one_le_G N
  have e1 : (2 * ((N + N) * (pG N * pd N + N * pL N)) + 1 + 4 * N + 3 + pG N * pd N + N * pL N) * pDl N =
      pB N * (pG N * pd N + N * pL N) + (4 * N + 4) * pDl N := by
    show _ = (4 * N + 1) * pDl N * (pG N * pd N + N * pL N) + (4 * N + 4) * pDl N
    generalize pG N * pd N = Y
    generalize N * pL N = Z
    generalize pDl N = Dl
    lib_nat
  have h1 : (4 * N + 4) * pDl N <= 36 * pB N * pB N * pG N := by
    have a : (4 * N + 4) * pDl N <= 4 * pB N := by
      show (4 * N + 4) * pDl N <= 4 * ((4 * N + 1) * pDl N)
      rw [← Found.Owf10.mul_assoc' 4 (4 * N + 1) (pDl N)]
      exact Nat.mul_le_mul_right _ (Nat.le.intro (k := 12 * N) (by lib_nat))
    refine Nat.le_trans a (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) ?_)
    refine Nat.mul_le_mul ?_ hG1
    refine Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul ?_ hB1)
    exact Nat.mul_le_mul_right _ (Nat.le_add_right 4 32)
  rw [e1]
  refine Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le.intro (k := 18 * pB N * pB N * pB N * N * pG N) ?_)
  show pB N * (pG N * (6 * pB N * pG N) + N * (18 * (pB N * pB N) * pG N)) + 36 * pB N * pB N * pG N +
      18 * pB N * pB N * pB N * N * pG N = 18 * (pB N * pB N) * pG N * pG N
  exact fin_id (pB N) N (pG N)

end Found.Owf211

#print axioms Found.Owf211.sub1
#print axioms Found.Owf211.one_le_mul
#print axioms Found.Owf211.one_le_B
#print axioms Found.Owf211.one_le_G
#print axioms Found.Owf211.one_le_d
#print axioms Found.Owf211.one_le_L
#print axioms Found.Owf211.one_le_LG
#print axioms Found.Owf211.dd_ok
#print axioms Found.Owf211.fin_id
#print axioms Found.Owf211.main_ok
