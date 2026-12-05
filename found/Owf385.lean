/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 385. found/Owf385 -- sums over the advice tail and over the steps
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 6).

  The distinguisher of step j uses the first i_j bits of a common advice tail U of i_j + (j + 1)
  bits; summing the hard-core inequality over all U weights step j by 2^(j+1):
    * tk_sum: sum_{U in allBits (i + t)} F (tk i U) = 2^t sum_{u in allBits i} F u;
    * sum_rS: a list sum of step sums is the step sum of list sums;
    * rS_mulL, rS_sN: rS (2^j f j) = sN f; rS_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf384

namespace Found.Owf385

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_add)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk)
open Found.Owf44 (tk_app')
open Found.Owf372 (sN)
open Found.Owf381 (rS)

theorem tk_sum (F : List Bool -> Nat) (i t : Nat) :
    sumL (fun U => F (tk i U)) (allBits (i + t)) = pow2 t * sumL F (allBits i) := by
  rw [Found.Owf21.sumL_split, <- sumL_mulL]
  refine sumL_congr_mem _ _ _ (fun u hu => ?_)
  have hl := allBits_len _ u hu
  refine Eq.trans (sumL_congr_mem _ (fun _ => F u) _ (fun v _ => by
    show F (tk i (u ++ v)) = F u
    rw [tk_app' i u v hl])) ?_
  rw [Found.Owf380.const_sum, Nat.mul_comm]

theorem sum_rS (G : List Bool -> Nat -> Nat) (A : List (List Bool)) : forall M,
    sumL (fun U => rS (G U) M) A = rS (fun j => sumL (fun U => G U j) A) M
  | 0 => Found.Owf370.sum0 A
  | M + 1 => by
    show sumL (fun U => rS (G U) M + G U M) A = rS (fun j => sumL (fun U => G U j) A) M + sumL (fun U => G U M) A
    rw [sumL_add, sum_rS G A M]

theorem rS_mulL (c : Nat) (f : Nat -> Nat) : forall M, rS (fun j => c * f j) M = c * rS f M
  | 0 => (Nat.mul_zero c).symm
  | M + 1 => by
    show rS (fun j => c * f j) M + c * f M = c * (rS f M + f M)
    rw [rS_mulL c f M, Nat.mul_add]

theorem rS_sN (f : Nat -> Nat) : forall M, rS (fun j => pow2 j * f j) M = sN f M
  | 0 => rfl
  | M + 1 => by
    show rS (fun j => pow2 j * f j) M + pow2 M * f M = sN f M + pow2 M * f M
    rw [rS_sN f M]

theorem rS_le (f g : Nat -> Nat) : forall M, (forall j, j < M -> f j <= g j) -> rS f M <= rS g M
  | 0, _ => Nat.le_refl 0
  | M + 1, h => Nat.add_le_add (rS_le f g M (fun j hj => h j (Nat.le_trans hj (Nat.le_succ M))))
      (h M (Nat.lt_succ_self M))

end Found.Owf385

#print axioms Found.Owf385.tk_sum
#print axioms Found.Owf385.sum_rS
#print axioms Found.Owf385.rS_mulL
#print axioms Found.Owf385.rS_sN
#print axioms Found.Owf385.rS_le
