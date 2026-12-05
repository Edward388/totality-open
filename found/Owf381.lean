/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 381. found/Owf381 -- sums over the guess field as sums over values
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 2).

  The hard-core part fixes the layer and lets the guess run over a window m <= k < K; the guess
  is valB g for the lgC n bits g, and every value below 2^L has exactly one string of length L:
    * rS: rS H M = sum_{v < M} H v; rS_add, rS_congr, rS_zero;
    * rS_dbl: sum_{v < M} (H (2v) + H (2v+1)) = sum_{v < 2M} H v;
    * sum_valB: sum_{g in allBits L} H (valB g) = rS H 2^L;
    * rS_window: the window indicator [m <= v < K] cuts rS H M (K <= M) to sum_{j < K - m} H (m + j).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf380

namespace Found.Owf381

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL sumL_app sumL_mapC)
open Found.Owf9 (sumL_add)
open Found.Owf10 (sumL_congr)
open Found.Owf99 (valB)

def rS (H : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | M + 1 => rS H M + H M

theorem rS_add (H : Nat -> Nat) (a : Nat) : forall b, rS H (a + b) = rS H a + rS (fun j => H (a + j)) b
  | 0 => rfl
  | b + 1 => by
    show rS H (a + b) + H (a + b) = rS H a + (rS (fun j => H (a + j)) b + H (a + b))
    rw [rS_add H a b, Nat.add_assoc]

theorem rS_congr (H H' : Nat -> Nat) : forall M, (forall j, j < M -> H j = H' j) -> rS H M = rS H' M
  | 0, _ => rfl
  | M + 1, h => by
    show rS H M + H M = rS H' M + H' M
    rw [rS_congr H H' M (fun j hj => h j (Nat.le_trans hj (Nat.le_succ M))), h M (Nat.lt_succ_self M)]

theorem rS_zero (H : Nat -> Nat) (M : Nat) (h : forall j, j < M -> H j = 0) : rS H M = 0 := by
  refine (rS_congr H (fun _ => 0) M h).trans ?_
  induction M with
  | zero => rfl
  | succ M ih => exact ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ M)))

theorem rS_dbl (H : Nat -> Nat) : forall M, rS (fun v => H (2 * v) + H (2 * v + 1)) M = rS H (M + M)
  | 0 => rfl
  | M + 1 => by
    show rS (fun v => H (2 * v) + H (2 * v + 1)) M + (H (2 * M) + H (2 * M + 1)) = rS H (M + 1 + (M + 1))
    rw [rS_dbl H M, Nat.two_mul, Nat.succ_add M (M + 1)]
    show rS H (M + M) + (H (M + M) + H (M + M + 1)) = rS H (M + M) + H (M + M) + H (M + M + 1)
    exact (Nat.add_assoc _ _ _).symm

theorem sum_valB (H : Nat -> Nat) : forall L, sumL (fun g => H (valB g)) (allBits L) = rS H (pow2 L)
  | 0 => rfl
  | L + 1 => by
    show sumL (fun g => H (valB g)) (Found.Pnp8.mapC false (allBits L) ++ Found.Pnp8.mapC true (allBits L)) =
      rS H (pow2 L + pow2 L)
    rw [sumL_app, sumL_mapC, sumL_mapC, <- sumL_add, <- rS_dbl, <- sum_valB (fun v => H (2 * v) + H (2 * v + 1)) L]
    refine sumL_congr _ _ (fun l => ?_) _
    show H (0 + 2 * valB l) + H (1 + 2 * valB l) = H (2 * valB l) + H (2 * valB l + 1)
    rw [Nat.zero_add, Nat.add_comm 1]

theorem ble_false (m v : Nat) (h : v < m) : Nat.ble m v = false := by
  cases e : Nat.ble m v with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (Found.Owf48.ble_t m v e)) (Nat.lt_irrefl v)

theorem rS_window (F : Nat -> Nat) (m K M : Nat) (hmK : m <= K) (hKM : K <= M) :
    rS (fun v => bv (Nat.ble m v && Nat.ble (v + 1) K) * F v) M = rS (fun j => F (m + j)) (K - m) := by
  have e1 := Found.Owf379.sub_ok m K hmK
  have e2 := Found.Owf379.sub_ok K M hKM
  have hM : M = m + ((K - m) + (M - K)) := by
    rw [<- Nat.add_assoc, e1, e2]
  let G : Nat -> Nat := fun v => bv (Nat.ble m v && Nat.ble (v + 1) K) * F v
  show rS G M = _
  rw [hM, rS_add G m, rS_add (fun j => G (m + j)) (K - m) (M - K)]
  have z1 : rS G m = 0 :=
    rS_zero _ m (fun j hj => by
      show bv (Nat.ble m j && Nat.ble (j + 1) K) * F j = 0
      rw [ble_false m j hj]
      exact Nat.zero_mul _)
  have z2 : rS (fun j => G (m + (K - m + j))) (M - K) = 0 :=
    rS_zero _ _ (fun j _ => by
      show bv (Nat.ble m (m + (K - m + j)) && Nat.ble (m + (K - m + j) + 1) K) * F (m + (K - m + j)) = 0
      rw [<- Nat.add_assoc, e1, ble_false (K + j + 1) K (Nat.lt_succ_of_le (Nat.le_add_right K j))]
      cases Nat.ble m (K + j) <;> exact Nat.zero_mul _)
  have hmid : rS (fun j => G (m + j)) (K - m) = rS (fun j => F (m + j)) (K - m) :=
    rS_congr _ _ _ (fun j hj => by
      show bv (Nat.ble m (m + j) && Nat.ble (m + j + 1) K) * F (m + j) = F (m + j)
      have h1 : Nat.ble m (m + j) = true := Nat.ble_eq_true_of_le (Nat.le_add_right m j)
      have h2 : Nat.ble (m + j + 1) K = true := Nat.ble_eq_true_of_le (by
        have := Nat.add_lt_add_left hj m
        rw [e1] at this
        exact this)
      rw [h1, h2]
      exact Nat.one_mul _)
  show rS G m + (rS (fun j => G (m + j)) (K - m) + rS (fun j => G (m + (K - m + j))) (M - K)) = _
  rw [z1, z2, hmid, Nat.zero_add, Nat.add_zero]

end Found.Owf381

#print axioms Found.Owf381.rS_add
#print axioms Found.Owf381.rS_congr
#print axioms Found.Owf381.rS_zero
#print axioms Found.Owf381.rS_dbl
#print axioms Found.Owf381.sum_valB
#print axioms Found.Owf381.ble_false
#print axioms Found.Owf381.rS_window
