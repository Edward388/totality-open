/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 83. found/Owf83 -- the exponential Markov bound over t independent blocks (the
  counting core of Chernoff bounds, needed to flatten entropy in the general one-way function to
  generator construction):
      #{w = w_1 ... w_t : T <= g(w_1) + ... + g(w_t)} * a^T <= (sum_u a^(g u))^t     (a >= 1),
  with w ranging over all strings of length bl N t = N + ... + N (t blocks of N bits).

    * bl, bsum, bprod: block length, block sum and block product;
    * len_bl: bl N t = t * N;
    * prod_sum: the sum over all w of the block product is the t-th power of the one-block sum;
    * pow_bsum: a^(block sum) = block product of a^g;
    * pow_le_exp: a >= 1 and i <= j give a^i <= a^j;
    * markov_exp: the bound above; markov_low: the lower tail, through g' with g + g' = B.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf82

namespace Found.Owf83

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf21 (sumL_split)
open Found.Owf33 (sumL_mulL)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf12 (pow_add')

def bl (N : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 => N + bl N t

def bsum (N : Nat) (g : List Bool -> Nat) : Nat -> List Bool -> Nat
  | 0, _ => 0
  | t + 1, w => g (tk N w) + bsum N g t (dp N w)

def bprod (N : Nat) (g : List Bool -> Nat) : Nat -> List Bool -> Nat
  | 0, _ => 1
  | t + 1, w => g (tk N w) * bprod N g t (dp N w)

theorem len_bl (N : Nat) : forall t, bl N t = t * N
  | 0 => (Nat.zero_mul N).symm
  | t + 1 => by
    show N + bl N t = (t + 1) * N
    rw [len_bl N t, Found.Owf3.add_mul', Nat.one_mul, Nat.add_comm]

theorem prod_sum (N : Nat) (g : List Bool -> Nat) : forall t,
    sumL (bprod N g t) (allBits (bl N t)) = sumL g (allBits N) ^ t
  | 0 => rfl
  | t + 1 => by
    show sumL (bprod N g (t + 1)) (allBits (N + bl N t)) = sumL g (allBits N) ^ t * sumL g (allBits N)
    rw [sumL_split (bl N t) N]
    have e : forall r, InL r (allBits N) ->
        sumL (fun s => bprod N g (t + 1) (r ++ s)) (allBits (bl N t)) = g r * sumL (bprod N g t) (allBits (bl N t)) := by
      intro r hr
      have hl := allBits_len N r hr
      rw [← sumL_mulL]
      refine sumL_congr _ _ (fun s => ?_) _
      show g (tk N (r ++ s)) * bprod N g t (dp N (r ++ s)) = g r * bprod N g t s
      rw [tk_app' N r s hl, dp_app' N r s hl]
    rw [sumL_congr_mem _ _ _ e, sumL_mulR, prod_sum N g t, Nat.mul_comm]

theorem pow_bsum (a N : Nat) (g : List Bool -> Nat) : forall t w,
    a ^ bsum N g t w = bprod N (fun u => a ^ g u) t w
  | 0, _ => rfl
  | t + 1, w => by
    show a ^ (g (tk N w) + bsum N g t (dp N w)) = a ^ g (tk N w) * bprod N (fun u => a ^ g u) t (dp N w)
    rw [pow_add', pow_bsum a N g t (dp N w)]

theorem pow_le_exp (a : Nat) (ha : 1 <= a) (i : Nat) : forall j, i <= j -> a ^ i <= a ^ j
  | 0, h => by cases h; exact Nat.le_refl _
  | j + 1, h => by
    cases Nat.lt_or_ge j i with
    | inl hl =>
      have hij : i = j + 1 := Nat.le_antisymm h hl
      rw [hij]
      exact Nat.le_refl _
    | inr hg =>
      show a ^ i <= a ^ j * a
      exact Nat.le_trans (pow_le_exp a ha i j hg) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ ha))

theorem ble_le : forall (a b : Nat), Nat.ble a b = true -> a <= b := Found.Owf48.ble_t

/-- The exponential Markov bound over t blocks. -/
theorem markov_exp (a N T t : Nat) (ha : 1 <= a) (g : List Bool -> Nat) :
    count (fun w => Nat.ble T (bsum N g t w)) (allBits (bl N t)) * a ^ T <=
      sumL (fun u => a ^ g u) (allBits N) ^ t := by
  rw [← prod_sum N (fun u => a ^ g u) t, ← sumL_bv, ← sumL_mulR]
  refine sumL_mono _ _ _ (fun w _ => ?_)
  rw [← pow_bsum a N g t w]
  cases e : Nat.ble T (bsum N g t w) with
  | false =>
    show 0 * a ^ T <= _
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | true =>
    show 1 * a ^ T <= _
    rw [Nat.one_mul]
    exact pow_le_exp a ha T _ (ble_le _ _ e)

theorem bsum_add (N : Nat) (g h : List Bool -> Nat) : forall t w,
    bsum N g t w + bsum N h t w = bsum N (fun u => g u + h u) t w
  | 0, _ => rfl
  | t + 1, w => by
    show g (tk N w) + bsum N g t (dp N w) + (h (tk N w) + bsum N h t (dp N w)) =
      g (tk N w) + h (tk N w) + bsum N (fun u => g u + h u) t (dp N w)
    rw [← bsum_add N g h t (dp N w)]
    generalize g (tk N w) = A
    generalize h (tk N w) = C
    generalize bsum N g t (dp N w) = D
    generalize bsum N h t (dp N w) = E
    lib_nat

theorem bsum_const (N B : Nat) : forall t w, bsum N (fun _ => B) t w = t * B
  | 0, _ => (Nat.zero_mul B).symm
  | t + 1, w => by
    show B + bsum N (fun _ => B) t (dp N w) = (t + 1) * B
    rw [bsum_const N B t (dp N w), Found.Owf3.add_mul', Nat.one_mul, Nat.add_comm]

theorem bsum_congr (N : Nat) (g h : List Bool -> Nat) (hgh : forall u, g u = h u) :
    forall t w, bsum N g t w = bsum N h t w
  | 0, _ => rfl
  | t + 1, w => by
    show g (tk N w) + bsum N g t (dp N w) = h (tk N w) + bsum N h t (dp N w)
    rw [hgh, bsum_congr N g h hgh t (dp N w)]

theorem ble_of_le : forall (a b : Nat), a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

/-- The lower tail: with g + g' = B on every block, few block sequences have a small g-sum. -/
theorem markov_low (a N T t B : Nat) (ha : 1 <= a) (g g' : List Bool -> Nat) (hB : forall u, g u + g' u = B) :
    count (fun w => Nat.ble (bsum N g t w + T) (t * B)) (allBits (bl N t)) * a ^ T <=
      sumL (fun u => a ^ g' u) (allBits N) ^ t := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (markov_exp a N T t ha g')
  rw [← sumL_bv, ← sumL_bv]
  refine sumL_mono _ _ _ (fun w _ => ?_)
  have hs : bsum N g t w + bsum N g' t w = t * B := by
    rw [bsum_add, bsum_congr N (fun u => g u + g' u) (fun _ => B) hB t w, bsum_const]
  cases e : Nat.ble (bsum N g t w + T) (t * B) with
  | false => exact Nat.zero_le _
  | true =>
    have h1 := ble_le _ _ e
    rw [← hs] at h1
    have h2 : T <= bsum N g' t w := Found.Owf3.add_cancel_le _ _ _ h1
    show 1 <= bv (Nat.ble T (bsum N g' t w))
    rw [ble_of_le T _ h2]
    exact Nat.le_refl 1

end Found.Owf83

#print axioms Found.Owf83.len_bl
#print axioms Found.Owf83.prod_sum
#print axioms Found.Owf83.pow_bsum
#print axioms Found.Owf83.pow_le_exp
#print axioms Found.Owf83.markov_exp
#print axioms Found.Owf83.bsum_add
#print axioms Found.Owf83.bsum_const
#print axioms Found.Owf83.bsum_congr
#print axioms Found.Owf83.ble_of_le
#print axioms Found.Owf83.markov_low
