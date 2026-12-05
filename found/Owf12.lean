/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 12. found/Owf12 -- exponent tools for the advice union bound of Yao's
  amplification: Bernoulli's inequality and ((K - 1) / K)^K <= 1/2 in natural numbers.

    * pow_add', pow_mul', mul_pow', pow_le_base: the laws of powers used;
    * bern: a^(K+1) + (K+1) a^K <= (a+1)^(K+1);
    * half_pow: 2 a^(a+1) <= (a+1)^(a+1);
    * miss_pow: a^((a+1) j) 2^j <= (a+1)^((a+1) j), so with K = a + 1 trials per round and j
      rounds, a fixed good point is missed by at most a 2^(-j) fraction of the trial lists.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf11

namespace Found.Owf12

open Found.Owf3 (add_mul')
open Found.Owf10 (mul_assoc' mul_comm')

theorem pow_add' (a m : Nat) : forall n, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pow_add' a m n, mul_assoc']

theorem pow_mul' (a m : Nat) : forall n, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 => by
    show a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [pow_add', pow_mul' a m n]

theorem swap4 (x y u v : Nat) : x * y * (u * v) = x * u * (y * v) := by
  rw [mul_assoc' x y (u * v), mul_assoc' x u (y * v), ← mul_assoc' y u v, mul_comm' y u, mul_assoc' u y v]

theorem mul_pow' (a b : Nat) : forall n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [mul_pow' a b n]
    exact swap4 _ _ _ _

theorem pow_le_base {a b : Nat} (h : a <= b) : forall n, a ^ n <= b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pow_le_base h n) h

theorem bern (a : Nat) : forall K, a ^ (K + 1) + (K + 1) * a ^ K <= (a + 1) ^ (K + 1)
  | 0 => by
    show 1 * a + 1 * 1 <= 1 * (a + 1)
    rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact Nat.le_refl _
  | K + 1 => by
    have ih := bern a K
    have h1 : (a ^ K * a + (K + 1) * a ^ K) * (a + 1) <= (a + 1) ^ (K + 1) * (a + 1) :=
      Nat.mul_le_mul_right _ ih
    refine Nat.le_trans ?_ h1
    have eR : (a ^ K * a + (K + 1) * a ^ K) * (a + 1) =
        a ^ K * a * a + (K + 1) * (a ^ K * a) + a ^ K * a + (K + 1) * a ^ K := by
      rw [Nat.mul_add, Nat.mul_one, add_mul', mul_assoc' (K + 1) (a ^ K) a,
        Nat.add_assoc (a ^ K * a * a + (K + 1) * (a ^ K * a)) (a ^ K * a) ((K + 1) * a ^ K)]
    have eL : a ^ (K + 1 + 1) + (K + 1 + 1) * a ^ (K + 1) = a ^ K * a * a + (K + 1) * (a ^ K * a) + a ^ K * a := by
      show a ^ K * a * a + (K + 1 + 1) * (a ^ K * a) = _
      rw [add_mul' (K + 1) 1, Nat.one_mul, Nat.add_assoc]
    rw [eR, eL]
    exact Nat.le_add_right _ _

theorem half_pow (a : Nat) : 2 * a ^ (a + 1) <= (a + 1) ^ (a + 1) := by
  refine Nat.le_trans ?_ (bern a a)
  have e : (a + 1) * a ^ a = a ^ (a + 1) + a ^ a := by
    rw [add_mul', Nat.one_mul, mul_comm' a (a ^ a)]
    rfl
  rw [e, ← Nat.add_assoc]
  rw [mul_comm' 2, Found.Owf5.mul_two']
  exact Nat.le_add_right _ _

theorem miss_pow (a j : Nat) : a ^ ((a + 1) * j) * 2 ^ j <= (a + 1) ^ ((a + 1) * j) := by
  rw [pow_mul', pow_mul', ← mul_pow', mul_comm' _ 2]
  exact pow_le_base (half_pow a) j

end Found.Owf12

#print axioms Found.Owf12.pow_add'
#print axioms Found.Owf12.pow_mul'
#print axioms Found.Owf12.swap4
#print axioms Found.Owf12.mul_pow'
#print axioms Found.Owf12.pow_le_base
#print axioms Found.Owf12.bern
#print axioms Found.Owf12.half_pow
#print axioms Found.Owf12.miss_pow
