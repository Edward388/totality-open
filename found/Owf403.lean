/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 403. found/Owf403 -- colliding pairs of the two generator hashes (T332, Liu--Pass
  forward for general one-way functions, C2e (b5) 6).

  The generator output carries the seeds and the hashes rT K x h and rT d (f x) s.  For a fixed
  input x, the inputs x' whose two hashes agree with those of x, summed over all seeds (h, s),
  number on average at most about 1 + fib(x)/2^K + 2^n/2^(K+d):
    * pair2: for one x', with H = 2^(Kn), S = 2^(dL),
        cA 2^K (cB 2^d) <= [x' = x] (H 2^K + H)(S 2^d + S) + [f x' = f x] H (S 2^d + S) + H S;
    * pair_sum: the sum over all x' of length n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf402

namespace Found.Owf403

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (rT)

section
variable (f : List Bool -> List Bool) (n L K d : Nat)

def cA (x x' : List Bool) : Nat := count (fun h => beqL (rT K x h) (rT K x' h)) (allBits (K * n))

def cB (x x' : List Bool) : Nat := count (fun s => beqL (rT d (f x) s) (rT d (f x') s)) (allBits (d * L))

theorem arith (bx bf : Bool) (hbf : bx = true -> bf = true) (a b H S PK PD : Nat)
    (h0 : a * b <= (bv bx * (H * PK) + H) * (bv bf * (S * PD) + S)) :
    a * b <= bv bx * ((H * PK + H) * (S * PD + S)) + bv bf * (H * (S * PD + S)) + H * S := by
  cases bx with
  | true =>
    have hf := hbf rfl
    rw [hf] at h0 ⊢
    have e1 : (bv true * (H * PK) + H) * (bv true * (S * PD) + S) = bv true * ((H * PK + H) * (S * PD + S)) := by
      show (1 * _ + _) * (1 * _ + _) = 1 * _
      rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
    rw [e1] at h0
    exact Nat.le_trans h0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  | false =>
    cases bf with
    | true =>
      have e1 : (bv false * (H * PK) + H) * (bv true * (S * PD) + S) = bv true * (H * (S * PD + S)) := by
        show (0 * _ + _) * (1 * _ + _) = 1 * _
        rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.one_mul]
      rw [e1] at h0
      exact Nat.le_trans h0 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    | false =>
      have e1 : (bv false * (H * PK) + H) * (bv false * (S * PD) + S) = H * S := by
        show (0 * _ + _) * (0 * _ + _) = _
        rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
      rw [e1] at h0
      exact Nat.le_trans h0 (Nat.le_add_left _ _)

theorem pair2 (hlf : forall x, x.length = n -> (f x).length = L) (x x' : List Bool) (hx : x.length = n)
    (hx' : x'.length = n) :
    cA n K x x' * pow2 K * (cB f L d x x' * pow2 d) <=
      bv (beqL x' x) * ((pow2 (K * n) * pow2 K + pow2 (K * n)) * (pow2 (d * L) * pow2 d + pow2 (d * L))) +
        bv (beqL (f x') (f x)) * (pow2 (K * n) * (pow2 (d * L) * pow2 d + pow2 (d * L))) +
        pow2 (K * n) * pow2 (d * L) :=
  arith _ _ (fun e => by rw [Found.Owf2.beqL_eq x' x e]; exact Found.Owf2.beqL_refl _) _ _ _ _ _ _
    (Nat.mul_le_mul (Found.Owf33.pair_bound K n x x' hx hx') (Found.Owf33.pair_bound d L (f x) (f x') (hlf x hx) (hlf x' hx')))

theorem sum3 (g1 g2 : List Bool -> Bool) (C1 C2 C3 : Nat) (A : List (List Bool)) :
    sumL (fun y => bv (g1 y) * C1 + bv (g2 y) * C2 + C3) A =
      count g1 A * C1 + count g2 A * C2 + count (fun _ => true) A * C3 := by
  rw [sumL_add, sumL_add, sumL_mulR, sumL_mulR, sumL_bv, sumL_bv, Found.Owf20.sumL_const_eq]

theorem pair_sum (hlf : forall x, x.length = n -> (f x).length = L) (x : List Bool) (hx : x.length = n) :
    sumL (fun x' => cA n K x x' * pow2 K * (cB f L d x x' * pow2 d)) (allBits n) <=
      (pow2 (K * n) * pow2 K + pow2 (K * n)) * (pow2 (d * L) * pow2 d + pow2 (d * L)) +
        Found.Owf360.fib f n x * (pow2 (K * n) * (pow2 (d * L) * pow2 d + pow2 (d * L))) +
        pow2 n * (pow2 (K * n) * pow2 (d * L)) := by
  refine Nat.le_trans (sumL_mono _ _ _ (fun x' hx' => pair2 f n L K d hlf x x' hx (allBits_len n x' hx'))) (Nat.le_of_eq ?_)
  rw [sum3, Found.Owf8.len_allBits]
  have e1 : count (fun x' => beqL x' x) (allBits n) = 1 :=
    (Found.Owf3.count_ext _ (fun y => true && beqL y x) (fun _ => rfl) _).trans (Found.Owf340.point n (fun _ => true) x hx)
  rw [e1, Nat.one_mul]
  rfl

end

end Found.Owf403

#print axioms Found.Owf403.arith
#print axioms Found.Owf403.pair2
#print axioms Found.Owf403.sum3
#print axioms Found.Owf403.pair_sum
