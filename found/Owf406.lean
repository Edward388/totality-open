/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 406. found/Owf406 -- few seeds have heavy generator outputs (T332, Liu--Pass
  forward for general one-way functions, C2e (b5) 6).

  On the layer (fib x <= 2^K) and with 2^n 2 = 2^K 2^d, the bound of Owf405.pre_sum gives an
  average preimage count at most 7, and Markov's inequality bounds the seeds whose output has
  more than K0 preimages:
    * markov_pt: [K0 + 1 <= p] (K0 + 1) <= p;
    * avg_arith: the arithmetic of the average;
    * pre_avg: sum_{h,z,s2} pre <= 7 Z Q (H S);
    * heavy_seeds: sum_{h,z,s2} [K0 + 1 <= pre] (K0 + 1) <= 7 Z Q (H S).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf405

namespace Found.Owf406

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono)
open Found.Owf123 (lgC)
open Found.Owf404 (pre)

theorem markov_pt (K0 p : Nat) : bv (Nat.ble (K0 + 1) p) * (K0 + 1) <= p := by
  cases e : Nat.ble (K0 + 1) p with
  | false =>
    show 0 * (K0 + 1) <= p
    rw [Nat.zero_mul]; exact Nat.zero_le p
  | true =>
    show 1 * (K0 + 1) <= p
    rw [Nat.one_mul]; exact Nat.le_of_ble_eq_true e

theorem avg_arith (P Z Q H S PK PD F N2 : Nat) (hF : F <= PK) (hN : N2 * 2 = PK * PD) (hK : 1 <= PK) (hD : 1 <= PD)
    (h : P * PK * PD <= Z * Q * ((H * PK + H) * (S * PD + S) + F * (H * (S * PD + S)) + N2 * (H * S))) :
    P <= 7 * Z * Q * (H * S) := by
  have h1 : (H * PK + H) * (S * PD + S) <= (H * PK + H * PK) * (S * PD + S * PD) :=
    Nat.mul_le_mul (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one H).symm) (Nat.mul_le_mul_left H hK)) _)
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one S).symm) (Nat.mul_le_mul_left S hD)) _)
  have h2 : F * (H * (S * PD + S)) <= PK * (H * (S * PD + S * PD)) :=
    Nat.mul_le_mul hF (Nat.mul_le_mul_left H
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one S).symm) (Nat.mul_le_mul_left S hD)) _))
  have h3 : N2 * (H * S) <= N2 * 2 * (H * S) :=
    Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (Nat.mul_one N2).symm) (Nat.mul_le_mul_left N2 (Nat.le_succ 1)))
  rw [hN] at h3
  have h4 := Nat.le_trans h (Nat.mul_le_mul_left (Z * Q) (Nat.add_le_add (Nat.add_le_add h1 h2) h3))
  have e1 : Z * Q * ((H * PK + H * PK) * (S * PD + S * PD) + PK * (H * (S * PD + S * PD)) + PK * PD * (H * S)) =
      7 * Z * Q * (H * S) * PK * PD := by lib_nat
  rw [e1] at h4
  have hpos : 0 < PK * PD := Nat.mul_le_mul hK hD
  have h5 : P * (PK * PD) <= 7 * Z * Q * (H * S) * (PK * PD) := by
    rw [<- Found.Owf10.mul_assoc', <- Found.Owf10.mul_assoc']; exact h4
  exact Found.Pnp101.cancel_r hpos h5

section
variable (f : List Bool -> List Bool) (n L K d q r1 : Nat)

theorem pre_avg (hlf : forall x, x.length = n -> (f x).length = L) (hd : d = n + 1 - K) (hq : d * L + q = r1)
    (hr1 : (n + 1) * L <= r1) (hKn : K <= n + 1) (hpow : pow2 n * 2 = pow2 K * pow2 d)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (x gW : List Bool) (hx : x.length = n) (hg : gW.length = lgC n) (hK : Found.Owf99.valB gW = K)
    (hfib : Found.Owf360.fib f n x <= pow2 K) :
    sumL (fun h => sumL (fun z => sumL (fun s2 => pre f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))
        (allBits r1)) (allBits (d * n))) (allBits (K * n)) <=
      7 * pow2 (d * n) * pow2 q * (pow2 (K * n) * pow2 (d * L)) :=
  avg_arith _ _ _ _ _ _ _ _ _ hfib hpow (Found.Owf1.pow2_pos K) (Found.Owf1.pow2_pos d)
    (Found.Owf405.pre_sum f n L K d q r1 hlf hd hq hr1 hKn hn x gW hx hg hK)

theorem heavy_seeds (K0 : Nat) (hlf : forall x, x.length = n -> (f x).length = L) (hd : d = n + 1 - K)
    (hq : d * L + q = r1) (hr1 : (n + 1) * L <= r1) (hKn : K <= n + 1) (hpow : pow2 n * 2 = pow2 K * pow2 d)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (x gW : List Bool) (hx : x.length = n) (hg : gW.length = lgC n) (hK : Found.Owf99.valB gW = K)
    (hfib : Found.Owf360.fib f n x <= pow2 K) :
    sumL (fun h => sumL (fun z => sumL (fun s2 =>
        bv (Nat.ble (K0 + 1) (pre f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))) * (K0 + 1))
        (allBits r1)) (allBits (d * n))) (allBits (K * n)) <=
      7 * pow2 (d * n) * pow2 q * (pow2 (K * n) * pow2 (d * L)) :=
  Nat.le_trans
    (sumL_mono _ _ _ (fun _ _ => sumL_mono _ _ _ (fun _ _ => sumL_mono _ _ _ (fun _ _ => markov_pt K0 _))))
    (pre_avg f n L K d q r1 hlf hd hq hr1 hKn hpow hn x gW hx hg hK hfib)

end

end Found.Owf406

#print axioms Found.Owf406.markov_pt
#print axioms Found.Owf406.avg_arith
#print axioms Found.Owf406.pre_avg
#print axioms Found.Owf406.heavy_seeds
