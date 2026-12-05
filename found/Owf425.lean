/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 425. found/Owf425 -- few seeds of Gz have heavy outputs
  (T332, Liu--Pass forward for general one-way functions, B6-f 8).

  Owf406 for Gz: with fib x <= 2^K and 2^n 2 = 2^K 2^d, the average preimage count over the
  seeds (h, z, s2) is at most 7 (Owf406.avg_arith on Owf424.pre_sumZ), and by Markov the seeds
  whose output has more than K0 preimages weigh at most 7 2^r1 2^q 2^(K n) 2^(d L).
    * pre_avgZ, heavy_seedsZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf424

namespace Found.Owf425

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono)
open Found.Owf123 (lgC)
open Found.Owf423 (preZ)

section
variable (f : List Bool -> List Bool) (n L K d q r1 : Nat)

theorem pre_avgZ (hlf : forall x, x.length = n -> (f x).length = L) (hd : d = n + 1 - K) (hq : d * L + q = d * n)
    (hL : L <= n) (hKn : K <= n + 1) (hpow : pow2 n * 2 = pow2 K * pow2 d)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (x gW : List Bool) (hx : x.length = n) (hg : gW.length = lgC n) (hK : Found.Owf99.valB gW = K)
    (hfib : Found.Owf360.fib f n x <= pow2 K) :
    sumL (fun h => sumL (fun z => sumL (fun s2 => preZ f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))
        (allBits r1)) (allBits (d * n))) (allBits (K * n)) <=
      7 * pow2 r1 * pow2 q * (pow2 (K * n) * pow2 (d * L)) :=
  Found.Owf406.avg_arith _ _ _ _ _ _ _ _ _ hfib hpow (Found.Owf1.pow2_pos K) (Found.Owf1.pow2_pos d)
    (Found.Owf424.pre_sumZ f n L K d q r1 hlf hd hq hL hKn hn x gW hx hg hK)

theorem heavy_seedsZ (K0 : Nat) (hlf : forall x, x.length = n -> (f x).length = L) (hd : d = n + 1 - K)
    (hq : d * L + q = d * n) (hL : L <= n) (hKn : K <= n + 1) (hpow : pow2 n * 2 = pow2 K * pow2 d)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (x gW : List Bool) (hx : x.length = n) (hg : gW.length = lgC n) (hK : Found.Owf99.valB gW = K)
    (hfib : Found.Owf360.fib f n x <= pow2 K) :
    sumL (fun h => sumL (fun z => sumL (fun s2 =>
        bv (Nat.ble (K0 + 1) (preZ f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))) * (K0 + 1))
        (allBits r1)) (allBits (d * n))) (allBits (K * n)) <=
      7 * pow2 r1 * pow2 q * (pow2 (K * n) * pow2 (d * L)) :=
  Nat.le_trans
    (sumL_mono _ _ _ (fun _ _ => sumL_mono _ _ _ (fun _ _ => sumL_mono _ _ _ (fun _ _ => Found.Owf406.markov_pt K0 _))))
    (pre_avgZ f n L K d q r1 hlf hd hq hL hKn hpow hn x gW hx hg hK hfib)

end

end Found.Owf425

#print axioms Found.Owf425.pre_avgZ
#print axioms Found.Owf425.heavy_seedsZ
