/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 424. found/Owf424 -- the seed sum of the preimage counts of Gz
  (T332, Liu--Pass forward for general one-way functions, B6-f 7).

  Owf405 for Gz: the second hash reads z (length d n = d L + q), the tail s2 (length r1) is
  free.  Summing Owf423.pre_atZ over (h, z, s2) and applying Owf403.pair_sum:
      (sum_{h,z,s2} preZ) 2^K 2^d <= 2^r1 2^q ((H 2^K + H)(S 2^d + S) + fib x H (S 2^d + S) + 2^n H S)
  with H = 2^(K n), S = 2^(d L).
    * sBZ, pre_sumZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf423

namespace Found.Owf424

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (sumL_mulL bv_mul)
open Found.Owf123 (lgC)
open Found.Owf403 (cA cB)
open Found.Owf405 (sA swap_out3)
open Found.Owf423 (preZ pre_atZ)

section
variable (f : List Bool -> List Bool) (n L K d q r1 : Nat)

theorem sBZ (hlf : forall x, x.length = n -> (f x).length = L) (hq : d * L + q = d * n) (x x' : List Bool)
    (hx : x.length = n) (hx' : x'.length = n) :
    sumL (fun z => bv (beqL (rT d (f x') z) (rT d (f x) z))) (allBits (d * n)) = cB f L d x x' * pow2 q :=
  Found.Owf405.sB f n L d q (d * n) hlf hq x x' hx hx'

theorem pre_sumZ (hlf : forall x, x.length = n -> (f x).length = L) (hd : d = n + 1 - K) (hq : d * L + q = d * n)
    (hL : L <= n) (hKn : K <= n + 1)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (x gW : List Bool) (hx : x.length = n) (hg : gW.length = lgC n) (hK : Found.Owf99.valB gW = K) :
    sumL (fun h => sumL (fun z => sumL (fun s2 => preZ f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))
        (allBits r1)) (allBits (d * n))) (allBits (K * n)) * pow2 K * pow2 d <=
      pow2 r1 * pow2 q *
        ((pow2 (K * n) * pow2 K + pow2 (K * n)) * (pow2 (d * L) * pow2 d + pow2 (d * L)) +
          Found.Owf360.fib f n x * (pow2 (K * n) * (pow2 (d * L) * pow2 d + pow2 (d * L))) +
          pow2 n * (pow2 (K * n) * pow2 (d * L))) := by
  subst hd
  have e0 : sumL (fun h => sumL (fun z => sumL (fun s2 => preZ f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))
        (allBits r1)) (allBits ((n + 1 - K) * n))) (allBits (K * n)) =
      sumL (fun h => sumL (fun z => sumL (fun s2 => sumL (fun x' =>
        bv (beqL (rT K x' h) (rT K x h)) * bv (beqL (rT (n + 1 - K) (f x') z) (rT (n + 1 - K) (f x) z))) (allBits n))
        (allBits r1)) (allBits ((n + 1 - K) * n))) (allBits (K * n)) := by
    refine sumL_congr_mem _ _ _ (fun h hh => sumL_congr_mem _ _ _ (fun z hz => sumL_congr_mem _ _ _ (fun s2 hs2 => ?_)))
    rw [pre_atZ f n r1 K L hlf hL x h z gW s2 hx (allBits_len _ h hh) (allBits_len _ z hz) hg (allBits_len _ s2 hs2) hK hKn hn,
      <- sumL_bv]
    exact sumL_congr _ _ (fun x' => (bv_mul _ _).symm) _
  rw [e0, swap_out3]
  have e1 : forall x', InL x' (allBits n) ->
      sumL (fun h => sumL (fun z => sumL (fun s2 =>
        bv (beqL (rT K x' h) (rT K x h)) * bv (beqL (rT (n + 1 - K) (f x') z) (rT (n + 1 - K) (f x) z)))
        (allBits r1)) (allBits ((n + 1 - K) * n))) (allBits (K * n)) =
      cA n K x x' * ((cB f L (n + 1 - K) x x' * pow2 q) * pow2 r1) := by
    intro x' hx'
    rw [<- sA n K x x', <- sumL_mulR]
    refine sumL_congr _ _ (fun h => ?_) _
    rw [sumL_congr _ _ (fun z => Found.Owf20.sumL_const_eq _ _) _]
    rw [sumL_congr _ _ (fun z => (show count (fun _ => true) (allBits r1) *
        (bv (beqL (rT K x' h) (rT K x h)) * bv (beqL (rT (n + 1 - K) (f x') z) (rT (n + 1 - K) (f x) z))) =
        bv (beqL (rT K x' h) (rT K x h)) * (bv (beqL (rT (n + 1 - K) (f x') z) (rT (n + 1 - K) (f x) z)) *
          count (fun _ => true) (allBits r1)) by
      generalize count (fun _ => true) (allBits r1) = A
      generalize bv (beqL (rT K x' h) (rT K x h)) = B
      generalize bv (beqL (rT (n + 1 - K) (f x') z) (rT (n + 1 - K) (f x) z)) = C
      lib_nat)) _]
    rw [sumL_mulL, sumL_mulR, sBZ f n L (n + 1 - K) q hlf hq x x' hx (allBits_len n x' hx'), Found.Owf8.len_allBits]
  rw [sumL_congr_mem _ _ _ e1]
  have h2 := Found.Owf403.pair_sum f n L K (n + 1 - K) hlf x hx
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (pow2 r1 * pow2 q) h2)
  rw [<- sumL_mulR, <- sumL_mulR, <- sumL_mulL]
  refine sumL_congr _ _ (fun x' => ?_) _
  generalize cA n K x x' = a
  generalize cB f L (n + 1 - K) x x' = b
  generalize pow2 r1 = Z
  generalize pow2 q = Q
  generalize pow2 K = PK
  generalize pow2 (n + 1 - K) = PD
  lib_nat

end

end Found.Owf424

#print axioms Found.Owf424.sBZ
#print axioms Found.Owf424.pre_sumZ
