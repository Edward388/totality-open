/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 410. found/Owf410 -- few seeds of the generator event have heavy outputs (T332,
  Liu--Pass forward for general one-way functions, B6 4).

  Summing Owf406.heavy_seeds over the layer points through the bridge of Owf408: if every layer
  point has fib x <= 2^K, the seeds of Ev whose output has at least K0 + 1 seeds number at most
  7 #layer 2^(dn) 2^q 2^(Kn) 2^(dL) / (K0 + 1):
    * push3: a constant factor through three sums;
    * heavy_E.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf409

namespace Found.Owf410

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (bv_mul)
open Found.Owf123 (lgC)
open Found.Owf404 (pre)
open Found.Owf408 (Ev bridge)

theorem push3 (F : List Bool -> List Bool -> List Bool -> Nat) (c : Nat) (A B C : List (List Bool)) :
    sumL (fun a => sumL (fun b => sumL (fun e => F a b e) C) B) A * c =
      sumL (fun a => sumL (fun b => sumL (fun e => F a b e * c) C) B) A := by
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun a => ?_) _
  rw [<- sumL_mulR]
  refine sumL_congr _ _ (fun b => ?_) _
  exact (sumL_mulR _ _ _).symm

section
variable (f : List Bool -> List Bool) (n L K d q r1 K0 : Nat)

theorem heavy_E (lay : List Bool -> Bool) (g0 : List Bool) (hlf : forall x, x.length = n -> (f x).length = L)
    (hd : d = n + 1 - K) (hsplit : (n + 1) * n = K * n + d * n) (hq : d * L + q = r1)
    (hr1 : (n + 1) * L <= r1) (hKn : K <= n + 1) (hpow : pow2 n * 2 = pow2 K * pow2 d)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (hg : g0.length = lgC n) (hK : Found.Owf99.valB g0 = K)
    (hfib : forall x, x.length = n -> lay x = true -> Found.Owf360.fib f n x <= pow2 K) :
    count (fun w => Ev lay n (lgC n) g0 w && Nat.ble (K0 + 1) (pre f (n + ((n + 1) * n + (lgC n + r1))) w))
        (allBits (n + ((n + 1) * n + (lgC n + r1)))) * (K0 + 1) <=
      count lay (allBits n) * (7 * pow2 (d * n) * pow2 q * (pow2 (K * n) * pow2 (d * L))) := by
  rw [<- sumL_bv, sumL_congr _ (fun w => bv (Ev lay n (lgC n) g0 w) *
    bv (Nat.ble (K0 + 1) (pre f (n + ((n + 1) * n + (lgC n + r1))) w))) (fun w => (bv_mul _ _).symm) _,
    bridge lay n (lgC n) r1 K d hsplit g0 hg, <- sumL_mulR, <- sumL_bv, <- sumL_mulR]
  refine sumL_mono _ _ _ (fun x hx => ?_)
  rw [Found.Owf10.mul_assoc']
  cases e : lay x with
  | false =>
    show 0 * _ <= 0 * _
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    show 1 * _ <= 1 * _
    rw [Nat.one_mul, Nat.one_mul, push3]
    exact Found.Owf406.heavy_seeds f n L K d q r1 K0 hlf hd hq hr1 hKn hpow hn x g0 (allBits_len n x hx) hg hK
      (hfib x (allBits_len n x hx) e)

end

end Found.Owf410

#print axioms Found.Owf410.push3
#print axioms Found.Owf410.heavy_E
