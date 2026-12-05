/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 405. found/Owf405 -- the average number of seeds with the same generator output
  (T332, Liu--Pass forward for general one-way functions, C2e (b5) 6).

  For a fixed input x and guess word gW (valB gW = K), summing the preimage count of Owf404
  over the hash seed h, the filler z and the second seed s2 (length r1 = d L + q, d = n+1-K):
      sum_{h,z,s2} pre * 2^K * 2^d
        <= 2^zl 2^q ((H 2^K + H)(S 2^d + S) + fib(x) H (S 2^d + S) + 2^n H S)
  (Owf403.pair_sum), with H = 2^(Kn), S = 2^(dL), zl = d n:
    * swap_out3: move the innermost sum outside three sums;
    * sA, sB: the hash-collision sums over one seed as Owf403.cA, cB;
    * pre_sum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf404

namespace Found.Owf405

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (sumL_mulL bv_mul)
open Found.Owf123 (lgC)
open Found.Owf403 (cA cB)
open Found.Owf404 (pre pre_at)

theorem swap_out3 (F : List Bool -> List Bool -> List Bool -> List Bool -> Nat) (A B C D : List (List Bool)) :
    sumL (fun a => sumL (fun b => sumL (fun c => sumL (fun d => F a b c d) D) C) B) A =
      sumL (fun d => sumL (fun a => sumL (fun b => sumL (fun c => F a b c d) C) B) A) D := by
  rw [sumL_congr _ _ (fun a => sumL_congr _ _ (fun b => sumL_swap (fun c d => F a b c d) D C) B) A]
  rw [sumL_congr _ _ (fun a => sumL_swap (fun b d => sumL (fun c => F a b c d) C) D B) A]
  exact sumL_swap (fun a d => sumL (fun b => sumL (fun c => F a b c d) C) B) D A

section
variable (f : List Bool -> List Bool) (n L K d q r1 : Nat)

theorem sA (x x' : List Bool) :
    sumL (fun h => bv (beqL (rT K x' h) (rT K x h))) (allBits (K * n)) = cA n K x x' := by
  rw [sumL_bv]
  exact Found.Owf3.count_ext _ _ (fun h => Found.Owf340.beqL_comm _ _) _

theorem sB (hlf : forall x, x.length = n -> (f x).length = L) (hq : d * L + q = r1) (x x' : List Bool)
    (hx : x.length = n) (hx' : x'.length = n) :
    sumL (fun s2 => bv (beqL (rT d (f x') s2) (rT d (f x) s2))) (allBits r1) = cB f L d x x' * pow2 q := by
  rw [<- hq, Found.Owf21.sumL_split q (d * L)]
  have e1 : forall s, InL s (allBits (d * L)) ->
      sumL (fun t => bv (beqL (rT d (f x') (s ++ t)) (rT d (f x) (s ++ t)))) (allBits q) =
        bv (beqL (rT d (f x) s) (rT d (f x') s)) * pow2 q := by
    intro s hs
    have hl : s.length = d * L := allBits_len _ s hs
    rw [sumL_congr _ (fun _ => bv (beqL (rT d (f x) s) (rT d (f x') s))) (fun t => by
      rw [Found.Owf77.rT_app d (f x') s t (by rw [hl, hlf x' hx']), Found.Owf77.rT_app d (f x) s t (by rw [hl, hlf x hx]),
        Found.Owf340.beqL_comm]) _]
    rw [Found.Owf20.sumL_const_eq, Found.Owf8.len_allBits, Nat.mul_comm]
  rw [sumL_congr_mem _ _ _ e1, sumL_mulR, sumL_bv]
  rfl

theorem pre_sum (hlf : forall x, x.length = n -> (f x).length = L) (hd : d = n + 1 - K) (hq : d * L + q = r1)
    (hr1 : (n + 1) * L <= r1) (hKn : K <= n + 1)
    (hn : Found.Owf48.nOf (Found.Owf58.Nl Found.Owf81.kI) (Found.Owf58.Nl Found.Owf81.kI n + (lgC n + r1)) = n)
    (x gW : List Bool) (hx : x.length = n) (hg : gW.length = lgC n) (hK : Found.Owf99.valB gW = K) :
    sumL (fun h => sumL (fun z => sumL (fun s2 => pre f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))
        (allBits r1)) (allBits (d * n))) (allBits (K * n)) * pow2 K * pow2 d <=
      pow2 (d * n) * pow2 q *
        ((pow2 (K * n) * pow2 K + pow2 (K * n)) * (pow2 (d * L) * pow2 d + pow2 (d * L)) +
          Found.Owf360.fib f n x * (pow2 (K * n) * (pow2 (d * L) * pow2 d + pow2 (d * L))) +
          pow2 n * (pow2 (K * n) * pow2 (d * L))) := by
  subst hd
  have e0 : sumL (fun h => sumL (fun z => sumL (fun s2 => pre f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))))
        (allBits r1)) (allBits ((n + 1 - K) * n))) (allBits (K * n)) =
      sumL (fun h => sumL (fun z => sumL (fun s2 => sumL (fun x' =>
        bv (beqL (rT K x' h) (rT K x h)) * bv (beqL (rT (n + 1 - K) (f x') s2) (rT (n + 1 - K) (f x) s2))) (allBits n))
        (allBits r1)) (allBits ((n + 1 - K) * n))) (allBits (K * n)) := by
    refine sumL_congr_mem _ _ _ (fun h hh => sumL_congr_mem _ _ _ (fun z hz => sumL_congr_mem _ _ _ (fun s2 hs2 => ?_)))
    rw [pre_at f n r1 K L hlf hr1 x h z gW s2 hx (allBits_len _ h hh) (allBits_len _ z hz) hg (allBits_len _ s2 hs2) hK hKn hn,
      <- sumL_bv]
    exact sumL_congr _ _ (fun x' => (bv_mul _ _).symm) _
  rw [e0, swap_out3]
  have e1 : forall x', InL x' (allBits n) ->
      sumL (fun h => sumL (fun z => sumL (fun s2 =>
        bv (beqL (rT K x' h) (rT K x h)) * bv (beqL (rT (n + 1 - K) (f x') s2) (rT (n + 1 - K) (f x) s2)))
        (allBits r1)) (allBits ((n + 1 - K) * n))) (allBits (K * n)) =
      cA n K x x' * (pow2 ((n + 1 - K) * n) * (cB f L (n + 1 - K) x x' * pow2 q)) := by
    intro x' hx'
    rw [<- sA n K x x', <- sumL_mulR]
    refine sumL_congr _ _ (fun h => ?_) _
    rw [sumL_congr _ _ (fun z => sumL_mulL _ _ _) _, sumL_mulL,
      sumL_congr _ _ (fun z => sB f n L (n + 1 - K) q r1 hlf hq x x' hx (allBits_len n x' hx')) _,
      Found.Owf20.sumL_const_eq, Found.Owf8.len_allBits]
  rw [sumL_congr_mem _ _ _ e1]
  have h2 := Found.Owf403.pair_sum f n L K (n + 1 - K) hlf x hx
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (pow2 ((n + 1 - K) * n) * pow2 q) h2)
  rw [<- sumL_mulR, <- sumL_mulR, <- sumL_mulL]
  refine sumL_congr _ _ (fun x' => ?_) _
  generalize cA n K x x' = a
  generalize cB f L (n + 1 - K) x x' = b
  generalize pow2 ((n + 1 - K) * n) = Z
  generalize pow2 q = Q
  generalize pow2 K = PK
  generalize pow2 (n + 1 - K) = PD
  lib_nat

end

end Found.Owf405

#print axioms Found.Owf405.swap_out3
#print axioms Found.Owf405.sA
#print axioms Found.Owf405.sB
#print axioms Found.Owf405.pre_sum
