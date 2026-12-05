/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 382. found/Owf382 -- one guess of the hard-core part as one hybrid step
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 3).

  For a fixed x (|x| = n), guess k and uniform tail u (|u| = i), the seed hc of FG splits as
  a (k n bits, read by the hash) ++ r0 (n unused bits) ++ R' (i n bits) ++ z (the rest).  A
  distinguisher answering Tz z (JA k (i+1) x a (rx ++ R')) (rT k x a ++ b :: u) turns the sums
  of Owf380 into the hybrid step of Owf375 with the tail fixed:
    * H1u, H0u: the step sums with a fixed tail u;
    * HY_one_u, HY_zero_u: HY T x (k+1) i = sum_u H1u, HY T x k (i+1) = sum_u H0u;
    * hc_sum1, hc_sum0: sum_hc sum_rx [Phi hc rx <x,rx>] = (sum_z H1u (Tz z) u) 2^n, and the
      same with the two bit values and H0u.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf381
import found.Owf375

namespace Found.Owf382

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf374 (JA)
open Found.Owf375 (HY HY_one HY_zero)
open Found.Owf380 (const_sum)

def H1u (T : List Bool -> List Bool -> Bool) (x : List Bool) (k i : Nat) (u : List Bool) : Nat :=
  sumL (fun a => sumL (fun r => sumL (fun R' =>
      bv (T (JA k (i + 1) x a (r ++ R')) (rT k x a ++ (ip x r :: u)))) (allBits (i * x.length)))
    (allBits x.length)) (allBits (k * x.length))

def H0u (T : List Bool -> List Bool -> Bool) (x : List Bool) (k i : Nat) (u : List Bool) : Nat :=
  sumL (fun a => sumL (fun r => sumL (fun R' =>
      bv (T (JA k (i + 1) x a (r ++ R')) (rT k x a ++ (false :: u))) +
      bv (T (JA k (i + 1) x a (r ++ R')) (rT k x a ++ (true :: u)))) (allBits (i * x.length)))
    (allBits x.length)) (allBits (k * x.length))

/-- Moving the innermost of four sums to the outside. -/
theorem swap4 (F : List Bool -> List Bool -> List Bool -> List Bool -> Nat) (A B C D : List (List Bool)) :
    sumL (fun a => sumL (fun r => sumL (fun R => sumL (fun u => F a r R u) D) C) B) A =
      sumL (fun u => sumL (fun a => sumL (fun r => sumL (fun R => F a r R u) C) B) A) D := by
  rw [<- sumL_swap (fun a u => sumL (fun r => sumL (fun R => F a r R u) C) B) D A]
  refine sumL_congr_mem _ _ _ (fun a _ => ?_)
  rw [<- sumL_swap (fun r u => sumL (fun R => F a r R u) C) D B]
  refine sumL_congr_mem _ _ _ (fun r _ => ?_)
  exact sumL_swap (fun R u => F a r R u) D C

theorem HY_one_u (T : List Bool -> List Bool -> Bool) (x : List Bool) (k i : Nat) :
    HY T x (k + 1) i = sumL (fun u => H1u T x k i u) (allBits i) := by
  rw [HY_one]
  exact swap4 (fun a r R' u => bv (T (JA k (i + 1) x a (r ++ R')) (rT k x a ++ (ip x r :: u)))) _ _ _ _

theorem HY_zero_u (T : List Bool -> List Bool -> Bool) (x : List Bool) (k i : Nat) :
    HY T x k (i + 1) = sumL (fun u => H0u T x k i u) (allBits i) := by
  rw [HY_zero]
  exact swap4 (fun a r R' u => bv (T (JA k (i + 1) x a (r ++ R')) (rT k x a ++ (false :: u))) +
    bv (T (JA k (i + 1) x a (r ++ R')) (rT k x a ++ (true :: u)))) _ _ _ _

/-- The seed split and the reordering, for any summand Q of (a, R', z, rx). -/
theorem hc_split (n kn iN zl : Nat) (G : List Bool -> Nat) (Q : List Bool -> List Bool -> List Bool -> List Bool -> Nat)
    (hG : forall a r0 R' z, a.length = kn -> r0.length = n -> R'.length = iN -> z.length = zl ->
      G (a ++ (r0 ++ (R' ++ z))) = sumL (fun rx => Q a R' z rx) (allBits n)) :
    sumL G (allBits (kn + (n + (iN + zl)))) =
      sumL (fun z => sumL (fun a => sumL (fun rx => sumL (fun R' => Q a R' z rx) (allBits iN)) (allBits n))
        (allBits kn)) (allBits zl) * pow2 n := by
  rw [Found.Owf21.sumL_split]
  have step : forall a, InL a (allBits kn) ->
      sumL (fun t => G (a ++ t)) (allBits (n + (iN + zl))) =
        sumL (fun z => sumL (fun rx => sumL (fun R' => Q a R' z rx) (allBits iN)) (allBits n)) (allBits zl) * pow2 n := by
    intro a ha
    rw [Found.Owf21.sumL_split, <- const_sum]
    refine sumL_congr_mem _ _ _ (fun r0 hr0 => ?_)
    rw [Found.Owf21.sumL_split]
    refine Eq.trans (sumL_congr_mem _ (fun R' => sumL (fun z => sumL (fun rx => Q a R' z rx) (allBits n)) (allBits zl)) _
      (fun R' hR' => sumL_congr_mem _ _ _ (fun z hz =>
        hG a r0 R' z (allBits_len _ a ha) (allBits_len _ r0 hr0) (allBits_len _ R' hR') (allBits_len _ z hz)))) ?_
    refine Eq.trans (sumL_swap (fun R' z => sumL (fun rx => Q a R' z rx) (allBits n)) (allBits zl) (allBits iN)) ?_
    exact sumL_congr_mem _ _ _ (fun z _ => sumL_swap (fun R' rx => Q a R' z rx) (allBits n) (allBits iN))
  rw [sumL_congr_mem _ _ _ step, sumL_mulR]
  refine congrArg (fun t => t * pow2 n) ?_
  exact sumL_swap (fun a z => sumL (fun rx => sumL (fun R' => Q a R' z rx) (allBits iN)) (allBits n)) (allBits zl) (allBits kn)

theorem hc_sum1 (x : List Bool) (k i zl : Nat) (u : List Bool) (Tz : List Bool -> List Bool -> List Bool -> Bool)
    (Phi : List Bool -> List Bool -> Bool -> Bool)
    (hPhi : forall a r0 R' z, a.length = k * x.length -> r0.length = x.length -> R'.length = i * x.length ->
      z.length = zl -> forall rx b,
      Phi (a ++ (r0 ++ (R' ++ z))) rx b = Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (b :: u))) :
    sumL (fun hc => sumL (fun rx => bv (Phi hc rx (ip x rx))) (allBits x.length))
        (allBits (k * x.length + (x.length + (i * x.length + zl)))) =
      sumL (fun z => H1u (Tz z) x k i u) (allBits zl) * pow2 x.length :=
  hc_split x.length (k * x.length) (i * x.length) zl _
    (fun a R' z rx => bv (Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (ip x rx :: u))))
    (fun a r0 R' z ha hr0 hR' hz => sumL_congr_mem _ _ _ (fun rx _ => by
      show bv (Phi (a ++ (r0 ++ (R' ++ z))) rx (ip x rx)) = _
      rw [hPhi a r0 R' z ha hr0 hR' hz]))

theorem hc_sum0 (x : List Bool) (k i zl : Nat) (u : List Bool) (Tz : List Bool -> List Bool -> List Bool -> Bool)
    (Phi : List Bool -> List Bool -> Bool -> Bool)
    (hPhi : forall a r0 R' z, a.length = k * x.length -> r0.length = x.length -> R'.length = i * x.length ->
      z.length = zl -> forall rx b,
      Phi (a ++ (r0 ++ (R' ++ z))) rx b = Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (b :: u))) :
    sumL (fun hc => sumL (fun rx => bv (Phi hc rx false) + bv (Phi hc rx true)) (allBits x.length))
        (allBits (k * x.length + (x.length + (i * x.length + zl)))) =
      sumL (fun z => H0u (Tz z) x k i u) (allBits zl) * pow2 x.length :=
  hc_split x.length (k * x.length) (i * x.length) zl _
    (fun a R' z rx => bv (Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (false :: u))) +
      bv (Tz z (JA k (i + 1) x a (rx ++ R')) (rT k x a ++ (true :: u))))
    (fun a r0 R' z ha hr0 hR' hz => sumL_congr_mem _ _ _ (fun rx _ => by
      show bv (Phi (a ++ (r0 ++ (R' ++ z))) rx false) + bv (Phi (a ++ (r0 ++ (R' ++ z))) rx true) = _
      rw [hPhi a r0 R' z ha hr0 hR' hz, hPhi a r0 R' z ha hr0 hR' hz]))

end Found.Owf382

#print axioms Found.Owf382.swap4
#print axioms Found.Owf382.HY_one_u
#print axioms Found.Owf382.HY_zero_u
#print axioms Found.Owf382.hc_split
#print axioms Found.Owf382.hc_sum1
#print axioms Found.Owf382.hc_sum0
