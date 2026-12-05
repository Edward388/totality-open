/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 375. found/Owf375 -- the next-bit hybrids and one step as sums
  (T332, Liu--Pass forward for general one-way functions, C2e (b2) 3).

  For a test T on (seed, hash bits) and x of length n, the hybrid with m real hash bits followed
  by i uniform bits is
      HY T x m i = sum_{h in allBits((m+i) n)} sum_{u in allBits i} [T h (rT m x (PA m i x h) ++ u)].
  HY T x K 0 is the real generator; one step from m + 1 real bits to m, written over the
  projection a, the next Goldreich--Levin vector r and the rest R' of the seed:
    * sum_succ: sum over allBits (i+1) is the sum of the two first-bit halves;
    * HY_top: HY T x K 0 = sum_h [T h (rT K x h)];
    * HY_one: HY T x (m+1) i = sum_a sum_r sum_R' sum_u [T (JA ..) (rT m x a ++ <x,r> :: u)];
    * HY_zero: HY T x m (i+1) = sum_a sum_r sum_R' sum_u ([T .. (false :: u)] + [T .. (true :: u)]).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf374

namespace Found.Owf375

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_add)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf368 (sA sB take_len rT_succ app_assoc app_nil)
open Found.Owf373 (jn)
open Found.Owf374 (sA_jn len_jn PA JA PA_JA add_sh sum_JA)

def HY (T : List Bool -> List Bool -> Bool) (x : List Bool) (m i : Nat) : Nat :=
  sumL (fun h => sumL (fun u => bv (T h (rT m x (PA m i x h) ++ u))) (allBits i)) (allBits ((m + i) * x.length))

theorem sum_succ (F : List Bool -> Nat) (i : Nat) :
    sumL F (allBits (i + 1)) = sumL (fun u => F (false :: u) + F (true :: u)) (allBits i) := by
  rw [Nat.add_comm i 1, Found.Owf21.sumL_split i 1 F, sumL_add]
  show (0 + sumL (fun u => F (true :: u)) (allBits i)) + sumL (fun u => F (false :: u)) (allBits i) = _
  rw [Nat.zero_add, Nat.add_comm]

theorem HY_top (T : List Bool -> List Bool -> Bool) (x : List Bool) (K : Nat) :
    HY T x K 0 = sumL (fun h => bv (T h (rT K x h))) (allBits (K * x.length)) := by
  refine sumL_congr_mem _ _ _ (fun h _ => ?_)
  show 0 + bv (T h (rT K x h ++ [])) = bv (T h (rT K x h))
  rw [app_nil, Nat.zero_add]

theorem HY_one (T : List Bool -> List Bool -> Bool) (x : List Bool) (m i : Nat) :
    HY T x (m + 1) i =
      sumL (fun a => sumL (fun r => sumL (fun R' => sumL (fun u =>
          bv (T (JA m (i + 1) x a (r ++ R')) (rT m x a ++ (ip x r :: u)))) (allBits i))
        (allBits (i * x.length))) (allBits x.length)) (allBits (m * x.length)) := by
  unfold HY
  rw [← add_sh m i, sum_JA x _ (i + 1) m]
  refine sumL_congr_mem _ _ _ (fun a ha => ?_)
  have hal : a.length = m * x.length := allBits_len _ a ha
  rw [(Nat.succ_mul i x.length).trans (Nat.add_comm _ _), Found.Owf21.sumL_split]
  refine sumL_congr_mem _ _ _ (fun r hr => ?_)
  have hrl : r.length = x.length := allBits_len _ r hr
  refine sumL_congr_mem _ _ _ (fun R' hR' => ?_)
  have hR'l : R'.length = i * x.length := allBits_len _ R' hR'
  have e1 : List.take x.length (r ++ R') = r := by
    have := take_len r R'
    rw [hrl] at this
    exact this
  have e2 : List.drop x.length (r ++ R') = R' := by
    have := Found.Owf368.drop_len r R'
    rw [hrl] at this
    exact this
  have hp : PA (m + 1) i x (JA m (i + 1) x a (r ++ R')) = jn m x a r := by
    show PA (m + 1) i x (JA (m + 1) i x (jn m x a (List.take x.length (r ++ R'))) (List.drop x.length (r ++ R'))) = _
    rw [e1, e2]
    exact PA_JA (m + 1) i x _ _ (len_jn m x a r hal hrl) hR'l
  have hj := sA_jn m x a r hal hrl
  have hrt : rT (m + 1) x (jn m x a r) = rT m x a ++ [ip x r] := by
    rw [rT_succ m x _ (len_jn m x a r hal hrl), hj.1, hj.2]
  refine sumL_congr_mem _ _ _ (fun u _ => ?_)
  show bv (T (JA m (i + 1) x a (r ++ R')) (rT (m + 1) x (PA (m + 1) i x (JA m (i + 1) x a (r ++ R'))) ++ u)) = _
  rw [hp, hrt, app_assoc]
  rfl

theorem HY_zero (T : List Bool -> List Bool -> Bool) (x : List Bool) (m i : Nat) :
    HY T x m (i + 1) =
      sumL (fun a => sumL (fun r => sumL (fun R' => sumL (fun u =>
          bv (T (JA m (i + 1) x a (r ++ R')) (rT m x a ++ (false :: u))) +
          bv (T (JA m (i + 1) x a (r ++ R')) (rT m x a ++ (true :: u)))) (allBits i))
        (allBits (i * x.length))) (allBits x.length)) (allBits (m * x.length)) := by
  unfold HY
  rw [sum_JA x _ (i + 1) m]
  refine sumL_congr_mem _ _ _ (fun a ha => ?_)
  have hal : a.length = m * x.length := allBits_len _ a ha
  rw [(Nat.succ_mul i x.length).trans (Nat.add_comm _ _), Found.Owf21.sumL_split]
  refine sumL_congr_mem _ _ _ (fun r hr => ?_)
  refine sumL_congr_mem _ _ _ (fun R' hR' => ?_)
  have hRl : (r ++ R').length = (i + 1) * x.length := by
    rw [Found.Owf37.len_app, allBits_len _ r hr, allBits_len _ R' hR', Nat.succ_mul, Nat.add_comm]
  rw [PA_JA m (i + 1) x a (r ++ R') hal hRl, sum_succ]

end Found.Owf375

#print axioms Found.Owf375.sum_succ
#print axioms Found.Owf375.HY_top
#print axioms Found.Owf375.HY_one
#print axioms Found.Owf375.HY_zero
