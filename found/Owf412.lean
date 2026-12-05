/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 412. found/Owf412 -- the uniform end of the hybrids counts the test on the output
  slice (T332, Liu--Pass forward for general one-way functions, B6 6).

  The fully uniform sum of Owf402 runs over (s2, z, R, u, a, zz, y); with h = JAT a R and
  v = zz ++ u it runs over all outputs ((h ++ z) ++ (g0 ++ s2)) ++ (v ++ y) of the slice O
  (guess field g0), so it is #(O and T):
    * perm6: reordering six nested sums (a, R, z, s, zz, u) -> (s, z, R, u, a, zz);
    * sum_JAT: the sum over h of length (m + G) n through JAT m G n a R (Owf374.sum_JA);
    * oc_at: the guess field of a split output;
    * out_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf411

namespace Found.Owf412

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf33 (sumL_mulL bv_mul)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf123 (lgC)
open Found.Owf390 (JAT)
open Found.Owf409 (Oc tk_app_le dp_app_le)

theorem perm6 (G6 : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Nat)
    (A Rl Z S ZZ U : List (List Bool)) :
    sumL (fun a => sumL (fun r => sumL (fun z => sumL (fun s => sumL (fun zz => sumL (fun u =>
        G6 a r z s zz u) U) ZZ) S) Z) Rl) A =
      sumL (fun s => sumL (fun z => sumL (fun r => sumL (fun u => sumL (fun a => sumL (fun zz =>
        G6 a r z s zz u) ZZ) A) U) Rl) Z) S := by
  -- B a r z s := sum_zz sum_u G6
  rw [sumL_congr _ _ (fun a => sumL_congr _ _ (fun r =>
    sumL_swap (fun z s => sumL (fun zz => sumL (fun u => G6 a r z s zz u) U) ZZ) S Z) Rl) A]
  rw [sumL_congr _ _ (fun a =>
    sumL_swap (fun r s => sumL (fun z => sumL (fun zz => sumL (fun u => G6 a r z s zz u) U) ZZ) Z) S Rl) A]
  rw [sumL_swap (fun a s => sumL (fun r => sumL (fun z => sumL (fun zz => sumL (fun u => G6 a r z s zz u) U) ZZ) Z) Rl) S A]
  rw [sumL_congr _ _ (fun s => sumL_congr _ _ (fun a =>
    sumL_swap (fun r z => sumL (fun zz => sumL (fun u => G6 a r z s zz u) U) ZZ) Z Rl) A) S]
  rw [sumL_congr _ _ (fun s =>
    sumL_swap (fun a z => sumL (fun r => sumL (fun zz => sumL (fun u => G6 a r z s zz u) U) ZZ) Rl) Z A) S]
  rw [sumL_congr _ _ (fun s => sumL_congr _ _ (fun z =>
    sumL_swap (fun a r => sumL (fun zz => sumL (fun u => G6 a r z s zz u) U) ZZ) Rl A) Z) S]
  rw [sumL_congr _ _ (fun s => sumL_congr _ _ (fun z => sumL_congr _ _ (fun r => sumL_congr _ _ (fun a =>
    sumL_swap (fun zz u => G6 a r z s zz u) U ZZ) A) Rl) Z) S]
  exact sumL_congr _ _ (fun s => sumL_congr _ _ (fun z => sumL_congr _ _ (fun r =>
    sumL_swap (fun a u => sumL (fun zz => G6 a r z s zz u) ZZ) U A) Rl) Z) S

theorem sum_JAT (m G n : Nat) (F : List Bool -> Nat) :
    sumL F (allBits ((m + G) * n)) =
      sumL (fun a => sumL (fun R => F (JAT m G n a R)) (allBits (G * n))) (allBits (m * n)) := by
  have h := Found.Owf374.sum_JA (Found.Owf20.zs n) F G m
  rw [Found.Owf20.len_zs] at h
  refine h.trans (sumL_congr_mem _ _ _ (fun a _ => sumL_congr_mem _ _ _ (fun R hR => ?_)))
  rw [Found.Owf390.JA_eq m G (Found.Owf20.zs n) a R (by rw [allBits_len _ R hR, Found.Owf20.len_zs]),
    Found.Owf20.len_zs]

theorem len_JAT (m G n : Nat) (a R : List Bool) (ha : a.length = m * n) (hR : R.length = G * n) :
    (JAT m G n a R).length = (m + G) * n := by
  have e := Found.Owf390.JA_eq m G (Found.Owf20.zs n) a R (by rw [hR, Found.Owf20.len_zs])
  rw [Found.Owf20.len_zs] at e
  rw [<- e, Found.Owf374.len_JA m G (Found.Owf20.zs n) a R (by rw [ha, Found.Owf20.len_zs])
    (by rw [hR, Found.Owf20.len_zs]), Found.Owf20.len_zs]

theorem oc_at (n L : Nat) (g0 hc g s t : List Bool) (hhc : hc.length = (n + 1) * n) (hg : g.length = L) :
    Oc n L g0 ((hc ++ (g ++ s)) ++ t) = beqL g g0 := by
  unfold Oc
  rw [dp_app_le _ _ t (by rw [Found.Owf140.lenB_app, hhc]; exact Nat.le_add_right _ _), dp_app' _ hc _ hhc,
    tk_app_le L _ t (by rw [Found.Owf140.lenB_app, hg]; exact Nat.le_add_right _ _), tk_app' L g s hg]

theorem out_count (n r1 m G d : Nat) (Tg : List Bool -> Bool) (Wt g0 : List Bool) (hg0 : g0.length = lgC n)
    (hKd : (m + G) + d = n + 1) (hsplit : (n + 1) * n = (m + G) * n + d * n) :
    count (fun o => Oc n (lgC n) g0 o && Tg (enc o (enc Wt []))) (allBits (n + ((n + 1) * n + (lgC n + r1)) + 1)) =
      sumL (fun s => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz => sumL (fun y =>
        bv (Tg (enc (((JAT m G n a R ++ z) ++ (g0 ++ s)) ++ ((zz ++ u) ++ y)) (enc Wt []))))
        (allBits d)) (allBits m)) (allBits (m * n))) (allBits G)) (allBits (G * n))) (allBits (d * n))) (allBits r1) := by
  have hN : n + ((n + 1) * n + (lgC n + r1)) + 1 = ((n + 1) * n + (lgC n + r1)) + ((m + G) + d) := by
    rw [hKd]
    generalize (n + 1) * n + (lgC n + r1) = P
    lib_nat
  rw [<- sumL_bv, sumL_congr _ _ (fun o => (bv_mul _ _).symm) _, congrArg allBits hN, Found.Owf21.sumL_split,
    Found.Owf21.sumL_split]
  -- sum_hc sum_w sum_t
  rw [<- perm6 (fun a r z s zz u => sumL (fun y =>
    bv (Tg (enc (((JAT m G n a r ++ z) ++ (g0 ++ s)) ++ ((zz ++ u) ++ y)) (enc Wt [])))) (allBits d))]
  rw [congrArg allBits hsplit, Found.Owf21.sumL_split, sum_JAT]
  refine sumL_congr_mem _ _ _ (fun a ha => sumL_congr_mem _ _ _ (fun R hR => sumL_congr_mem _ _ _ (fun z hz => ?_)))
  have hhc : (JAT m G n a R ++ z).length = (n + 1) * n := by
    rw [Found.Owf140.lenB_app, len_JAT m G n a R (allBits_len _ a ha) (allBits_len _ R hR),
      allBits_len _ z hz, hsplit]
  rw [Found.Owf21.sumL_split]
  rw [sumL_congr_mem _ (fun g => bv (beqL g g0) * sumL (fun s => sumL (fun zz => sumL (fun u => sumL (fun y =>
      bv (Tg (enc (((JAT m G n a R ++ z) ++ (g ++ s)) ++ ((zz ++ u) ++ y)) (enc Wt [])))) (allBits d)) (allBits G))
      (allBits m)) (allBits r1)) _ (fun g hg => ?_)]
  · exact Found.Owf408.psum (lgC n) g0 hg0 (fun g => sumL (fun s => sumL (fun zz => sumL (fun u => sumL (fun y =>
      bv (Tg (enc (((JAT m G n a R ++ z) ++ (g ++ s)) ++ ((zz ++ u) ++ y)) (enc Wt [])))) (allBits d)) (allBits G))
      (allBits m)) (allBits r1))
  · rw [Found.Owf398.mul_inL]
    refine sumL_congr_mem _ _ _ (fun s _ => ?_)
    rw [Found.Owf21.sumL_split, Found.Owf21.sumL_split, Found.Owf398.mul_inL]
    refine sumL_congr_mem _ _ _ (fun zz _ => ?_)
    rw [Found.Owf398.mul_inL]
    refine sumL_congr_mem _ _ _ (fun u _ => ?_)
    rw [Found.Owf398.mul_inL]
    refine sumL_congr_mem _ _ _ (fun y _ => ?_)
    rw [oc_at n (lgC n) g0 _ g s _ hhc (allBits_len _ g hg)]

end Found.Owf412

#print axioms Found.Owf412.perm6
#print axioms Found.Owf412.sum_JAT
#print axioms Found.Owf412.len_JAT
#print axioms Found.Owf412.oc_at
#print axioms Found.Owf412.out_count
