/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 398. found/Owf398 -- the first m hash bits of the all-uniform-tail hybrid are close
  to uniform on the layer (T332, Liu--Pass forward for general one-way functions, C2e (b5) 4).

  In hh 0 (Owf387) the hybrid seed h is cut (Owf374.sum_JA) into the m-chunk key a and the rest
  R; the test sees f x, s2, z, the seed JAT m G n a R (Owf390) and rT m x a ++ u.  For every
  fixed (s2, z, R, u) Owf397.fiber_lhlU replaces rT m x a by a uniform zz on the layer
  ql f n (jf n) (fibers above 2^(jf n) >= 2^m 2^(2e)); summing over (s2, z, R, u):
      hh 0 2^m 2^e <= sum_x [layer] sum_{s2,z,R,u} (I0 2^e + 2^(mn) 2^m) C,
  where I0 counts (a, zz) with the test true on uniform zz:
    * swap_mono, nest4_mulR, nest4_mulL, mul_in;
    * I1, I0, hy_split: HY as the sum of I1 over (R, u);
    * hh0_split: hh 0 = sum_x [layer] (sum_{s2,z,R,u} I1) C;
    * hh0_stat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf397

namespace Found.Owf398

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (sumL_mulL)
open Found.Owf364 (ql)
open Found.Owf374 (JA PA PA_JA sum_JA)
open Found.Owf375 (HY)
open Found.Owf387 (hh)
open Found.Owf390 (JAT JA_eq)

theorem swap_mono (A B : List Bool -> List Bool -> Nat) (X P : List (List Bool))
    (h : forall p, InL p P -> sumL (fun x => A x p) X <= sumL (fun x => B x p) X) :
    sumL (fun x => sumL (fun p => A x p) P) X <= sumL (fun x => sumL (fun p => B x p) P) X := by
  rw [sumL_swap (fun x p => A x p) P X, sumL_swap (fun x p => B x p) P X]
  exact sumL_mono _ _ _ h

theorem mul_in (g : List Bool -> Nat) (k : Nat) (A : List (List Bool)) : sumL g A * k = sumL (fun a => g a * k) A :=
  (sumL_mulR g k A).symm

theorem mul_inL (g : List Bool -> Nat) (k : Nat) (A : List (List Bool)) : k * sumL g A = sumL (fun a => k * g a) A :=
  (sumL_mulL g k A).symm

section
variable (f : List Bool -> List Bool) (n m G : Nat) (Tf : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool)

def I1 (x s2 z R u : List Bool) : Nat :=
  sumL (fun a => bv (Tf (f x) s2 z (JAT m G n a R) (rT m x a ++ u))) (allBits (m * n))

def I0 (x s2 z R u : List Bool) : Nat :=
  sumL (fun a => sumL (fun zz => bv (Tf (f x) s2 z (JAT m G n a R) (zz ++ u))) (allBits m)) (allBits (m * n))

theorem hy_split (x s2 z : List Bool) (hx : x.length = n) :
    HY (fun h v => Tf (f x) s2 z h v) x m G =
      sumL (fun R => sumL (fun u => I1 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n)) := by
  unfold HY
  rw [sum_JA x _ G m, hx]
  have e1 : forall a, InL a (allBits (m * n)) ->
      sumL (fun R => sumL (fun u => bv (Tf (f x) s2 z (JA m G x a R) (rT m x (PA m G x (JA m G x a R)) ++ u)))
        (allBits G)) (allBits (G * n)) =
      sumL (fun R => sumL (fun u => bv (Tf (f x) s2 z (JAT m G n a R) (rT m x a ++ u))) (allBits G))
        (allBits (G * n)) := by
    intro a ha
    have hal : a.length = m * x.length := by rw [allBits_len _ a ha, hx]
    refine sumL_congr_mem _ _ _ (fun R hR => ?_)
    have hRl : R.length = G * x.length := by rw [allBits_len _ R hR, hx]
    rw [PA_JA m G x a R hal hRl, JA_eq m G x a R hRl, hx]
  rw [sumL_congr_mem _ _ _ e1, sumL_swap]
  refine sumL_congr_mem _ _ _ (fun R _ => ?_)
  rw [sumL_swap]
  rfl

theorem hh0_split (jf : Nat -> Nat) (r1 zl C : Nat) :
    hh (fun x s2 z p v => Tf (f x) s2 z p v) (fun x => ql f n (jf n) (f x)) n r1 zl m G C 0 =
      sumL (fun x => bv (ql f n (jf n) (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I1 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n))) (allBits zl) * C) (allBits r1)) (allBits n) := by
  unfold hh
  refine sumL_congr_mem _ _ _ (fun x hx => ?_)
  refine congrArg (fun t => bv (ql f n (jf n) (f x)) * t) ?_
  refine sumL_congr_mem _ _ _ (fun s2 _ => ?_)
  refine congrArg (fun t => t * C) ?_
  refine sumL_congr_mem _ _ _ (fun z _ => ?_)
  exact hy_split f n m G Tf x s2 z (allBits_len n x hx)

theorem tri_mul (K : Nat) (g : List Bool -> List Bool -> List Bool -> Nat) (Z R U : List (List Bool)) :
    K * sumL (fun z => sumL (fun r => sumL (fun u => g z r u) U) R) Z =
      sumL (fun z => sumL (fun r => sumL (fun u => K * g z r u) U) R) Z := by
  rw [mul_inL]
  refine sumL_congr_mem _ _ _ (fun z _ => ?_)
  rw [mul_inL]
  refine sumL_congr_mem _ _ _ (fun r _ => ?_)
  exact mul_inL _ _ _

theorem hh0_stat (jf : Nat -> Nat) (r1 zl C e : Nat) (hjm : m + 2 * e <= jf n) :
    hh (fun x s2 z p v => Tf (f x) s2 z p v) (fun x => ql f n (jf n) (f x)) n r1 zl m G C 0 * pow2 m * pow2 e <=
      sumL (fun x => bv (ql f n (jf n) (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I0 f n m G Tf x s2 z R u * pow2 e + pow2 (m * n) * pow2 m) (allBits G)) (allBits (G * n))) (allBits zl) * C)
        (allBits r1)) (allBits n) := by
  rw [hh0_split, mul_in, mul_in]
  -- normal forms
  have eL : forall x, InL x (allBits n) ->
      bv (ql f n (jf n) (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I1 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n))) (allBits zl) * C) (allBits r1) * pow2 m * pow2 e =
      sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        (bv (ql f n (jf n) (f x)) * C * (pow2 m * pow2 e)) * I1 f n m G Tf x s2 z R u) (allBits G))
        (allBits (G * n))) (allBits zl)) (allBits r1) := by
    intro x _
    rw [mul_inL, mul_in, mul_in]
    refine sumL_congr_mem _ _ _ (fun s2 _ => ?_)
    rw [<- tri_mul]
    generalize sumL (fun z => sumL (fun r => sumL (fun u => I1 f n m G Tf x s2 z r u) (allBits G)) (allBits (G * n)))
      (allBits zl) = S3
    generalize bv (ql f n (jf n) (f x)) = B
    generalize pow2 m = P
    generalize pow2 e = E
    lib_nat
  have eR : forall x, InL x (allBits n) ->
      bv (ql f n (jf n) (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I0 f n m G Tf x s2 z R u * pow2 e + pow2 (m * n) * pow2 m) (allBits G)) (allBits (G * n))) (allBits zl) * C)
        (allBits r1) =
      sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        (bv (ql f n (jf n) (f x)) * C) * (I0 f n m G Tf x s2 z R u * pow2 e + pow2 (m * n) * pow2 m)) (allBits G))
        (allBits (G * n))) (allBits zl)) (allBits r1) := by
    intro x _
    rw [mul_inL]
    refine sumL_congr_mem _ _ _ (fun s2 _ => ?_)
    rw [<- tri_mul]
    generalize sumL (fun z => sumL (fun r => sumL (fun u => I0 f n m G Tf x s2 z r u * pow2 e + pow2 (m * n) * pow2 m)
      (allBits G)) (allBits (G * n))) (allBits zl) = S3
    generalize bv (ql f n (jf n) (f x)) = B
    lib_nat
  rw [sumL_congr_mem _ _ _ eL, sumL_congr_mem _ _ _ eR]
  refine swap_mono _ _ _ _ (fun s2 _ => ?_)
  refine swap_mono _ _ _ _ (fun z _ => ?_)
  refine swap_mono _ _ _ _ (fun R _ => ?_)
  refine swap_mono _ _ _ _ (fun u _ => ?_)
  have hK : forall x0, x0.length = n -> ql f n (jf n) (f x0) = true -> pow2 m * pow2 (2 * e) <= Found.Owf360.fib f n x0 :=
    fun x0 _ hq => by
      rw [<- Found.Owf5.pow2_add]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Found.Owf95.pow2_le _ _ hjm)
        (Found.Owf360.fib_low f n x0 (jf n) (Found.Owf364.lay_of f n (jf n) x0 hq)))
  have hL := Found.Owf397.fiber_lhlU f m n e (fun a y zz => Tf y s2 z (JAT m G n a R) (zz ++ u))
    (ql f n (jf n)) hK
  have hC := Nat.mul_le_mul_right C hL
  rw [mul_in, mul_in] at hC
  have e1 : forall x, (bv (ql f n (jf n) (f x)) * C * (pow2 m * pow2 e)) * I1 f n m G Tf x s2 z R u =
      bv (ql f n (jf n) (f x)) * (Found.Owf363.Rx f m n (fun a y zz => Tf y s2 z (JAT m G n a R) (zz ++ u)) x *
        pow2 m * pow2 e) * C := by
    intro x
    show _ = bv (ql f n (jf n) (f x)) * (I1 f n m G Tf x s2 z R u * pow2 m * pow2 e) * C
    generalize bv (ql f n (jf n) (f x)) = B
    generalize I1 f n m G Tf x s2 z R u = I
    generalize pow2 m = P
    generalize pow2 e = E
    lib_nat
  have e2 : forall x, (bv (ql f n (jf n) (f x)) * C) * (I0 f n m G Tf x s2 z R u * pow2 e + pow2 (m * n) * pow2 m) =
      bv (ql f n (jf n) (f x)) * (Found.Owf363.Ux f m n (fun a y zz => Tf y s2 z (JAT m G n a R) (zz ++ u)) x *
        pow2 e + pow2 (m * n) * pow2 m) * C := by
    intro x
    show _ = bv (ql f n (jf n) (f x)) * (I0 f n m G Tf x s2 z R u * pow2 e + pow2 (m * n) * pow2 m) * C
    generalize bv (ql f n (jf n) (f x)) = B
    generalize I0 f n m G Tf x s2 z R u * pow2 e + pow2 (m * n) * pow2 m = Y
    lib_nat
  rw [sumL_congr _ _ e1, sumL_congr _ _ e2]
  exact hC
end

end Found.Owf398

#print axioms Found.Owf398.swap_mono
#print axioms Found.Owf398.mul_in
#print axioms Found.Owf398.mul_inL
#print axioms Found.Owf398.hy_split
#print axioms Found.Owf398.hh0_split
#print axioms Found.Owf398.tri_mul
#print axioms Found.Owf398.hh0_stat
