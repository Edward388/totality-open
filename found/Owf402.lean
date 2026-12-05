/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 402. found/Owf402 -- the second hash in the uniform-key hybrid replaced by a uniform
  string (T332, Liu--Pass forward for general one-way functions, C2e (b5) 5).

  After Owf398 the test sees Tf (f x) s2 z (JAT a R) (zz ++ u), and through Owf395.Tb_val the
  value f x only enters as rT d (f x) s2: Tf y s2 z h v = Tq s2 z h v (rT d y s2).  Applying
  Owf401.hash_ql for every (z, R, u, a, zz) and Owf401.lift five times, with seeds of length
  d L + q, K = #layer and 2^d 2^(j+1) 2^(2e) <= K:
      (sum_x [layer] sum_{s2,z,R,u} I0) 2^d 2^e
        <= sum_{s2,z,R,u,a,zz} sum_y [Tq s2 z (JAT a R) (zz ++ u) y] K 2^e
           + sum_{z,R,u,a,zz} 2^q 2^(dL) 2^d K:
    * uni_base, uni_lift: the bound in the order (s2, x, z, R, u, a, zz);
    * push5, reorder: the I0 sum of Owf398 in that order;
    * uni_I0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf401

namespace Found.Owf402

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf364 (ql)
open Found.Owf390 (JAT)
open Found.Owf398 (I0 mul_inL)
open Found.Owf401 (lift hash_ql)

section
variable (f : List Bool -> List Bool) (n m G L j d e q zl : Nat)
  (Tf : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool)
  (Tq : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool)

theorem uni_base (hlf : forall x, x.length = n -> (f x).length = L)
    (hT : forall y s2 z h v, Tf y s2 z h v = Tq s2 z h v (rT d y s2))
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n))
    (z h v : List Bool) :
    sumL (fun s => sumL (fun x => bv (ql f n j (f x)) * bv (Tf (f x) s z h v)) (allBits n)) (allBits (d * L + q)) *
        (pow2 d * pow2 e) <=
      sumL (fun s => sumL (fun y => bv (Tq s z h v y)) (allBits d) *
          (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits (d * L + q)) +
        pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n)) := by
  have h0 := hash_ql f n L j d e q hlf hK (fun s y => Tq s z h v y)
  refine Nat.le_trans (Nat.le_of_eq ?_) h0
  refine congrArg (fun t => t * (pow2 d * pow2 e)) (sumL_congr _ _ (fun s => sumL_congr _ _ (fun x => ?_) _) _)
  rw [hT]

theorem uni_lift (hlf : forall x, x.length = n -> (f x).length = L)
    (hT : forall y s2 z h v, Tf y s2 z h v = Tq s2 z h v (rT d y s2))
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n)) :
    sumL (fun s => sumL (fun x => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        bv (ql f n j (f x)) * bv (Tf (f x) s z (JAT m G n a R) (zz ++ u))) (allBits m)) (allBits (m * n)))
        (allBits G)) (allBits (G * n))) (allBits zl)) (allBits n)) (allBits (d * L + q)) * (pow2 d * pow2 e) <=
      sumL (fun s => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
          sumL (fun y => bv (Tq s z (JAT m G n a R) (zz ++ u) y)) (allBits d) *
            (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits zl)) (allBits (d * L + q)) +
        sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ =>
          pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n))) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits zl) :=
  lift _ _ _ _ _ _ _ (fun z _ => lift _ _ _ _ _ _ _ (fun R _ => lift _ _ _ _ _ _ _ (fun u _ =>
    lift _ _ _ _ _ _ _ (fun a _ => lift _ _ _ _ _ _ _ (fun zz _ =>
      uni_base f n L j d e q Tf Tq hlf hT hK z (JAT m G n a R) (zz ++ u))))))

theorem push5 (x s2 : List Bool) :
    bv (ql f n j (f x)) * sumL (fun z => sumL (fun R => sumL (fun u => I0 f n m G Tf x s2 z R u) (allBits G))
        (allBits (G * n))) (allBits zl) =
      sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        bv (ql f n j (f x)) * bv (Tf (f x) s2 z (JAT m G n a R) (zz ++ u))) (allBits m)) (allBits (m * n)))
        (allBits G)) (allBits (G * n))) (allBits zl) := by
  rw [mul_inL]
  refine sumL_congr _ _ (fun z => ?_) _
  rw [mul_inL]
  refine sumL_congr _ _ (fun R => ?_) _
  rw [mul_inL]
  refine sumL_congr _ _ (fun u => ?_) _
  unfold I0
  rw [mul_inL]
  refine sumL_congr _ _ (fun a => ?_) _
  exact mul_inL _ _ _

theorem reorder (r1 : Nat) :
    sumL (fun x => bv (ql f n j (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I0 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n))) (allBits zl)) (allBits r1)) (allBits n) =
      sumL (fun s2 => sumL (fun x => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        bv (ql f n j (f x)) * bv (Tf (f x) s2 z (JAT m G n a R) (zz ++ u))) (allBits m)) (allBits (m * n)))
        (allBits G)) (allBits (G * n))) (allBits zl)) (allBits n)) (allBits r1) := by
  rw [sumL_congr _ _ (fun x => mul_inL _ _ _) _, sumL_swap]
  exact sumL_congr _ _ (fun s2 => sumL_congr _ _ (fun x => push5 f n m G j zl Tf x s2) _) _

theorem uni_I0 (hlf : forall x, x.length = n -> (f x).length = L)
    (hT : forall y s2 z h v, Tf y s2 z h v = Tq s2 z h v (rT d y s2))
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n)) :
    sumL (fun x => bv (ql f n j (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I0 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n))) (allBits zl)) (allBits (d * L + q))) (allBits n) *
        (pow2 d * pow2 e) <=
      sumL (fun s => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
          sumL (fun y => bv (Tq s z (JAT m G n a R) (zz ++ u) y)) (allBits d) *
            (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits zl)) (allBits (d * L + q)) +
        sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ =>
          pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n))) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits zl) := by
  rw [reorder f n m G j zl Tf (d * L + q)]
  exact uni_lift f n m G L j d e q zl Tf Tq hlf hT hK

end

end Found.Owf402

#print axioms Found.Owf402.uni_base
#print axioms Found.Owf402.uni_lift
#print axioms Found.Owf402.push5
#print axioms Found.Owf402.reorder
#print axioms Found.Owf402.uni_I0
