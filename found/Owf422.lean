/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 422. found/Owf422 -- the second hash replaced by a uniform string, with the hash
  seed z (T332, Liu--Pass forward for general one-way functions, B6-f 5).

  Owf402 with the seed of the second hash in z (generator Gz): Tf y s2 z h v = Tq s2 z h v
  (rT d y z), z of length d L + q.  For every (s2, R, u, a, zz) Owf401.hash_ql over z, lifted
  four times (Owf401.lift), then summed over s2:
      (sum_x [layer] sum_{s2,z,R,u} I0) 2^d 2^e
        <= sum_{s2,z,R,u,a,zz} sum_y [Tq s2 z (JAT a R) (zz ++ u) y] K 2^e
           + sum_{s2,R,u,a,zz} 2^q 2^(dL) 2^d K.
    * uni_baseZ, uni_liftZ, reorderZ, uni_I0Z.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf421

namespace Found.Owf422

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
variable (f : List Bool -> List Bool) (n m G L j d e q : Nat)
  (Tf : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool)
  (Tq : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool)

theorem uni_baseZ (hlf : forall x, x.length = n -> (f x).length = L)
    (hT : forall y s2 z h v, Tf y s2 z h v = Tq s2 z h v (rT d y z))
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n))
    (s2 h v : List Bool) :
    sumL (fun z => sumL (fun x => bv (ql f n j (f x)) * bv (Tf (f x) s2 z h v)) (allBits n)) (allBits (d * L + q)) *
        (pow2 d * pow2 e) <=
      sumL (fun z => sumL (fun y => bv (Tq s2 z h v y)) (allBits d) *
          (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits (d * L + q)) +
        pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n)) := by
  have h0 := hash_ql f n L j d e q hlf hK (fun z y => Tq s2 z h v y)
  refine Nat.le_trans (Nat.le_of_eq ?_) h0
  refine congrArg (fun t => t * (pow2 d * pow2 e)) (sumL_congr _ _ (fun z => sumL_congr _ _ (fun x => ?_) _) _)
  rw [hT]

theorem uni_liftZ (hlf : forall x, x.length = n -> (f x).length = L)
    (hT : forall y s2 z h v, Tf y s2 z h v = Tq s2 z h v (rT d y z))
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n)) (s2 : List Bool) :
    sumL (fun z => sumL (fun x => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        bv (ql f n j (f x)) * bv (Tf (f x) s2 z (JAT m G n a R) (zz ++ u))) (allBits m)) (allBits (m * n)))
        (allBits G)) (allBits (G * n))) (allBits n)) (allBits (d * L + q)) * (pow2 d * pow2 e) <=
      sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
          sumL (fun y => bv (Tq s2 z (JAT m G n a R) (zz ++ u) y)) (allBits d) *
            (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits (d * L + q)) +
        sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ =>
          pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n))) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n)) :=
  lift _ _ _ _ _ _ _ (fun R _ => lift _ _ _ _ _ _ _ (fun u _ =>
    lift _ _ _ _ _ _ _ (fun a _ => lift _ _ _ _ _ _ _ (fun zz _ =>
      uni_baseZ f n L j d e q Tf Tq hlf hT hK s2 (JAT m G n a R) (zz ++ u)))))

theorem reorderZ (r1 zl : Nat) :
    sumL (fun x => bv (ql f n j (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I0 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n))) (allBits zl)) (allBits r1)) (allBits n) =
      sumL (fun s2 => sumL (fun z => sumL (fun x => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
        bv (ql f n j (f x)) * bv (Tf (f x) s2 z (JAT m G n a R) (zz ++ u))) (allBits m)) (allBits (m * n)))
        (allBits G)) (allBits (G * n))) (allBits n)) (allBits zl)) (allBits r1) := by
  rw [Found.Owf402.reorder f n m G j zl Tf r1]
  exact sumL_congr _ _ (fun s2 => sumL_swap _ _ _) _

theorem uni_I0Z (r1 : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hT : forall y s2 z h v, Tf y s2 z h v = Tq s2 z h v (rT d y z))
    (hK : pow2 d * pow2 (j + 1) * pow2 (2 * e) <= count (fun x => ql f n j (f x)) (allBits n)) :
    sumL (fun x => bv (ql f n j (f x)) * sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u =>
        I0 f n m G Tf x s2 z R u) (allBits G)) (allBits (G * n))) (allBits (d * L + q))) (allBits r1)) (allBits n) *
        (pow2 d * pow2 e) <=
      sumL (fun s2 => sumL (fun z => sumL (fun R => sumL (fun u => sumL (fun a => sumL (fun zz =>
          sumL (fun y => bv (Tq s2 z (JAT m G n a R) (zz ++ u) y)) (allBits d) *
            (count (fun x => ql f n j (f x)) (allBits n) * pow2 e)) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits (d * L + q))) (allBits r1) +
        sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ => sumL (fun _ =>
          pow2 q * (pow2 (d * L) * pow2 d * count (fun x => ql f n j (f x)) (allBits n))) (allBits m)) (allBits (m * n)))
          (allBits G)) (allBits (G * n))) (allBits r1) := by
  rw [reorderZ f n m G j Tf r1 (d * L + q), <- Found.Owf9.sumL_mulR, <- Found.Owf9.sumL_add]
  exact Found.Owf296.sumL_le _ _ _ (fun s2 _ => uni_liftZ f n m G L j d e q Tf Tq hlf hT hK s2)

end

end Found.Owf422

#print axioms Found.Owf422.uni_baseZ
#print axioms Found.Owf422.uni_liftZ
#print axioms Found.Owf422.reorderZ
#print axioms Found.Owf422.uni_I0Z
