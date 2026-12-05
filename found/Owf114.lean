/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 114. found/Owf114 -- the generator inequality without the second hash (m2 = 0): when the
  real source has little entropy left given its output (for instance f one-to-one) the second
  hash is dropped; step A becomes an identity (an empty hash against an empty uniform string)
  and steps C and B give the same inequality as piece 108 with no real-window term.
    * nil_len0, rT_zero: the empty hash;
    * stepA0: step A for m2 = 0;
    * gen_bound0: the inequality.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf113

namespace Found.Owf114

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL len_allBits)
open Found.Owf10 (sumL_congr)
open Found.Owf20 (rT)
open Found.Owf28 (PredLaw)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf83 (bl)
open Found.Owf87 (HardOn)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu PBu)
open Found.Owf101 (pwin)
open Found.Owf106 (stepB)
open Found.Owf107 (stepC)
open Found.Owf108 (comb sum_lin0 regroup)

theorem nil_len0 : forall l : List Bool, l.length = 0 -> l = []
  | [], _ => rfl
  | _ :: _, h => Nat.noConfusion h

theorem rT_zero (W s : List Bool) : rT 0 W s = [] :=
  nil_len0 _ (Found.Owf58.len_rT_ge 0 W s (by rw [Nat.zero_mul]; exact Nat.zero_le _))

theorem stepA0 (Ls B e : Nat) (Y : List Bool -> List Bool) (Dt : List Bool -> List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s1 => sumL (fun W => sumL (fun s => bv (Dt s1 (Y W) s (rT 0 W s))) (allBits (0 * B))) (allBits B))
        (allBits Ls) * pow2 0 * pow2 e <=
      sumL (fun s1 => sumL (fun W => sumL (fun s => sumL (fun z => bv (Dt s1 (Y W) s z)) (allBits 0))
          (allBits (0 * B))) (allBits B)) (allBits Ls) * pow2 e + 0 + 0 := by
  have e1 : sumL (fun s1 => sumL (fun W => sumL (fun s => bv (Dt s1 (Y W) s (rT 0 W s))) (allBits (0 * B))) (allBits B))
        (allBits Ls) =
      sumL (fun s1 => sumL (fun W => sumL (fun s => sumL (fun z => bv (Dt s1 (Y W) s z)) (allBits 0))
          (allBits (0 * B))) (allBits B)) (allBits Ls) :=
    sumL_congr _ _ (fun s1 => sumL_congr _ _ (fun W => sumL_congr _ _ (fun s => by
      show bv (Dt s1 (Y W) s (rT 0 W s)) = 0 + bv (Dt s1 (Y W) s [])
      rw [rT_zero, Nat.zero_add]) _) _) _
  rw [e1, Nat.add_zero]
  try rw [Nat.add_zero]
  show _ * 1 * pow2 e <= _
  rw [Nat.mul_one]
  exact Nat.le_refl _

theorem gen_bound0 (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (LF : Nat -> Nat) (hF : forall n w, w.length = n -> (F w).length = LF n)
    (sg : Nat -> List Bool -> Bool)
    (huniq : forall n w w', w.length = n -> w'.length = n -> sg n w = true -> F w' = F w -> w' = w)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardOn M encA F sg) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 ee R T S T' : Nat),
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      sumL (fun s1 => sumL (fun W => sumL (fun s => bv (acc M D (pe b n) (encA a
          ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ (s ++ rT 0 W s)))))
          (allBits (0 * bl (n + n) (t + 1)))) (allBits (bl (n + n) (t + 1))))
          (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) *
          pow2 (t + 1) * pow2 m1 * pow2 0 * (pe e n + 2) * pow2 ee * pow2 ee <=
        sumL (fun q => sumL (fun s1 => sumL (fun y => bv (acc M D (pe b n) (encA a ((s1 ++ y) ++ q))))
            (allBits m1)) (allBits (m1 * ((t + 1) * (LF n + (n + 1)))))) (allBits (0 * bl (n + n) (t + 1) + 0)) *
            pow2 (bl (n + (n + 1)) (t + 1)) * (pe e n + 2) * pow2 ee * pow2 ee +
          (pow2 (0 * bl (n + n) (t + 1) + 0) *
              (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 (bl (n + (n + 1)) (t + 1))) +
            pow2 (0 * bl (n + n) (t + 1) + 0) *
              (count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) *
                pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 ee)) * (pe e n + 2) * pow2 ee +
          pow2 (0 * bl (n + n) (t + 1) + 0) * (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)))) *
            pow2 m1 * pow2 ee * pow2 ee +
          (0 + 0) * pow2 (t + 1) * (pe e n + 2) * pow2 m1 * pow2 ee := by
  cases stepC M encA F sg encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a t m1 ee R T S T' hR hT hbig => ?_)
    -- step A is trivial without the second hash
    have hA := stepA0 (m1 * ((t + 1) * (LF n + (n + 1)))) (bl (n + n) (t + 1)) ee
      (Gt (RBu F n) (n + n) (t + 1))
      (fun s1 y s2 z => acc M D (pe b n) (encA a ((s1 ++ rT m1 y s1) ++ (s2 ++ z))))
    rw [regroup (fun s1 W q => acc M D (pe b n) (encA a ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ q)))
      (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) (allBits (bl (n + n) (t + 1))) (0 * bl (n + n) (t + 1)) 0]
      at hA
    -- step C, summed over q and s1
    have hC1 : forall q : List Bool,
        pow2 (t + 1) * sumL (fun s1 => sumL (fun W => bv (acc M D (pe b n) (encA a
            ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ q)))) (allBits (bl (n + n) (t + 1))))
            (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) * (pe e n + 2) <=
          sumL (fun s1 => sumL (fun W => bv (acc M D (pe b n) (encA a
            ((s1 ++ rT m1 (Gt (PBu F (sg n) n) (n + (n + 1)) (t + 1) W) s1) ++ q)))) (allBits (bl (n + (n + 1)) (t + 1))))
            (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) * (pe e n + 2) +
          count (fun _ => true) (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) *
            ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n))) := by
      intro q
      exact sum_lin0 _ _ _ _ _ (fun s1 => hn0 n hn a t m1 s1 q) _
    have hC := sum_lin0 _ _ _ _ _ hC1 (allBits (0 * bl (n + n) (t + 1) + 0))
    rw [len_allBits, len_allBits] at hC
    -- step B
    have hB := stepB F n (LF n) (hF n) (sg n) (huniq n) m1 ee R T S T' (t + 1) hR hT hbig
      (allBits (0 * bl (n + n) (t + 1) + 0)) (fun q s1 y => acc M D (pe b n) (encA a ((s1 ++ y) ++ q)))
    rw [Found.Owf9.sumL_mulR, len_allBits] at hB
    have hfin := comb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hC hB
    exact hfin

end Found.Owf114

#print axioms Found.Owf114.nil_len0
#print axioms Found.Owf114.rT_zero
#print axioms Found.Owf114.stepA0
#print axioms Found.Owf114.gen_bound0
