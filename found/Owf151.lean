/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 151. found/Owf151 -- the generator inequality without the second hash, with the
  unbounded copy and hash laws (T332L, the hash law, 6).

  Owf114.gen_bound0 with CopyLaw and HashLaw replaced by Owf143.CopyLawU and Owf148.HashLawU
  (true in RMF), through Owf149.stepCU, under the same length bounds as Owf150.gen_boundU.
    * gen_bound0U: the inequality.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf150
import found.Owf114

namespace Found.Owf151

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
open Found.Owf83 (bl)
open Found.Owf87 (HardOn)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu PBu)
open Found.Owf101 (pwin)
open Found.Owf106 (stepB)
open Found.Owf108 (comb sum_lin0 regroup)
open Found.Owf114 (stepA0)
open Found.Owf143 (CopyLawU)
open Found.Owf148 (HashLawU)
open Found.Owf149 (stepCU)
open Found.Owf150 (sum_lin0M)

theorem gen_bound0U (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (LF : Nat -> Nat) (hF : forall n w, w.length = n -> (F w).length = LF n)
    (sg : Nat -> List Bool -> Bool)
    (huniq : forall n w w', w.length = n -> w'.length = n -> sg n w = true -> F w' = F w -> w' = w)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c c2 : PE)
    (hfl : forall x, (F x).length + (x.length + 1) <= pe c x.length)
    (hc : HardOn M encA F sg) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn c) (hhl : HashLawU M encA encSn c2)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 ee R T S T' : Nat),
      (t + 1) * pe c n <= pe c2 n -> m1 * ((t + 1) * (LF n + (n + 1))) <= pe c2 n -> m1 <= pe c2 n ->
      m1 * ((t + 1) * (LF n + (n + 1))) + m1 <= pe c n ->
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
  cases stepCU M encA F sg encPQn encSn c c2 hfl hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a t m1 ee R T S T' ht1 hs1 hm1 hsm hR hT hbig => ?_)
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
      exact sum_lin0M _ _ _ _ _ _ (fun s1 hs => by
        have l := allBits_len _ s1 hs
        exact hn0 n hn a t m1 s1 q ht1 (by rw [l]; exact hs1) hm1 (by rw [l]; exact hsm))
    have hC := sum_lin0 _ _ _ _ _ hC1 (allBits (0 * bl (n + n) (t + 1) + 0))
    rw [len_allBits, len_allBits] at hC
    -- step B
    have hB := stepB F n (LF n) (hF n) (sg n) (huniq n) m1 ee R T S T' (t + 1) hR hT hbig
      (allBits (0 * bl (n + n) (t + 1) + 0)) (fun q s1 y => acc M D (pe b n) (encA a ((s1 ++ y) ++ q)))
    rw [Found.Owf9.sumL_mulR, len_allBits] at hB
    have hfin := comb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hC hB
    exact hfin

end Found.Owf151

#print axioms Found.Owf151.gen_bound0U
