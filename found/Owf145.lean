/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 145. found/Owf145 -- t copies of the pseudo block with the unbounded copy law
  (T332L, the rearrangement laws, 7).

  Owf96.copy_dist_sig with CopyLaw replaced by Owf143.CopyLawU (true in RMF): only the middle
  block f x ++ (r ++ [c]) needs |f x| + |x| + 1 <= pe c |x|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf144
import found.Owf96

namespace Found.Owf145

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf19 (ip)
open Found.Owf28 (PredLaw)
open Found.Owf38 (cntH)
open Found.Owf39 (H hyb_full)
open Found.Owf40 (sumL_genI realB len_realB sumL_gen2)
open Found.Owf87 (HardOn)
open Found.Owf96 (cntVs idealS len_idealS hc_dist_sig)
open Found.Owf143 (CopyLawU)
open Found.Owf144 (sumL_congrM w_len)

theorem copy_dist_sigU (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (c : PE)
    (hfl : forall x, (f x).length + (x.length + 1) <= pe c x.length)
    (hc : HardOn M encA f sg) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn c) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t : Nat),
      H (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealS f (sg n) n) (t + 1) 0 * (pe e n + 2) <=
        H (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealS f (sg n) n) 0 (t + 1) * (pe e n + 2) +
          (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) := by
  cases hcl D b with
  | intro D1 h1 =>
    cases h1 with
    | intro b1 h1 =>
      cases hc_dist_sig M encA f sg hc hl D1 b1 e with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn a t => ?_)
        have hp : forall p q : List Bool,
            sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (realB f n) * 2 * (pe e n + 2) <=
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (idealS f (sg n) n) * (pe e n + 2) +
                (pow2 n * pow2 n + pow2 n * pow2 n) := by
          intro p q
          have h := hn0 n hn (encPQn n p q a)
          have eR : cntH f (fun u => acc M D1 (pe b1 n) (encA (encPQn n p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (realB f n) := by
            rw [realB, sumL_gen2]
            refine sumL_congrM _ _ (allBits n) (fun x hx => sumL_congrM _ _ (allBits n) (fun r hr => ?_))
            show bv (acc M D1 (pe b1 n) (encA (encPQn n p q a) (f x ++ (r ++ [ip x r])))) = _
            rw [h1 n p q a _ (w_len f c hfl n x r _ (Found.Pnp8.allBits_len n x hx) (Found.Pnp8.allBits_len n r hr))]
          have eI : cntVs f (sg n) (fun u => acc M D1 (pe b1 n) (encA (encPQn n p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (idealS f (sg n) n) := by
            rw [idealS, sumL_genI]
            refine sumL_congrM _ _ (allBits n) (fun x hx => sumL_congrM _ _ (allBits n) (fun r hr => ?_))
            show bv (acc M D1 (pe b1 n) (encA (encPQn n p q a) (f x ++ (r ++ [cond (sg n x) false (ip x r)])))) +
              bv (acc M D1 (pe b1 n) (encA (encPQn n p q a) (f x ++ (r ++ [cond (sg n x) true (ip x r)])))) = _
            rw [h1 n p q a _ (w_len f c hfl n x r _ (Found.Pnp8.allBits_len n x hx) (Found.Pnp8.allBits_len n r hr)),
              h1 n p q a _ (w_len f c hfl n x r _ (Found.Pnp8.allBits_len n x hx) (Found.Pnp8.allBits_len n r hr))]
          rw [eR, eI] at h
          exact h
        have hfull := hyb_full (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealS f (sg n) n) (pe e n + 2)
          (pow2 n * pow2 n + pow2 n * pow2 n) hp (by rw [len_idealS, len_realB]) t
        rw [len_realB] at hfull
        exact hfull

end Found.Owf145

#print axioms Found.Owf145.copy_dist_sigU
