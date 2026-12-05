/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 204. found/Owf204 -- the pseudo block bounds from HcLoc (T332L, plugging the laws, 4).

  Owf96.hc_dist_sig and Owf145.copy_dist_sigU with the pair (HardOn, PredLaw) replaced by
  Owf203.HcLoc, which Owf203.hcLoc_U gives from HardOn and the unbounded prediction law.
    * hc_dist_sigL, copy_dist_sigL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf203
import found.Owf145

namespace Found.Owf204

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL len_allBits)
open Found.Owf19 (ip)
open Found.Owf38 (cntH)
open Found.Owf39 (H hyb_full)
open Found.Owf40 (sumL_genI realB len_realB sumL_gen2)
open Found.Owf89 (gB uB)
open Found.Owf96 (cntVs idealS len_idealS split_H split_V)
open Found.Owf143 (CopyLawU)
open Found.Owf144 (sumL_congrM w_len)
open Found.Owf203 (HcLoc)

/-- The one-copy bound for the pseudo block. -/
theorem hc_dist_sigL (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hloc : HcLoc M encA f sg) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      cntH f (fun u => acc M D (pe b n) (encA a u)) n * 2 * (pe e n + 2) <=
        cntVs f (sg n) (fun u => acc M D (pe b n) (encA a u)) n * (pe e n + 2) + (pow2 n * pow2 n + pow2 n * pow2 n) := by
  cases hloc D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a => ?_)
    have h := hn0 n hn a
    rw [split_H f (sg n), split_V f (sg n)]
    generalize sumL (fun x => bv (sg n x) * sumL (gB (fun u => acc M D (pe b n) (encA a u)) (f x) x) (allBits n))
      (allBits n) = A at h ⊢
    generalize sumL (fun x => bv (!(sg n x)) * sumL (gB (fun u => acc M D (pe b n) (encA a u)) (f x) x) (allBits n))
      (allBits n) = B
    generalize sumL (fun x => bv (sg n x) * sumL (uB (fun u => acc M D (pe b n) (encA a u)) (f x)) (allBits n))
      (allBits n) = U at h ⊢
    generalize pe e n + 2 = E at h ⊢
    generalize pow2 n * pow2 n = Q at h ⊢
    have e1 : (A + B) * 2 * E = (A + A) * E + (B + B) * E := by lib_nat
    have e2 : (U + (B + B)) * E + (Q + Q) = U * E + Q * 2 + (B + B) * E := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add_right h _

/-- t + 1 copies of the pseudo block, from HcLoc and the unbounded copy law. -/
theorem copy_dist_sigL (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (c : PE)
    (hfl : forall x, (f x).length + (x.length + 1) <= pe c x.length)
    (hloc : HcLoc M encA f sg) (hcl : CopyLawU M encA encPQn c) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t : Nat),
      H (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealS f (sg n) n) (t + 1) 0 * (pe e n + 2) <=
        H (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealS f (sg n) n) 0 (t + 1) * (pe e n + 2) +
          (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) := by
  cases hcl D b with
  | intro D1 h1 =>
    cases h1 with
    | intro b1 h1 =>
      cases hc_dist_sigL M encA f sg hloc D1 b1 e with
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

end Found.Owf204

#print axioms Found.Owf204.hc_dist_sigL
#print axioms Found.Owf204.copy_dist_sigL
