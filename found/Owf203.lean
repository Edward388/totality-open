/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 203. found/Owf203 -- the localized hard-core bit with the unbounded prediction law
  (T332L, plugging the laws, 3).

  Owf89.hc_loc with Owf28.PredLaw replaced by Owf167.PredLawU (true in RMN for every bound):
  the predictor is used on f x ++ r with |x| = |r| = n, so |f x| + n <= pe c n suffices; the
  predictor advice is encPn n b0 a in place of b0 :: a.
    * HcLoc: the conclusion as a proposition; hc_locU, hcLoc_of, hcLoc_U.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf89
import found.Owf167
import found.Owf144

namespace Found.Owf203

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv)
open Found.Owf19 (ip)
open Found.Owf26 (corrX)
open Found.Owf27 (predBit predX)
open Found.Owf87 (HardOn)
open Found.Owf89 (cB uB gB sig_id loc_ar)
open Found.Owf144 (sumL_congrM)
open Found.Owf167 (PredLawU)

/-- The conclusion of the localized hard-core bit, as a proposition. -/
def HcLoc (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) : Prop :=
  forall (D : M.Prog) (b e : PE), Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      (sumL (fun x => bv (sg n x) * sumL (gB (fun u => acc M D (pe b n) (encA a u)) (f x) x) (allBits n)) (allBits n) +
        sumL (fun x => bv (sg n x) * sumL (gB (fun u => acc M D (pe b n) (encA a u)) (f x) x) (allBits n)) (allBits n)) *
          (pe e n + 2) <=
        sumL (fun x => bv (sg n x) * sumL (uB (fun u => acc M D (pe b n) (encA a u)) (f x)) (allBits n)) (allBits n) *
          (pe e n + 2) + pow2 n * pow2 n * 2

/-- The localized bit fools distinguishers on its part. -/
theorem hc_locU (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hc : HardOn M encA f sg)
    (encPn : Nat -> Bool -> List Bool -> List Bool) (c : PE)
    (hfl : forall n x, x.length = n -> (f x).length + n <= pe c n)
    (hl : PredLawU M encA encPn c) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      (sumL (fun x => bv (sg n x) * sumL (gB (fun u => acc M D (pe b n) (encA a u)) (f x) x) (allBits n)) (allBits n) +
        sumL (fun x => bv (sg n x) * sumL (gB (fun u => acc M D (pe b n) (encA a u)) (f x) x) (allBits n)) (allBits n)) *
          (pe e n + 2) <=
        sumL (fun x => bv (sg n x) * sumL (uB (fun u => acc M D (pe b n) (encA a u)) (f x)) (allBits n)) (allBits n) *
          (pe e n + 2) + pow2 n * pow2 n * 2 := by
  cases hl D b with
  | intro P hP =>
    cases hP with
    | intro eP hP =>
      let eH : PE := .add eP e
      have hmono : forall n, pe eP n <= pe eH n := fun n => Nat.le_add_right _ _
      cases hc P eH with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn a => ?_)
        let d : List Bool -> Bool := fun u => acc M D (pe b n) (encA a u)
        have hC : forall b0 : Bool,
            sumL (fun x => bv (sg n x) * corrX n (predX M encA f P eH n (encPn n b0 a) x) x) (allBits n) =
              sumL (fun x => bv (sg n x) * sumL (fun r => bv (cB d (f x) x r b0)) (allBits n)) (allBits n) := by
          intro b0
          refine sumL_congrM _ _ (allBits n) (fun x hxm => ?_)
          refine congrArg (fun t => bv (sg n x) * t) ?_
          show count (fun r => !(xb (predBit (M.run P (pe eH n) (encA (encPn n b0 a) (f x ++ r)))) (ip x r))) (allBits n) = _
          rw [← sumL_bv]
          refine sumL_congrM _ _ (allBits n) (fun r hrm => ?_)
          have hlen : (f x ++ r).length <= pe c n := by
            rw [Found.Owf37.len_app, allBits_len n r hrm]
            exact hfl n x (allBits_len n x hxm)
          exact congrArg (fun t => bv (!(xb t (ip x r)))) (hP eH hmono n a b0 (f x) r hlen)
        have h0 := hn0 n hn (encPn n false a)
        have h1 := hn0 n hn (encPn n true a)
        rw [hC false] at h0
        rw [hC true] at h1
        have hs := sig_id n (sg n) d f
        have hE : pe e n + 2 <= pe eH n + 2 := Nat.add_le_add_right (Nat.le_add_left _ _) 2
        exact loc_ar _ _ _ _ _ _ _ _ _ hs h0 h1 hE

/-- HcLoc from the abstract prediction law (Owf89). -/
theorem hcLoc_of (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hc : HardOn M encA f sg) (hl : Found.Owf28.PredLaw M encA) :
    HcLoc M encA f sg :=
  fun D b e => Found.Owf89.hc_loc M encA f sg hc hl D b e

/-- HcLoc from the unbounded prediction law. -/
theorem hcLoc_U (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hc : HardOn M encA f sg)
    (encPn : Nat -> Bool -> List Bool -> List Bool) (c : PE)
    (hfl : forall n x, x.length = n -> (f x).length + n <= pe c n)
    (hl : PredLawU M encA encPn c) : HcLoc M encA f sg :=
  fun D b e => hc_locU M encA f sg hc encPn c hfl hl D b e

end Found.Owf203

#print axioms Found.Owf203.hc_locU
#print axioms Found.Owf203.hcLoc_of
#print axioms Found.Owf203.hcLoc_U
