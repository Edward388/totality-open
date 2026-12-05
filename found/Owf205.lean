/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 205. found/Owf205 -- generator step C from HcLoc (T332L, plugging the laws, 5).

  Owf149.stepCU with (HardOn, PredLaw) replaced by Owf203.HcLoc.
    * stepCL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf204
import found.Owf149

namespace Found.Owf205

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL InL_app_inv allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf28 (PredLaw)
open Found.Owf39 (H pw sw cat)
open Found.Owf40 (realB rowF gen2 rowI genI)
open Found.Owf83 (bl)
open Found.Owf87 (HardOn)
open Found.Owf94 (Gt)
open Found.Owf96 (idealS)
open Found.Owf100 (RBu PBu)
open Found.Owf104 (H_real H_pseudo)
open Found.Owf140 (lenB_app)
open Found.Owf143 (CopyLawU)
open Found.Owf144 (w_len)
open Found.Owf148 (HashLawU)
open Found.Owf149 (InL_rowF InL_gen2 InL_rowI InL_genI realB_len idealS_len zero_mul' pw_len sw_len H_extB)
open Found.Owf203 (HcLoc)

theorem stepCL (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c c2 : PE)
    (hfl : forall x, (F x).length + (x.length + 1) <= pe c x.length)
    (hloc : HcLoc M encA F sg) (hcl : CopyLawU M encA encPQn c) (hhl : HashLawU M encA encSn c2)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 : Nat) (s1 q : List Bool),
      (t + 1) * pe c n <= pe c2 n -> s1.length <= pe c2 n -> m1 <= pe c2 n -> s1.length + m1 <= pe c n ->
      pow2 (t + 1) * sumL (fun W => bv (acc M D (pe b n) (encA a ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ q))))
          (allBits (bl (n + n) (t + 1))) * (pe e n + 2) <=
        sumL (fun W => bv (acc M D (pe b n) (encA a ((s1 ++ rT m1 (Gt (PBu F (sg n) n) (n + (n + 1)) (t + 1) W) s1) ++ q))))
            (allBits (bl (n + (n + 1)) (t + 1))) * (pe e n + 2) +
          (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) := by
  cases hcl D b with
  | intro D1 h1 =>
    cases h1 with
    | intro b1 h1 =>
      cases hhl D1 b1 with
      | intro D2 h2 =>
        cases h2 with
        | intro b2 h2 =>
          cases Found.Owf204.copy_dist_sigL M encA F sg encPQn c hfl hloc hcl D2 b2 e with
          | intro n0 hn0 =>
            refine Exists.intro n0 (fun n hn a t m1 s1 q ht hs hm hsm => ?_)
            have cc := hn0 n hn (encSn n m1 s1 (encPQn n [] q a)) t
            have hd : forall w, w.length <= (t + 1) * pe c n ->
                acc M D2 (pe b2 n) (encA (encSn n m1 s1 (encPQn n [] q a)) w) =
                  acc M D (pe b n) (encA a ((s1 ++ rT m1 w s1) ++ q)) := by
              intro w hw
              have hl1 : (s1 ++ rT m1 w s1).length <= pe c n := by
                rw [lenB_app]
                exact Nat.le_trans (Nat.add_le_add_left (Found.Owf146.len_rT_le m1 w s1) _) hsm
              exact (h2 n m1 s1 (encPQn n [] q a) w hs hm (Nat.le_trans hw ht)).trans
                (h1 n [] q a (s1 ++ rT m1 w s1) hl1)
            have hS := realB_len F c hfl n
            have hI := idealS_len F c hfl (sg n) n
            have hd1 : forall w, w.length <= (t + 1) * pe c n + 0 * pe c n ->
                acc M D2 (pe b2 n) (encA (encSn n m1 s1 (encPQn n [] q a)) w) =
                  acc M D (pe b n) (encA a ((s1 ++ rT m1 w s1) ++ q)) := fun w hw =>
              hd w (by rw [zero_mul', Nat.add_zero] at hw; exact hw)
            have hd2 : forall w, w.length <= 0 * pe c n + (t + 1) * pe c n ->
                acc M D2 (pe b2 n) (encA (encSn n m1 s1 (encPQn n [] q a)) w) =
                  acc M D (pe b n) (encA a ((s1 ++ rT m1 w s1) ++ q)) := fun w hw =>
              hd w (by rw [zero_mul', Nat.zero_add] at hw; exact hw)
            rw [H_extB _ _ _ _ (t + 1) 0 (pe c n) hS hI hd1, H_extB _ _ _ _ 0 (t + 1) (pe c n) hS hI hd2,
              H_real, H_pseudo] at cc
            exact cc

end Found.Owf205

#print axioms Found.Owf205.stepCL
