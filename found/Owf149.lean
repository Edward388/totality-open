/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 149. found/Owf149 -- generator step C with the unbounded copy and hash laws
  (T332L, the hash law, 4).

  Owf107.stepC with CopyLaw and HashLaw replaced by Owf143.CopyLawU and Owf148.HashLawU (both
  true in RMF). The laws now need length bounds, so the hybrid sums are rewritten only on their
  members:
    * InL_rowF, InL_gen2, InL_rowI, InL_genI: members of the block lists;
    * realB_len, idealS_len: blocks are at most pe c n long when |f x| + |x| + 1 <= pe c |x|;
    * pw_len, sw_len: i blocks are at most i * B long;
    * H_extB: the hybrid count only depends on the test at strings of length <= i B + j B;
    * stepCU: the conclusion of stepC, for (t + 1) pe c n <= pe c2 n, |s1|, m1 <= pe c2 n and
      |s1| + m1 <= pe c n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf148
import found.Owf145
import found.Owf107

namespace Found.Owf149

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

/-! ## Members of the block lists -/

theorem InL_rowF (F : List Bool -> List Bool -> List Bool) (x u : List Bool) : forall B : List (List Bool),
    InL u (rowF F x B) -> Exists fun r => InL r B /\ u = F x r
  | [], h => False.elim h
  | r :: B, h => by
    cases h with
    | inl e => exact Exists.intro r (And.intro (Or.inl rfl) e)
    | inr h =>
      cases InL_rowF F x u B h with
      | intro r' hr => exact Exists.intro r' (And.intro (Or.inr hr.1) hr.2)

theorem InL_gen2 (F : List Bool -> List Bool -> List Bool) (B : List (List Bool)) (u : List Bool) :
    forall A : List (List Bool), InL u (gen2 F B A) -> Exists fun x => Exists fun r => InL x A /\ InL r B /\ u = F x r
  | [], h => False.elim h
  | x :: A, h => by
    cases InL_app_inv u (gen2 F B A) (rowF F x B) h with
    | inl h1 =>
      cases InL_rowF F x u B h1 with
      | intro r hr => exact Exists.intro x (Exists.intro r (And.intro (Or.inl rfl) hr))
    | inr h2 =>
      cases InL_gen2 F B u A h2 with
      | intro x' h' =>
        cases h' with
        | intro r hr => exact Exists.intro x' (Exists.intro r (And.intro (Or.inr hr.1) hr.2))

theorem InL_rowI (F : List Bool -> List Bool -> Bool -> List Bool) (x u : List Bool) : forall B : List (List Bool),
    InL u (rowI F x B) -> Exists fun r => Exists fun c => InL r B /\ u = F x r c
  | [], h => False.elim h
  | r :: B, h => by
    cases h with
    | inl e => exact Exists.intro r (Exists.intro false (And.intro (Or.inl rfl) e))
    | inr h =>
      cases h with
      | inl e => exact Exists.intro r (Exists.intro true (And.intro (Or.inl rfl) e))
      | inr h =>
        cases InL_rowI F x u B h with
        | intro r' h' =>
          cases h' with
          | intro c hc => exact Exists.intro r' (Exists.intro c (And.intro (Or.inr hc.1) hc.2))

theorem InL_genI (F : List Bool -> List Bool -> Bool -> List Bool) (B : List (List Bool)) (u : List Bool) :
    forall A : List (List Bool), InL u (genI F B A) ->
      Exists fun x => Exists fun r => Exists fun c => InL x A /\ InL r B /\ u = F x r c
  | [], h => False.elim h
  | x :: A, h => by
    cases InL_app_inv u (genI F B A) (rowI F x B) h with
    | inl h1 =>
      cases InL_rowI F x u B h1 with
      | intro r h' =>
        cases h' with
        | intro c hc => exact Exists.intro x (Exists.intro r (Exists.intro c (And.intro (Or.inl rfl) hc)))
    | inr h2 =>
      cases InL_genI F B u A h2 with
      | intro x' h' =>
        cases h' with
        | intro r h'' =>
          cases h'' with
          | intro c hc => exact Exists.intro x' (Exists.intro r (Exists.intro c (And.intro (Or.inr hc.1) hc.2)))

theorem realB_len (f : List Bool -> List Bool) (c : PE) (hfl : forall x, (f x).length + (x.length + 1) <= pe c x.length)
    (n : Nat) (u : List Bool) (hu : InL u (realB f n)) : u.length <= pe c n := by
  cases InL_gen2 _ _ u _ hu with
  | intro x h =>
    cases h with
    | intro r hr =>
      rw [hr.2.2]
      exact w_len f c hfl n x r _ (allBits_len n x hr.1) (allBits_len n r hr.2.1)

theorem idealS_len (f : List Bool -> List Bool) (c : PE) (hfl : forall x, (f x).length + (x.length + 1) <= pe c x.length)
    (s : List Bool -> Bool) (n : Nat) (u : List Bool) (hu : InL u (idealS f s n)) : u.length <= pe c n := by
  cases InL_genI _ _ u _ hu with
  | intro x h =>
    cases h with
    | intro r h =>
      cases h with
      | intro cc hr =>
        rw [hr.2.2]
        exact w_len f c hfl n x r _ (allBits_len n x hr.1) (allBits_len n r hr.2.1)

/-! ## Lengths of block strings -/

theorem zero_mul' : forall B : Nat, 0 * B = 0
  | 0 => rfl
  | B + 1 => zero_mul' B

theorem pw_len (S : List (List Bool)) (B : Nat) (hS : forall u, InL u S -> u.length <= B) :
    forall (i : Nat) (u : List Bool), InL u (pw S i) -> u.length <= i * B
  | 0, u, h => by
    cases h with
    | inl e => rw [e]; exact Nat.zero_le _
    | inr h => exact False.elim h
  | i + 1, u, h => by
    cases Found.Owf41.InL_cat u S (pw S i) h with
    | intro z h' =>
      cases h' with
      | intro q hq =>
        rw [hq.2.2, lenB_app, Nat.succ_mul]
        exact Nat.add_le_add (pw_len S B hS i z hq.1) (hS q hq.2.1)

theorem sw_len (I : List (List Bool)) (B : Nat) (hI : forall u, InL u I -> u.length <= B) :
    forall (j : Nat) (u : List Bool), InL u (sw I j) -> u.length <= j * B
  | 0, u, h => by
    cases h with
    | inl e => rw [e]; exact Nat.zero_le _
    | inr h => exact False.elim h
  | j + 1, u, h => by
    cases Found.Owf41.InL_cat u (sw I j) I h with
    | intro z h' =>
      cases h' with
      | intro q hq =>
        rw [hq.2.2, lenB_app, Nat.succ_mul, Nat.add_comm (j * B) B]
        exact Nat.add_le_add (hI z hq.1) (sw_len I B hI j q hq.2.1)

theorem H_extB (d d' : List Bool -> Bool) (S I : List (List Bool)) (i j B : Nat)
    (hS : forall u, InL u S -> u.length <= B) (hI : forall u, InL u I -> u.length <= B)
    (hd : forall w, w.length <= i * B + j * B -> d w = d' w) : H d S I i j = H d' S I i j := by
  show pow2 i * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (sw I j)) (pw S i) =
    pow2 i * sumL (fun p => sumL (fun q => bv (d' (p ++ q))) (sw I j)) (pw S i)
  refine congrArg (fun z => pow2 i * z) (sumL_congr_mem _ _ (pw S i) (fun p hp => sumL_congr_mem _ _ (sw I j) (fun q hq => ?_)))
  refine congrArg bv (hd (p ++ q) ?_)
  rw [lenB_app]
  exact Nat.add_le_add (pw_len S B hS i p hp) (sw_len I B hI j q hq)

/-! ## Step C -/

theorem stepCU (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encSn : Nat -> Nat -> List Bool -> List Bool -> List Bool) (c c2 : PE)
    (hfl : forall x, (F x).length + (x.length + 1) <= pe c x.length)
    (hc : HardOn M encA F sg) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn c) (hhl : HashLawU M encA encSn c2)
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
          cases Found.Owf145.copy_dist_sigU M encA F sg encPQn c hfl hc hl hcl D2 b2 e with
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

end Found.Owf149

#print axioms Found.Owf149.InL_rowF
#print axioms Found.Owf149.InL_gen2
#print axioms Found.Owf149.InL_rowI
#print axioms Found.Owf149.InL_genI
#print axioms Found.Owf149.realB_len
#print axioms Found.Owf149.idealS_len
#print axioms Found.Owf149.zero_mul'
#print axioms Found.Owf149.pw_len
#print axioms Found.Owf149.sw_len
#print axioms Found.Owf149.H_extB
#print axioms Found.Owf149.stepCU
