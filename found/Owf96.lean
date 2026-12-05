/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 96. found/Owf96 -- t copies of the pseudo block: the hard-core bit replaced by a
  uniform bit only on a part sigma (where it is unpredictable, HardOn) cannot be told from the
  real blocks.  The one-copy bound
      #{(x,r) : d(f x, r, <x,r>)} * 2E <= #{(x,r,c) : d(f x, r, c if sigma x else <x,r>)} * E + 2 * 4^n
  (piece 89 on sigma, equality off sigma) is fed to the hybrid of piece 39 exactly as in piece 40.

    * cntVs, idealS, len_idealS: the pseudo count and the list of pseudo blocks (size 2 * 4^n);
    * split_H, split_V: the counts split along sigma;
    * hc_dist_sig: the one-copy bound; copy_dist_sig: t + 1 copies.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf95

namespace Found.Owf96

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_add)
open Found.Owf10 (sumL_congr)
open Found.Owf19 (ip)
open Found.Owf20 (sumL_const_eq)
open Found.Owf28 (PredLaw)
open Found.Owf38 (cntH)
open Found.Owf39 (H hyb_full)
open Found.Owf40 (genI sumL_genI realB len_realB cnt_sum CopyLaw sumL_gen2)
open Found.Owf87 (HardOn)
open Found.Owf89 (gB uB hc_loc)

def cntVs (f : List Bool -> List Bool) (s : List Bool -> Bool) (d : List Bool -> Bool) (n : Nat) : Nat :=
  sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [cond (s x) false (ip x r)]))) +
    bv (d (f x ++ (r ++ [cond (s x) true (ip x r)])))) (allBits n)) (allBits n)

def idealS (f : List Bool -> List Bool) (s : List Bool -> Bool) (n : Nat) : List (List Bool) :=
  genI (fun x r c => f x ++ (r ++ [cond (s x) c (ip x r)])) (allBits n) (allBits n)

theorem len_idealS (f : List Bool -> List Bool) (s : List Bool -> Bool) (n : Nat) :
    count (fun _ => true) (idealS f s n) = 2 * (pow2 n * pow2 n) := by
  rw [cnt_sum, idealS, sumL_genI, sumL_congr _ (fun _ => count (fun _ => true) (allBits n) * 2)
    (fun _ => sumL_const_eq 2 (allBits n)), sumL_const_eq, len_allBits]
  generalize pow2 n = P
  rw [Nat.mul_comm 2 (P * P), Found.Owf10.mul_assoc']

theorem split_H (f : List Bool -> List Bool) (s : List Bool -> Bool) (d : List Bool -> Bool) (n : Nat) :
    cntH f d n = sumL (fun x => bv (s x) * sumL (gB d (f x) x) (allBits n)) (allBits n) +
      sumL (fun x => bv (!(s x)) * sumL (gB d (f x) x) (allBits n)) (allBits n) := by
  rw [← sumL_add]
  refine sumL_congr _ _ (fun x => ?_) _
  cases s x with
  | false =>
    show _ = 0 * _ + 1 * _
    rw [Nat.zero_mul, Nat.one_mul, Nat.zero_add]
    rfl
  | true =>
    show _ = 1 * _ + 0 * _
    rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
    rfl

theorem split_V (f : List Bool -> List Bool) (s : List Bool -> Bool) (d : List Bool -> Bool) (n : Nat) :
    cntVs f s d n = sumL (fun x => bv (s x) * sumL (uB d (f x)) (allBits n)) (allBits n) +
      (sumL (fun x => bv (!(s x)) * sumL (gB d (f x) x) (allBits n)) (allBits n) +
        sumL (fun x => bv (!(s x)) * sumL (gB d (f x) x) (allBits n)) (allBits n)) := by
  rw [← sumL_add, ← sumL_add]
  refine sumL_congr _ _ (fun x => ?_) _
  cases es : s x with
  | false =>
    show _ = 0 * _ + (1 * _ + 1 * _)
    rw [Nat.zero_mul, Nat.one_mul, Nat.zero_add, ← sumL_add]
    rfl
  | true =>
    show _ = 1 * _ + (0 * _ + 0 * _)
    rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
    rfl

/-- The one-copy bound for the pseudo block. -/
theorem hc_dist_sig (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hc : HardOn M encA f sg) (hl : PredLaw M encA) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      cntH f (fun u => acc M D (pe b n) (encA a u)) n * 2 * (pe e n + 2) <=
        cntVs f (sg n) (fun u => acc M D (pe b n) (encA a u)) n * (pe e n + 2) + (pow2 n * pow2 n + pow2 n * pow2 n) := by
  cases hc_loc M encA f sg hc hl D b e with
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

/-- t + 1 copies of the pseudo block fool every advice distinguisher. -/
theorem copy_dist_sig (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (encPQ : List Bool -> List Bool -> List Bool -> List Bool)
    (hc : HardOn M encA f sg) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (D : M.Prog) (b e : PE) :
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
          have h := hn0 n hn (encPQ p q a)
          have eR : cntH f (fun u => acc M D1 (pe b1 n) (encA (encPQ p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (realB f n) := by
            rw [realB, sumL_gen2]
            refine sumL_congr _ _ (fun x => sumL_congr _ _ (fun r => ?_) (allBits n)) (allBits n)
            show bv (acc M D1 (pe b1 n) (encA (encPQ p q a) (f x ++ (r ++ [ip x r])))) = _
            rw [h1 n p q a]
          have eI : cntVs f (sg n) (fun u => acc M D1 (pe b1 n) (encA (encPQ p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (idealS f (sg n) n) := by
            rw [idealS, sumL_genI]
            refine sumL_congr _ _ (fun x => sumL_congr _ _ (fun r => ?_) (allBits n)) (allBits n)
            show bv (acc M D1 (pe b1 n) (encA (encPQ p q a) (f x ++ (r ++ [cond (sg n x) false (ip x r)])))) +
              bv (acc M D1 (pe b1 n) (encA (encPQ p q a) (f x ++ (r ++ [cond (sg n x) true (ip x r)])))) = _
            rw [h1 n p q a, h1 n p q a]
          rw [eR, eI] at h
          exact h
        have hfull := hyb_full (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealS f (sg n) n) (pe e n + 2)
          (pow2 n * pow2 n + pow2 n * pow2 n) hp (by rw [len_idealS, len_realB]) t
        rw [len_realB] at hfull
        exact hfull

end Found.Owf96

#print axioms Found.Owf96.len_idealS
#print axioms Found.Owf96.split_H
#print axioms Found.Owf96.split_V
#print axioms Found.Owf96.hc_dist_sig
#print axioms Found.Owf96.copy_dist_sig
