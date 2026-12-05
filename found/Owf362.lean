/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 362. found/Owf362 -- the leftover hash lemma in linear form, as sums over the
  source (T332, Liu--Pass forward for general one-way functions, C2d 1).

  For a flat source S of K n-bit strings with 2^m 2^(2e) <= K and any test T on
  (seed, hash value):
      Ax = sum_s sum_{x in S} [T s (h_s x)] 2^m,   Bx = sum_s sum_z [T s z] K
  satisfy |Ax - Bx| 2^e <= 2^(mn) 2^m K (Owf35.lhl_ext with Owf42.sq_root), i.e. the hash of a
  string of S is within 2^-e of uniform on every test.
    * nsum: sum_z [T s z] N(s, z) = sum_{x in S} [T s (h_s x)];
    * lhl_lin: both one-sided bounds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf361

namespace Found.Owf362

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT)
open Found.Owf33 (N bv_mul)
open Found.Owf35 (Flat)

theorem nsum (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (s : List Bool)
    (hs : s.length = m * n) (T : List Bool -> List Bool -> Bool) :
    sumL (fun z => bv (T s z) * N m S s z) (allBits m) = sumL (fun x => bv (T s (rT m x s))) S := by
  have e1 : sumL (fun z => bv (T s z) * N m S s z) (allBits m) =
      sumL (fun z => sumL (fun x => bv (T s z && beqL (rT m x s) z)) S) (allBits m) := by
    refine sumL_congr _ _ (fun z => ?_) _
    show bv (T s z) * count (fun x => beqL (rT m x s) z) S = _
    rw [<- sumL_bv, <- Found.Owf33.sumL_mulL]
    exact sumL_congr _ _ (fun x => bv_mul _ _) _
  rw [e1, sumL_swap]
  refine sumL_congr_mem _ _ S (fun x hx => ?_)
  have hl : (rT m x s).length = m := len_rT m x s (by rw [hs, hS x hx])
  rw [sumL_bv]
  refine (Found.Owf3.count_ext _ (fun z => T s z && beqL z (rT m x s)) (fun z => ?_) _).trans
    (Found.Owf340.point m (T s) (rT m x s) hl)
  rw [Found.Owf340.beqL_comm (rT m x s) z]

theorem lhl_lin (m n e : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (hF : Flat S)
    (hK : pow2 m * pow2 (2 * e) <= count (fun _ => true) S) (T : List Bool -> List Bool -> Bool) :
    (sumL (fun s => sumL (fun x => bv (T s (rT m x s))) S * pow2 m) (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count (fun _ => true) S) /\
    (sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun x => bv (T s (rT m x s))) S * pow2 m) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count (fun _ => true) S) := by
  have h := Found.Owf35.lhl_ext m n e S hS hF hK T
  have eA : sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) =
      sumL (fun s => sumL (fun x => bv (T s (rT m x s))) S * pow2 m) (allBits (m * n)) := by
    refine sumL_congr_mem _ _ _ (fun s hs => ?_)
    rw [<- nsum m n S hS s (allBits_len _ s hs) T, <- sumL_mulR]
    exact sumL_congr _ _ (fun z => (Found.Owf10.mul_assoc' _ _ _).symm) _
  have eB : sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) =
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) :=
    sumL_congr _ _ (fun s => sumL_mulR _ _ _) _
  rw [eA, eB] at h
  generalize sumL (fun s => sumL (fun x => bv (T s (rT m x s))) S * pow2 m) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun z => bv (T s z)) (allBits m) * count (fun _ => true) S) (allBits (m * n)) = B at h ⊢
  generalize pow2 (m * n) * pow2 m * count (fun _ => true) S = Z at h ⊢
  have hE : pow2 (2 * e) = pow2 e * pow2 e := by
    rw [Nat.two_mul, Found.Owf5.pow2_add]
  rw [hE] at h
  generalize pow2 e = P at h ⊢
  have h1 : (A * P) * (A * P) + (B * P) * (B * P) <= 2 * (A * P) * (B * P) + Z * Z := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  have h2 : (B * P) * (B * P) + (A * P) * (A * P) <= 2 * (B * P) * (A * P) + Z * Z := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h1 (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  exact And.intro (Found.Owf42.sq_root _ _ _ h1) (Found.Owf42.sq_root _ _ _ h2)

end Found.Owf362

#print axioms Found.Owf362.nsum
#print axioms Found.Owf362.lhl_lin
