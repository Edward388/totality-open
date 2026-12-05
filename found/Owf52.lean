/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 52. found/Owf52 -- collision counts of concatenated and regular sources (the first
  step of the regular-OWF generator of Goldreich--Krawczyk--Luby).

    * coll S = sum_{x in S} #{x' in S : x' = x};
    * coll_cat: for Z of strings of one length, coll (cat Q Z) = coll Z * coll Q;
    * coll_sw: coll (sw I j) = (coll I)^j for I of strings of one length;
    * Reg f n k: every n-bit x has exactly 2^k n-bit preimage-mates (f x' = f x);
    * coll_img_reg: coll (f(U_n)) = 2^n * 2^k for k-regular f;
    * lhl_reg: the leftover hash inequality of Owf34 for the source f(U_n) of a k-regular f:
        A^2 + B^2 <= 2AB + H M (2^n 2^k H M M), so the hash extracts m bits when
        2^m 2^(2e) <= 2^(n-k).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf51

namespace Found.Owf52

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Owf33 (N sumL_mulL)
open Found.Owf36 (img count_img InL_img len_img)
open Found.Owf39 (cat sw sumL_cat)
open Found.Owf41 (beqL_app count_and count_cat InL_cat len_sw_el)

def coll (S : List (List Bool)) : Nat := sumL (fun x => count (fun x' => beqL x' x) S) S

theorem coll_cat (Q Z : List (List Bool)) (Lz : Nat) (hl : forall z, InL z Z -> z.length = Lz) :
    coll (cat Q Z) = coll Z * coll Q := by
  unfold coll
  rw [sumL_cat]
  have inner : forall z q, InL z Z ->
      count (fun x' => beqL x' (z ++ q)) (cat Q Z) =
        count (fun z' => beqL z' z) Z * count (fun q' => beqL q' q) Q := by
    intro z q hz
    rw [count_cat, sumL_congr_mem _ (fun z' => bv (beqL z' z) * count (fun q' => beqL q' q) Q) Z (fun z' hz' => by
      show count (fun q' => beqL (z' ++ q') (z ++ q)) Q = _
      rw [Found.Owf3.count_ext _ (fun q' => beqL z' z && beqL q' q)
        (fun q' => beqL_app z' z q' q (by rw [hl z' hz', hl z hz])) Q, count_and]), sumL_mulR, sumL_bv]
  rw [sumL_congr_mem _ (fun z => count (fun z' => beqL z' z) Z * sumL (fun q => count (fun q' => beqL q' q) Q) Q) Z
    (fun z hz => by
      rw [sumL_congr _ _ (fun q => inner z q hz), sumL_mulL])]
  exact sumL_mulR _ _ _

theorem coll_sw (I : List (List Bool)) (Lb : Nat) (hl : forall z, InL z I -> z.length = Lb) :
    forall j, coll (sw I j) = Nat.pow (coll I) j
  | 0 => rfl
  | j + 1 => by
    show coll (cat (sw I j) I) = Nat.pow (coll I) j * coll I
    rw [coll_cat (sw I j) I Lb hl, coll_sw I Lb hl j, Nat.mul_comm]

def Reg (f : List Bool -> List Bool) (n k : Nat) : Prop :=
  forall x, InL x (allBits n) -> count (fun x' => beqL (f x') (f x)) (allBits n) = pow2 k

theorem coll_img_reg (f : List Bool -> List Bool) (n k : Nat) (hr : Reg f n k) :
    coll (img f (allBits n)) = pow2 n * pow2 k := by
  unfold coll
  rw [Found.Owf41.sumL_img]
  rw [sumL_congr_mem _ (fun _ => pow2 k) _ (fun x hx => by
    show count (fun x' => beqL x' (f x)) (img f (allBits n)) = pow2 k
    rw [count_img]
    exact hr x hx), sumL_const_eq, Found.Owf6.count_const]
  show 1 * pow2 n * pow2 k = pow2 n * pow2 k
  rw [Nat.one_mul]

/-- The leftover hash inequality for the image of a k-regular function. -/
theorem lhl_reg (f : List Bool -> List Bool) (n k L m : Nat) (hr : Reg f n k)
    (hlf : forall x, x.length = n -> (f x).length = L) (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (T s y) * (N m (img f (allBits n)) s y * pow2 m)) (allBits m)) (allBits (m * L)) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m (img f (allBits n)) s y * pow2 m)) (allBits m)) (allBits (m * L)) +
      sumL (fun s => sumL (fun y => bv (T s y) * pow2 n) (allBits m)) (allBits (m * L)) *
        sumL (fun s => sumL (fun y => bv (T s y) * pow2 n) (allBits m)) (allBits (m * L)) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m (img f (allBits n)) s y * pow2 m)) (allBits m)) (allBits (m * L)) *
          sumL (fun s => sumL (fun y => bv (T s y) * pow2 n) (allBits m)) (allBits (m * L)) +
        pow2 (m * L) * pow2 m * (pow2 n * pow2 k * pow2 (m * L) * pow2 m * pow2 m) := by
  have h := Found.Owf34.lhl m L (img f (allBits n)) (len_img f n L hlf) T
  have hc : sumL (fun x => count (fun x' => beqL x' x) (img f (allBits n))) (img f (allBits n)) = pow2 n * pow2 k :=
    coll_img_reg f n k hr
  rw [hc, Found.Owf36.size_img] at h
  exact h

end Found.Owf52

#print axioms Found.Owf52.coll_cat
#print axioms Found.Owf52.coll_sw
#print axioms Found.Owf52.coll_img_reg
#print axioms Found.Owf52.lhl_reg
