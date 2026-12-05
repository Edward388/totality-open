/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 61. found/Owf61 -- the leftover hash lemma in collision form, and collision counts of
  padded images (tools for the regular-OWF generator).

    * lhl_ext_c: for a source S with K elements and collision count C, if 2^m 2^(2e) C <= K^2 then
        (A^2 + B^2) 2^(2e) <= 2 A B 2^(2e) + (H M K)^2
      (the flat case C = K is Owf35.lhl_ext);
    * lhl_lin_c: the same in linear form A 2^e <= B 2^e + H M K;
    * coll_congr: the collision count only depends on the sums over the list;
    * coll_allBits: coll(allBits j) = 2^j;
    * coll_pad: coll(img (pad g N) (allBits (N + j))) = coll(img g (allBits N)) 2^j.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf60

namespace Found.Owf61

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf21 (sumL_split)
open Found.Owf33 (N)
open Found.Owf36 (img len_img)
open Found.Owf37 (pad)
open Found.Owf39 (cat sumL_cat)
open Found.Owf41 (sumL_img)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf52 (coll coll_cat)

theorem lhl_ext_c (m n e : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hC : pow2 m * pow2 (2 * e) * coll S <= count (fun _ => true) S * count (fun _ => true) S)
    (T : List Bool -> List Bool -> Bool) :
    (sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) +
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n))) *
        pow2 (2 * e) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
          sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) *
          pow2 (2 * e) +
        (pow2 (m * n) * pow2 m * count (fun _ => true) S) * (pow2 (m * n) * pow2 m * count (fun _ => true) S) := by
  have h := Found.Owf34.lhl m n S hS T
  have hC' : pow2 m * pow2 (2 * e) * sumL (fun x => count (fun x' => beqL x' x) S) S <=
      count (fun _ => true) S * count (fun _ => true) S := hC
  generalize sumL (fun x => count (fun x' => beqL x' x) S) S = C at h hC'
  generalize sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) = B at h ⊢
  generalize count (fun _ => true) S = K at h hC' ⊢
  generalize pow2 (m * n) = H at h ⊢
  generalize pow2 m = M at h hC' ⊢
  generalize pow2 (2 * e) = E at h hC' ⊢
  have h1 := Nat.mul_le_mul_right E h
  have e1 : (2 * A * B + H * M * (C * H * M * M)) * E = 2 * A * B * E + H * M * (H * M) * (M * E * C) := by lib_nat
  rw [e1] at h1
  have h2 : H * M * (H * M) * (M * E * C) <= H * M * (H * M) * (K * K) := Nat.mul_le_mul_left _ hC'
  have e2 : H * M * (H * M) * (K * K) = H * M * K * (H * M * K) := by lib_nat
  rw [e2] at h2
  exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)

theorem lhl_lin_c (m n e : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hC : pow2 m * pow2 (2 * e) * coll S <= count (fun _ => true) S * count (fun _ => true) S)
    (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) * pow2 e <=
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) * pow2 e +
        pow2 (m * n) * pow2 m * count (fun _ => true) S := by
  have h := lhl_ext_c m n e S hS hC T
  generalize sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) = A at h ⊢
  generalize sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) = B at h ⊢
  generalize pow2 (m * n) * pow2 m * count (fun _ => true) S = X at h ⊢
  have e2 : pow2 (2 * e) = pow2 e * pow2 e := by
    rw [← Found.Owf5.pow2_add]
    refine congrArg pow2 ?_
    show 2 * e = e + e
    lib_nat
  rw [e2] at h
  generalize pow2 e = P at h ⊢
  apply Found.Owf42.sq_root
  have e3 : A * P * (A * P) + B * P * (B * P) = (A * A + B * B) * (P * P) := by lib_nat
  have e4 : 2 * (A * P) * (B * P) + X * X = 2 * A * B * (P * P) + X * X := by lib_nat
  rw [e3, e4]
  exact h

theorem coll_congr (S S' : List (List Bool)) (hI : forall h : List Bool -> Nat, sumL h S = sumL h S') :
    coll S = coll S' := by
  unfold coll
  rw [hI (fun x => count (fun x' => beqL x' x) S)]
  refine sumL_congr _ _ (fun x => ?_) _
  rw [← sumL_bv, ← sumL_bv, hI]

theorem coll_allBits (j : Nat) : coll (allBits j) = pow2 j := by
  have hF : Found.Owf35.Flat (allBits j) := fun x hx => Found.Owf2.count_one j x (allBits_len j x hx)
  unfold coll
  rw [Found.Owf35.coll_flat _ hF, Found.Owf6.count_const]
  exact Nat.one_mul _

theorem coll_pad (g : List Bool -> List Bool) (Nn j L : Nat) (hl : forall x, x.length = Nn -> (g x).length = L) :
    coll (img (pad g Nn) (allBits (Nn + j))) = coll (img g (allBits Nn)) * pow2 j := by
  have hI : forall h : List Bool -> Nat,
      sumL h (img (pad g Nn) (allBits (Nn + j))) = sumL h (cat (allBits j) (img g (allBits Nn))) := by
    intro h
    rw [sumL_img, sumL_split j Nn, sumL_cat, sumL_img]
    refine sumL_congr_mem _ _ _ (fun x hx => ?_)
    refine sumL_congr _ _ (fun v => ?_) _
    show h (g (Found.Owf37.tk Nn (x ++ v)) ++ Found.Owf37.dp Nn (x ++ v)) = h (g x ++ v)
    rw [tk_app' Nn x v (allBits_len Nn x hx), dp_app' Nn x v (allBits_len Nn x hx)]
  rw [coll_congr _ _ hI, coll_cat (allBits j) (img g (allBits Nn)) L (len_img g Nn L hl), coll_allBits]

end Found.Owf61

#print axioms Found.Owf61.lhl_ext_c
#print axioms Found.Owf61.lhl_lin_c
#print axioms Found.Owf61.coll_congr
#print axioms Found.Owf61.coll_allBits
#print axioms Found.Owf61.coll_pad
