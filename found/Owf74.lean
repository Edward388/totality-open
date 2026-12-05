/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 74. found/Owf74 -- on every layer, the seeded function with clog(c) + 1 hash bits is
  strong one-way: for a strong one-way f (no regularity assumed), every inverter A succeeds on the
  pairs (s, x), x in Lay f n c, on at most a 1/(e(n)+2) fraction of all 2^n 2^((k+1) n) pairs.

    * count_filt_le: counting over a filtered list is at most counting over the list;
    * fin6: the arithmetic (as Owf57.fin_ar with the factor 6 of layer_inv);
    * layer_owf: StrongOWa f and InvLaw give, eventually, for every c >= 1 with k = clog c,
        #{(s, x) : x in Lay f n c, A inverts F_k on (s, x)} * (e(n) + 2) <= 2^n 2^((k+1) n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf73

namespace Found.Owf74

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf39 (sum_le)
open Found.Owf55 (filt count_filt)
open Found.Owf57 (okO InvLaw ok_inv sq_le)
open Found.Owf70 (layer_inv)
open Found.Owf71 (Lay len_Lay flat_Lay reg_Lay)
open Found.Owf72 (count_le_all)
open Found.Owf73 (clog clog_up clog_dn)

theorem count_filt_le (p g : List Bool -> Bool) (A : List (List Bool)) : count g (filt p A) <= count g A := by
  rw [count_filt, ← sumL_bv, ← sumL_bv]
  refine sumL_mono _ _ _ (fun x _ => ?_)
  cases p x with
  | false => exact Nat.zero_le _
  | true => exact Nat.le_refl _

theorem fin6 (R U P E E' Sz Z H : Nat) (hP : 1 <= P)
    (h1 : R * R * P <= 6 * U * (Sz * H)) (h2 : U * E' <= H * P * Z) (hS : Sz <= Z) (hE : 6 * (E * E) <= E') :
    R * E <= Z * H := by
  apply sq_le
  have t1 := Nat.mul_le_mul_right E' h1
  have e1 : 6 * U * (Sz * H) * E' = 6 * Sz * H * (U * E') := by lib_nat
  rw [e1] at t1
  have t2 := Nat.le_trans t1 (Nat.mul_le_mul_left (6 * Sz * H) h2)
  have t3 := Nat.le_trans t2 (Nat.mul_le_mul_right (H * P * Z) (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 6 hS)))
  have e2 : 6 * Z * H * (H * P * Z) = P * (6 * (Z * H * (Z * H))) := by lib_nat
  have e3 : R * R * P * E' = P * (R * R * E') := by lib_nat
  rw [e2, e3] at t3
  have t4 := Found.Owf10.mul_cancel_le P _ _ hP t3
  have t5 := Nat.le_trans (Nat.mul_le_mul_left (R * R) hE) t4
  have e4 : R * R * (6 * (E * E)) = 6 * (R * E * (R * E)) := by lib_nat
  rw [e4] at t5
  exact Found.Owf10.mul_cancel_le 6 _ _ (Nat.le_add_left 1 5) t5

/-- Every layer of a strong one-way function gives a strong one-way seeded function. -/
theorem layer_owf (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (adv : List Bool) (c : Nat), 1 <= c ->
      sumL (fun s => sumL (fun x => bv (okO f (clog c + 1) s (f x) (rT (clog c + 1) x s)
          (M.run A (pe eA n) (encA adv (s ++ (f x ++ rT (clog c + 1) x s)))))) (Lay f n c))
          (allBits ((clog c + 1) * n)) * (pe eA n + 2) <=
        pow2 n * pow2 ((clog c + 1) * n) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP (.mul (.c 6) (.mul (.add eA (.c 2)) (.add eA (.c 2))))
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn adv c hc => ?_)
        let k := clog c
        let S := Lay f n c
        let ok : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y v => okO f (k + 1) s y v (M.run A (pe eA n) (encA adv (s ++ (y ++ v))))
        have h1 := layer_inv f n k (Lf n) S c hc (clog_up c) (clog_dn c hc) (len_Lay f n c) (flat_Lay f n c)
          (reg_Lay f n c) (hlf n) ok
        have hsv : forall s v, count (fun x => ok s (f x) v) S * (pe e' n + 2) <= pow2 n := by
          intro s v
          refine Nat.le_trans (Nat.mul_le_mul_right _ (count_filt_le _ _ _)) ?_
          refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn (encSV s v adv))
          rw [← sumL_bv, ← sumL_bv]
          refine sumL_mono _ _ _ (fun x _ => ?_)
          rw [hA' e' hmono n s v adv (f x)]
          exact ok_inv f (k + 1) s v x _
        have hs : forall s, sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S * (pe e' n + 2) <=
            pow2 (k + 1) * pow2 n := by
          intro s
          rw [sumL_congr _ _ (fun x => (sumL_bv _ _).symm),
            sumL_swap (fun x v => bv (ok s (f x) v)) (allBits (k + 1)) S]
          have t := sum_le (fun v => sumL (fun x => bv (ok s (f x) v)) S) (fun _ => 0)
            (pe e' n + 2) 1 (pow2 n) (fun v => by
              show sumL (fun x => bv (ok s (f x) v)) S * (pe e' n + 2) <= 0 * 1 + pow2 n
              rw [sumL_bv, Nat.zero_mul, Nat.zero_add]
              exact hsv s v)
            (allBits (k + 1))
          rw [Found.Owf6.count_const] at t
          refine Nat.le_trans t (Nat.le_of_eq ?_)
          show sumL (fun _ => 0) (allBits (k + 1)) * 1 + 1 * pow2 (k + 1) * pow2 n = pow2 (k + 1) * pow2 n
          rw [Found.Owf20.sumL_const_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
        have hU : sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S) (allBits ((k + 1) * n)) *
            (pe e' n + 2) <= pow2 ((k + 1) * n) * pow2 (k + 1) * pow2 n := by
          have t := sum_le (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits (k + 1))) S) (fun _ => 0)
            (pe e' n + 2) 1 (pow2 (k + 1) * pow2 n) (fun s => by
              show _ <= 0 * 1 + pow2 (k + 1) * pow2 n
              rw [Nat.zero_mul, Nat.zero_add]
              exact hs s)
            (allBits ((k + 1) * n))
          rw [Found.Owf6.count_const] at t
          refine Nat.le_trans t (Nat.le_of_eq ?_)
          show sumL (fun _ => 0) (allBits ((k + 1) * n)) * 1 + 1 * pow2 ((k + 1) * n) * (pow2 (k + 1) * pow2 n) = _
          rw [Found.Owf20.sumL_const_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
          generalize pow2 ((k + 1) * n) = X
          generalize pow2 (k + 1) = Y
          generalize pow2 n = Z
          lib_nat
        have hSz : count (fun _ => true) S <= pow2 n := by
          refine Nat.le_trans (count_filt_le _ _ _) ?_
          rw [Found.Owf6.count_const]
          exact Nat.le_of_eq (Nat.one_mul _)
        have hE : 6 * ((pe eA n + 2) * (pe eA n + 2)) <= pe e' n + 2 := by
          show 6 * ((pe eA n + 2) * (pe eA n + 2)) <= pe eP n + 6 * ((pe eA n + 2) * (pe eA n + 2)) + 2
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        have r := fin6 _ _ (pow2 (k + 1)) (pe eA n + 2) (pe e' n + 2) (count (fun _ => true) S) (pow2 n)
          (pow2 ((k + 1) * n)) (Found.Owf1.pow2_pos (k + 1)) h1 hU hSz hE
        exact r

end Found.Owf74

#print axioms Found.Owf74.count_filt_le
#print axioms Found.Owf74.fin6
#print axioms Found.Owf74.layer_owf
