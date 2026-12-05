/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 89. found/Owf89 -- the localized hard-core bit fools distinguishers on its part:
  if the inner product bit is unpredictable on the part sigma (HardOn, piece 87), then for every
  advice distinguisher d, summed over the inputs x in sigma and all r,
      2 * #{(x, r) : d(f x, r, <x, r>)} * E <= #{(x, r, c) : d(f x, r, c)} * E + 2 * 2^n * 2^n,
  i.e. on sigma the true bit can be replaced by a random bit at a cost of 2^n 2^n / E.  This is
  the one-block step of the pseudo-source of the general generator (the bit is random exactly on
  the blocks whose guessed index is right).

    * cB, uB, gB: the predictor's correctness, the two-bit count and the true-bit test of one (x, r);
    * pt_id: cB(0) + cB(1) + uB = 1 + 2 gB (piece 28's bit identity);
    * x_id, sig_id: the identity summed over r and then over x in sigma;
    * loc_ar: the arithmetic; hc_loc: HardOn and PredLaw give the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf88

namespace Found.Owf89

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc add_mul' add_cancel_le)
open Found.Owf7 (xb)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_add sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr mul_assoc' mul_cancel_le exists_add)
open Found.Owf19 (ip)
open Found.Owf20 (sumL_const_eq)
open Found.Owf26 (corrX)
open Found.Owf27 (predBit predX)
open Found.Owf28 (PredLaw bit_id cond_bit)
open Found.Owf33 (sumL_mulL)
open Found.Owf87 (HardOn)

def cB (d : List Bool -> Bool) (y x r : List Bool) (b0 : Bool) : Bool :=
  !(xb (cond (xb (d (y ++ (r ++ [false]))) (d (y ++ (r ++ [true])))) (d (y ++ (r ++ [true]))) b0) (ip x r))

def uB (d : List Bool -> Bool) (y r : List Bool) : Nat := bv (d (y ++ (r ++ [false]))) + bv (d (y ++ (r ++ [true])))

def gB (d : List Bool -> Bool) (y x r : List Bool) : Nat := bv (d (y ++ (r ++ [ip x r])))

theorem pt_id (d : List Bool -> Bool) (y x r : List Bool) :
    bv (cB d y x r false) + bv (cB d y x r true) + uB d y r = 1 + (gB d y x r + gB d y x r) := by
  unfold cB uB gB
  rw [cond_bit d y r (ip x r)]
  exact bit_id _ _ _

theorem x_id (n : Nat) (d : List Bool -> Bool) (y x : List Bool) :
    sumL (fun r => bv (cB d y x r false)) (allBits n) + sumL (fun r => bv (cB d y x r true)) (allBits n) +
        sumL (uB d y) (allBits n) =
      pow2 n + (sumL (gB d y x) (allBits n) + sumL (gB d y x) (allBits n)) :=
  calc _ = sumL (fun r => bv (cB d y x r false) + bv (cB d y x r true) + uB d y r) (allBits n) := by
          rw [sumL_add, sumL_add]
    _ = sumL (fun r => 1 + (gB d y x r + gB d y x r)) (allBits n) := sumL_congr _ _ (pt_id d y x) _
    _ = _ := by rw [sumL_add, sumL_add, sumL_const_eq, len_allBits, Nat.mul_one]

theorem sig_id (n : Nat) (s : List Bool -> Bool) (d : List Bool -> Bool) (y : List Bool -> List Bool) :
    sumL (fun x => bv (s x) * sumL (fun r => bv (cB d (y x) x r false)) (allBits n)) (allBits n) +
        sumL (fun x => bv (s x) * sumL (fun r => bv (cB d (y x) x r true)) (allBits n)) (allBits n) +
        sumL (fun x => bv (s x) * sumL (uB d (y x)) (allBits n)) (allBits n) =
      count s (allBits n) * pow2 n +
        (sumL (fun x => bv (s x) * sumL (gB d (y x) x) (allBits n)) (allBits n) +
          sumL (fun x => bv (s x) * sumL (gB d (y x) x) (allBits n)) (allBits n)) := by
  calc _ = sumL (fun x => bv (s x) * sumL (fun r => bv (cB d (y x) x r false)) (allBits n) +
          bv (s x) * sumL (fun r => bv (cB d (y x) x r true)) (allBits n) +
          bv (s x) * sumL (uB d (y x)) (allBits n)) (allBits n) := by rw [sumL_add, sumL_add]
    _ = sumL (fun x => bv (s x) * pow2 n + (bv (s x) * sumL (gB d (y x) x) (allBits n) +
          bv (s x) * sumL (gB d (y x) x) (allBits n))) (allBits n) :=
        sumL_congr _ _ (fun x => by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, x_id n d (y x) x]) _
    _ = _ := by rw [sumL_add, sumL_add, sumL_mulR, sumL_bv]

/-- The arithmetic. -/
theorem loc_ar (C0 C1 U S q G Q E EH : Nat) (hsum : C0 + C1 + U = S * q + (G + G))
    (h0 : C0 * (EH + EH) <= S * (q * EH) + Q) (h1 : C1 * (EH + EH) <= S * (q * EH) + Q) (hE : E <= EH) :
    (G + G) * E <= U * E + Q := by
  have hs : (C0 + C1) * (EH + EH) <= (S * (q * EH) + Q) + (S * (q * EH) + Q) := by
    rw [add_mul']
    exact Nat.add_le_add h0 h1
  have e1 : (C0 + C1) * (EH + EH) = 2 * ((C0 + C1) * EH) := by
    generalize C0 + C1 = c
    lib_nat
  have e2 : (S * (q * EH) + Q) + (S * (q * EH) + Q) = 2 * (S * q * EH + Q) := by
    rw [mul_assoc' S q EH]
    generalize S * (q * EH) = a
    lib_nat
  rw [e1, e2] at hs
  have hs2 := mul_cancel_le 2 _ _ (Nat.le_add_left 1 1) hs
  have h3 : S * q * EH + (G + G) * EH <= S * q * EH + (U * EH + Q) := by
    have e3 : S * q * EH + (G + G) * EH = (C0 + C1) * EH + U * EH := by
      rw [← add_mul' (S * q) (G + G) EH, ← hsum, add_mul' (C0 + C1) U EH]
    rw [e3]
    refine Nat.le_trans (Nat.add_le_add_right hs2 _) (Nat.le_of_eq ?_)
    generalize S * q * EH = a
    generalize U * EH = u
    lib_nat
  have hG := add_cancel_le _ _ _ h3
  cases Nat.le_total (G + G) U with
  | inl hle => exact Nat.le_trans (Nat.mul_le_mul_right E hle) (Nat.le_add_right _ _)
  | inr hge =>
    have ⟨k, hk⟩ := exists_add U (G + G) hge
    rw [← hk] at hG ⊢
    rw [add_mul'] at hG
    rw [add_mul']
    have hk2 : k * EH <= Q := add_cancel_le _ _ _ hG
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left k hE) hk2) _

/-- The localized bit fools distinguishers on its part. -/
theorem hc_loc (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (hc : HardOn M encA f sg) (hl : PredLaw M encA) (D : M.Prog) (b e : PE) :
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
            sumL (fun x => bv (sg n x) * corrX n (predX M encA f P eH n (b0 :: a) x) x) (allBits n) =
              sumL (fun x => bv (sg n x) * sumL (fun r => bv (cB d (f x) x r b0)) (allBits n)) (allBits n) := by
          intro b0
          refine sumL_congr _ _ (fun x => ?_) (allBits n)
          refine congrArg (fun t => bv (sg n x) * t) ?_
          show count (fun r => !(xb (predBit (M.run P (pe eH n) (encA (b0 :: a) (f x ++ r)))) (ip x r))) (allBits n) = _
          rw [← sumL_bv]
          refine sumL_congr _ _ (fun r => ?_) (allBits n)
          exact congrArg (fun t => bv (!(xb t (ip x r)))) (hP eH hmono n a b0 (f x) r)
        have h0 := hn0 n hn (false :: a)
        have h1 := hn0 n hn (true :: a)
        rw [hC false] at h0
        rw [hC true] at h1
        have hs := sig_id n (sg n) d f
        have hE : pe e n + 2 <= pe eH n + 2 := Nat.add_le_add_right (Nat.le_add_left _ _) 2
        exact loc_ar _ _ _ _ _ _ _ _ _ hs h0 h1 hE

end Found.Owf89

#print axioms Found.Owf89.pt_id
#print axioms Found.Owf89.x_id
#print axioms Found.Owf89.sig_id
#print axioms Found.Owf89.loc_ar
#print axioms Found.Owf89.hc_loc
