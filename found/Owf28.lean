/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 28. found/Owf28 -- from a hard-core bit to a generator: for a permutation f with
  the hard-core bit <x, r>, G(x r) = f(x) r <x, r> stretches 2n bits to 2n + 1 bits and fools
  every advice distinguisher.

    * Ggl f n s: the generator on seeds of length 2n;
    * PermF: f permutes the n-bit strings (sum form);
    * PredLaw: from a distinguisher D the predictor P (with advice bit b0) answers the bit b with
      D(y r b) = 1 when D separates the two bits, and b0 otherwise;
    * bit_id: corr_0 + corr_1 + D(.. 0) + D(.. 1) = 1 + 2 D(.. <x, r>) pointwise;
    * cntG_eq, cntU_eq, dsum_add, sum_id: the counts as double sums;
    * prg_ar: the arithmetic;
    * hc_prg: HardCore and PredLaw give the generator inequality.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf27

namespace Found.Owf28

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc add_mul' add_cancel_le)
open Found.Owf7 (xb)
open Found.Owf8 (sumL count_split len_allBits)
open Found.Owf9 (sumL_add)
open Found.Owf10 (sumL_bv sumL_congr mul_comm' exists_add)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (take_mem drop_mem sumL_const_eq)
open Found.Owf23 (add_swap4 le_half)
open Found.Owf26 (corrX)
open Found.Owf27 (predBit predX HardCore)

def Ggl (f : List Bool -> List Bool) (n : Nat) (s : List Bool) : List Bool :=
  f (List.take n s) ++ (List.drop n s ++ [ip (List.take n s) (List.drop n s)])

def PermF (f : List Bool -> List Bool) : Prop :=
  forall (n : Nat) (F : List Bool -> Nat), sumL (fun x => F (f x)) (allBits n) = sumL F (allBits n)

def PredLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun P : M.Prog => Exists fun eP : PE =>
    forall e' : PE, (forall n, pe eP n <= pe e' n) -> forall (n : Nat) (adv : List Bool) (b0 : Bool) (y r : List Bool),
      predBit (M.run P (pe e' n) (encA (b0 :: adv) (y ++ r))) =
        cond (xb (acc M D (pe b n) (encA adv (y ++ (r ++ [false])))) (acc M D (pe b n) (encA adv (y ++ (r ++ [true])))))
          (acc M D (pe b n) (encA adv (y ++ (r ++ [true])))) b0

theorem bit_id (v0 v1 c : Bool) :
    bv (!(xb (cond (xb v0 v1) v1 false) c)) + bv (!(xb (cond (xb v0 v1) v1 true) c)) + (bv v0 + bv v1) =
      1 + (bv (cond c v1 v0) + bv (cond c v1 v0)) := by
  cases v0 with
  | false => cases v1 with
    | false => cases c with
      | false => rfl
      | true => rfl
    | true => cases c with
      | false => rfl
      | true => rfl
  | true => cases v1 with
    | false => cases c with
      | false => rfl
      | true => rfl
    | true => cases c with
      | false => rfl
      | true => rfl

theorem cond_bit (d : List Bool -> Bool) (y r : List Bool) (c : Bool) :
    d (y ++ (r ++ [c])) = cond c (d (y ++ (r ++ [true]))) (d (y ++ (r ++ [false]))) := by
  cases c with
  | false => rfl
  | true => rfl

theorem dsum_add (F G : List Bool -> List Bool -> Nat) (A B : List (List Bool)) :
    sumL (fun x => sumL (fun r => F x r + G x r) B) A =
      sumL (fun x => sumL (fun r => F x r) B) A + sumL (fun x => sumL (fun r => G x r) B) A := by
  rw [sumL_congr _ _ (fun x => sumL_add (F x) (G x) B), sumL_add]

theorem cntG_eq (f : List Bool -> List Bool) (d : List Bool -> Bool) (n : Nat) :
    count (fun s => d (Ggl f n s)) (allBits (n + n)) =
      sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [ip x r])))) (allBits n)) (allBits n) := by
  rw [count_split n n]
  refine sumL_congr_mem _ _ (allBits n) (fun x hx => ?_)
  have hl := allBits_len n x hx
  rw [← sumL_bv]
  refine sumL_congr _ _ (fun r => ?_) _
  show bv (d (f (List.take n (x ++ r)) ++ (List.drop n (x ++ r) ++ [ip (List.take n (x ++ r)) (List.drop n (x ++ r))]))) =
    bv (d (f x ++ (r ++ [ip x r])))
  rw [take_mem n x r hl, drop_mem n x r hl]

theorem cnt1 (g : List Bool -> Bool) : count g (allBits 1) = bv (g [false]) + bv (g [true]) := by
  show 0 + bv (g [true]) + bv (g [false]) = bv (g [false]) + bv (g [true])
  rw [Nat.zero_add, Nat.add_comm]

theorem cntU_eq (f : List Bool -> List Bool) (hp : PermF f) (d : List Bool -> Bool) (n : Nat) :
    count d (allBits (n + n + 1)) =
      sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [false]))) + bv (d (f x ++ (r ++ [true])))) (allBits n))
        (allBits n) := by
  rw [Nat.add_assoc, count_split (n + 1) n,
    sumL_congr _ _ (fun y => count_split 1 n (fun w => d (y ++ w))) (allBits n),
    sumL_congr _ _ (fun y => sumL_congr _ _ (fun r => cnt1 (fun w => d (y ++ (r ++ w)))) (allBits n)) (allBits n)]
  exact (hp n (fun y => sumL (fun r => bv (d (y ++ (r ++ [false]))) + bv (d (y ++ (r ++ [true])))) (allBits n))).symm

/-- The two predictors, the uniform count and the generator count. -/
theorem sum_id (f : List Bool -> List Bool) (hp : PermF f) (d : List Bool -> Bool) (n : Nat) :
    sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
        (d (f x ++ (r ++ [true]))) false) (ip x r)))) (allBits n)) (allBits n) +
      sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
        (d (f x ++ (r ++ [true]))) true) (ip x r)))) (allBits n)) (allBits n) +
      count d (allBits (n + n + 1)) =
    pow2 n * pow2 n + (count (fun s => d (Ggl f n s)) (allBits (n + n)) + count (fun s => d (Ggl f n s)) (allBits (n + n))) := by
  rw [cntU_eq f hp d n, cntG_eq f d n, ← dsum_add, ← dsum_add, ← dsum_add]
  rw [sumL_congr _ _ (fun x => sumL_congr _ _ (fun r => by
      rw [bit_id, ← cond_bit d (f x) r (ip x r)]) (allBits n)) (allBits n)]
  rw [dsum_add (fun _ _ => 1), sumL_congr _ _ (fun x => sumL_const_eq 1 (allBits n)) (allBits n), sumL_const_eq,
    len_allBits, Nat.mul_one]

theorem prg_ar (C0 C1 U G N E EH : Nat) (hsum : C0 + C1 + U = N + (G + G)) (hE : E <= EH)
    (h0 : C0 * (EH + EH) <= N * (EH + 2)) (h1 : C1 * (EH + EH) <= N * (EH + 2)) : G * 2 * E <= U * E + (N + N) := by
  rw [Found.Owf5.mul_two' G]
  have hS : (C0 + C1) * (EH + EH) <= (N + N) * EH + ((N + N) + (N + N)) := by
    rw [add_mul']
    refine Nat.le_trans (Nat.add_le_add h0 h1) (Nat.le_of_eq ?_)
    rw [Nat.mul_add N EH 2, add_swap4, ← add_mul' N N EH, Found.Owf5.mul_two' N]
  cases Nat.le_total (C0 + C1) N with
  | inl hle =>
    have hGU : G + G <= U := by
      have t : N + (G + G) <= N + U := by
        rw [← hsum]
        exact Nat.add_le_add_right hle U
      exact add_cancel_le _ _ _ t
    exact Nat.le_trans (Nat.mul_le_mul_right E hGU) (Nat.le_add_right _ _)
  | inr hge =>
    cases exists_add N (C0 + C1) hge with
    | intro k hk =>
      rw [← hk, add_mul', Nat.mul_add N EH EH, ← add_mul' N N EH] at hS
      have hk2 := add_cancel_le _ _ _ hS
      rw [Nat.mul_add k EH EH] at hk2
      have hk3 : k * E <= N + N := Nat.le_trans (Nat.mul_le_mul_left k hE) (le_half hk2)
      have hGk : k + U = G + G := by
        have t : N + (k + U) = N + (G + G) := by rw [← Nat.add_assoc, hk]; exact hsum
        exact Nat.le_antisymm (add_cancel_le _ _ _ (Nat.le_of_eq t)) (add_cancel_le _ _ _ (Nat.le_of_eq t.symm))
      rw [← hGk, add_mul', Nat.add_comm (U * E)]
      exact Nat.add_le_add_right hk3 _

/-- A hard-core bit of a permutation gives a generator stretching 2n bits by one. -/
theorem hc_prg (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool) (hp : PermF f)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun s => acc M D (pe b n) (encA a (Ggl f n s))) (allBits (n + n)) * 2 * (pe e n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (n + n + 1)) * (pe e n + 2) + pow2 (n + n + 1) := by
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
            sumL (fun x => corrX n (predX M encA f P eH n (b0 :: a) x) x) (allBits n) =
              sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
                (d (f x ++ (r ++ [true]))) b0) (ip x r)))) (allBits n)) (allBits n) := by
          intro b0
          refine sumL_congr _ _ (fun x => ?_) (allBits n)
          show count (fun r => !(xb (predBit (M.run P (pe eH n) (encA (b0 :: a) (f x ++ r)))) (ip x r))) (allBits n) = _
          rw [← sumL_bv]
          refine sumL_congr _ _ (fun r => ?_) (allBits n)
          rw [hP eH hmono n a b0 (f x) r]
        have h0 := hn0 n hn (false :: a)
        have h1 := hn0 n hn (true :: a)
        rw [hC false] at h0
        rw [hC true] at h1
        have hs := sum_id f hp d n
        have hE : pe e n + 2 <= pe eH n + 2 := Nat.add_le_add_right (Nat.le_add_left _ _) 2
        have r := prg_ar _ _ _ _ _ _ _ hs hE h0 h1
        rw [Found.Owf5.pow2_add (n + n) 1, Found.Owf5.pow2_add n n]
        have e2 : pow2 1 = 2 := rfl
        rw [e2, Found.Owf5.mul_two' (pow2 n * pow2 n)]
        exact r

end Found.Owf28

#print axioms Found.Owf28.bit_id
#print axioms Found.Owf28.cond_bit
#print axioms Found.Owf28.dsum_add
#print axioms Found.Owf28.cntG_eq
#print axioms Found.Owf28.cnt1
#print axioms Found.Owf28.cntU_eq
#print axioms Found.Owf28.sum_id
#print axioms Found.Owf28.prg_ar
#print axioms Found.Owf28.hc_prg
