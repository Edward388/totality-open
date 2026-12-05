/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 361. found/Owf361 -- hashing a layer leaves few collisions inside fibers (T332,
  Liu--Pass forward for general one-way functions, C2c).

  For inputs in an event Q whose fibers have at most 2^r elements and the linear hash
  h_s(x) = rT m x s (Owf32), the pairs (x, x') in Q with f x = f x' and h_s x = h_s x',
  summed over all seeds s, number at most
      cQ * 2^(mn) (diagonal)  +  cQ * 2^r * 2^(mn) / 2^m (others),
  by Owf33.pair_bound for each pair.  With m = r + a the non-diagonal collisions average to at
  most cQ / 2^a per seed.
    * cnd, cp: the pair condition and the colliding pairs of a seed;
    * pair_term: the bound for one pair, summed over seeds;
    * diag_le, fib_le: the two sums over the second input;
    * fib_coll.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf360

namespace Found.Owf361

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)

section
variable (f : List Bool -> List Bool) (m n : Nat) (Q : List Bool -> Bool)

def cnd (x x' : List Bool) : Bool := (Q x && Q x') && beqL (f x') (f x)

def cp (s : List Bool) : Nat :=
  sumL (fun x => sumL (fun x' => bv (cnd f Q x x' && beqL (rT m x s) (rT m x' s))) (allBits n)) (allBits n)

theorem pair_term (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    sumL (fun s => bv (cnd f Q x x' && beqL (rT m x s) (rT m x' s))) (allBits (m * n)) * pow2 m <=
      bv (cnd f Q x x' && beqL x' x) * (pow2 (m * n) * pow2 m) + bv (cnd f Q x x') * pow2 (m * n) := by
  rw [sumL_bv]
  cases cnd f Q x x' with
  | false =>
    rw [Found.Owf292.count_false (fun s => false && beqL (rT m x s) (rT m x' s)) (fun _ => rfl), Nat.zero_mul]
    exact Nat.zero_le _
  | true =>
    refine Nat.le_trans (Found.Owf33.pair_bound m n x x' hx hx') (Nat.le_of_eq ?_)
    show _ = bv (beqL x' x) * (pow2 (m * n) * pow2 m) + 1 * pow2 (m * n)
    rw [Nat.one_mul]

theorem diag_le (x : List Bool) :
    sumL (fun x' => bv (cnd f Q x x' && beqL x' x)) (allBits n) <= bv (Q x) := by
  rw [sumL_bv]
  cases e : Q x with
  | false =>
    refine Nat.le_of_eq (Found.Owf292.count_false _ (fun x' => ?_) _)
    show ((Q x && Q x') && beqL (f x') (f x) && beqL x' x) = false
    rw [e]
    rfl
  | true =>
    refine Nat.le_trans (Found.Owf2.count_mono _ (fun x' => beqL x' x) (fun x' h => ?_) _)
      (Found.Owf2.count_le_one n x)
    cases b : beqL x' x with
    | true => rfl
    | false =>
      have : (cnd f Q x x' && beqL x' x) = false := by rw [b]; cases cnd f Q x x' <;> rfl
      rw [this] at h
      cases h

theorem fib_le (r : Nat) (x : List Bool) (hQ : Q x = true -> Found.Owf360.fib f n x <= pow2 r) :
    sumL (fun x' => bv (cnd f Q x x')) (allBits n) <= bv (Q x) * pow2 r := by
  rw [sumL_bv]
  cases e : Q x with
  | false =>
    refine Nat.le_trans (Nat.le_of_eq (Found.Owf292.count_false _ (fun x' => ?_) _)) (Nat.zero_le _)
    show ((Q x && Q x') && beqL (f x') (f x)) = false
    rw [e]
    rfl
  | true =>
    refine Nat.le_trans (Found.Owf2.count_mono _ (fun x' => beqL (f x') (f x)) (fun x' h => ?_) _)
      (Nat.le_trans (hQ e) (Nat.le_of_eq (Nat.one_mul _).symm))
    cases b : beqL (f x') (f x) with
    | true => rfl
    | false =>
      have : cnd f Q x x' = false := by
        show ((Q x && Q x') && beqL (f x') (f x)) = false
        rw [b]
        cases (Q x && Q x') <;> rfl
      rw [this] at h
      cases h

theorem fib_coll (r : Nat) (hQ : forall x, x.length = n -> Q x = true -> Found.Owf360.fib f n x <= pow2 r) :
    sumL (cp f m n Q) (allBits (m * n)) * pow2 m <=
      count Q (allBits n) * (pow2 (m * n) * pow2 m) + count Q (allBits n) * (pow2 r * pow2 (m * n)) := by
  have e1 : sumL (cp f m n Q) (allBits (m * n)) =
      sumL (fun x => sumL (fun x' => sumL (fun s => bv (cnd f Q x x' && beqL (rT m x s) (rT m x' s)))
        (allBits (m * n))) (allBits n)) (allBits n) := by
    unfold cp
    rw [sumL_swap (fun s x => sumL (fun x' => bv (cnd f Q x x' && beqL (rT m x s) (rT m x' s))) (allBits n))]
    exact sumL_congr _ _ (fun x => sumL_swap (fun s x' => bv (cnd f Q x x' && beqL (rT m x s) (rT m x' s))) _ _) _
  rw [e1, <- sumL_mulR]
  refine Nat.le_trans (sumL_mono _ (fun x => bv (Q x) * (pow2 (m * n) * pow2 m) + bv (Q x) * (pow2 r * pow2 (m * n)))
    (allBits n) (fun x hx => ?_)) ?_
  · rw [<- sumL_mulR]
    refine Nat.le_trans (sumL_mono _ _ (allBits n) (fun x' hx' =>
      pair_term f m n Q x x' (allBits_len n x hx) (allBits_len n x' hx'))) ?_
    rw [sumL_add, sumL_mulR (fun x' => bv (cnd f Q x x' && beqL x' x)), sumL_mulR (fun x' => bv (cnd f Q x x'))]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (diag_le f n Q x)) ?_
    refine Nat.le_trans (Nat.mul_le_mul_right _ (fib_le f n Q r x (hQ x (allBits_len n x hx)))) (Nat.le_of_eq ?_)
    exact Found.Owf10.mul_assoc' _ _ _
  · rw [sumL_add, sumL_mulR (fun x => bv (Q x)), sumL_mulR (fun x => bv (Q x)), sumL_bv]
    exact Nat.le_refl _

end

end Found.Owf361

#print axioms Found.Owf361.pair_term
#print axioms Found.Owf361.diag_le
#print axioms Found.Owf361.fib_le
#print axioms Found.Owf361.fib_coll
