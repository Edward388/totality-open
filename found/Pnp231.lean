/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 231. found/Pnp231 -- Nechiporuk's method, part 4: tools for element distinctness.

    * half, bitsOf, bits_inj: binary tags of k bits, different for different numbers below 2^k;
    * read_split, seg_eq, seg_diff: a bit string of length k M is the concatenation of its M
      segments of length k; two different strings differ in some segment;
    * blk, edB: the blocks of an assignment and element distinctness (all m blocks of b bits
      pairwise different); ed_false, ed_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp230

namespace Found.Pnp231

open Found.Owf2 (bv)
open Found.Owf1 (beqL)
open Found.Owf2 (beqL_refl beqL_eq)
open Found.Pnp1 (read)
open Found.Pnp191 (asg read_asg)
open Found.Pnp230 (and_tt)

/-! ## Binary tags -/

def half : Nat -> Nat × Bool
  | 0 => (0, false)
  | n + 1 => cond (half n).2 ((half n).1 + 1, false) ((half n).1, true)

theorem half_spec : forall n, 2 * (half n).1 + bv (half n).2 = n
  | 0 => rfl
  | n + 1 => by
    have ih := half_spec n
    show 2 * (cond (half n).2 ((half n).1 + 1, false) ((half n).1, true)).1 +
      bv (cond (half n).2 ((half n).1 + 1, false) ((half n).1, true)).2 = n + 1
    revert ih
    cases (half n).2 with
    | true =>
      intro ih
      show 2 * ((half n).1 + 1) + 0 = n + 1
      exact (by lib_nat : 2 * ((half n).1 + 1) + 0 = 2 * (half n).1 + 1 + 1).trans (congrArg (· + 1) ih)
    | false =>
      intro ih
      show 2 * (half n).1 + 1 = n + 1
      exact congrArg (· + 1) ih

def bitsOf : Nat -> Nat -> List Bool
  | 0, _ => []
  | k + 1, n => (half n).2 :: bitsOf k (half n).1

theorem len_bitsOf : forall k n, (bitsOf k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg (· + 1) (len_bitsOf k (half n).1)

theorem half_lt (k n : Nat) (h : n < 2 ^ (k + 1)) : (half n).1 < 2 ^ k := by
  have hs := half_spec n
  cases Nat.lt_or_ge (half n).1 (2 ^ k) with
  | inl l => exact l
  | inr g =>
    have t : 2 * 2 ^ k <= n := by
      rw [← hs]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 g) (Nat.le_add_right _ _)
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.mul_comm _ _
    rw [e] at h
    exact absurd (Nat.lt_of_lt_of_le h t) (Nat.lt_irrefl n)

theorem bits_inj : forall k n n', n < 2 ^ k -> n' < 2 ^ k -> bitsOf k n = bitsOf k n' -> n = n'
  | 0, n, n', h, h', _ =>
    (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le n)).trans
      (Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.zero_le n')).symm
  | k + 1, n, n', h, h', e => by
    have e' : (half n).2 :: bitsOf k (half n).1 = (half n').2 :: bitsOf k (half n').1 := e
    injection e' with e1 e2
    have q := bits_inj k _ _ (half_lt k n h) (half_lt k n' h') e2
    rw [← half_spec n, ← half_spec n', q, e1]

/-! ## Segments -/

theorem read_split (a : Nat -> Bool) : forall (x y s : Nat), read a s (x + y) = read a s x ++ read a (s + x) y
  | 0, y, s => by rw [Nat.zero_add]; rfl
  | x + 1, y, s => by
    rw [Nat.add_right_comm x 1 y]
    show a s :: read a (s + 1) (x + y) = a s :: (read a (s + 1) x ++ read a (s + (x + 1)) y)
    rw [read_split a x y (s + 1)]
    have e : s + 1 + x = s + (x + 1) := by lib_nat
    rw [e]

def seg (c : List Bool) (k p : Nat) : List Bool := read (asg c) (k * p) k

theorem seg_eq (c c' : List Bool) (k : Nat) : forall M, (forall p, p < M -> seg c k p = seg c' k p) ->
    read (asg c) 0 (k * M) = read (asg c') 0 (k * M)
  | 0, _ => rfl
  | M + 1, h => by
    show read (asg c) 0 (k * M + k) = read (asg c') 0 (k * M + k)
    rw [read_split, read_split, seg_eq c c' k M (fun p hp => h p (Nat.lt_succ_of_lt hp)), Nat.zero_add]
    have t : seg c k M = seg c' k M := h M (Nat.lt_succ_self M)
    exact congrArg (fun z => read (asg c') 0 (k * M) ++ z) t

theorem bounded (P : Nat -> Bool) : forall M, (forall p, p < M -> P p = true) \/ (Exists fun p => p < M /\ P p = false)
  | 0 => Or.inl (fun p h => absurd h (Nat.not_lt_zero p))
  | M + 1 => by
    cases bounded P M with
    | inr h =>
      cases h with
      | intro p hp => exact Or.inr (Exists.intro p (And.intro (Nat.lt_succ_of_lt hp.1) hp.2))
    | inl h =>
      cases e : P M with
      | false => exact Or.inr (Exists.intro M (And.intro (Nat.lt_succ_self M) e))
      | true =>
        refine Or.inl (fun p hp => ?_)
        cases Nat.lt_or_ge p M with
        | inl l => exact h p l
        | inr g =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hp) g]
          exact e

/-- Two different strings of length k M differ in some segment. -/
theorem seg_diff (c c' : List Bool) (k M : Nat) (hc : c.length = k * M) (hc' : c'.length = k * M)
    (hne : c = c' -> False) : Exists fun p => p < M /\ (seg c k p = seg c' k p -> False) := by
  cases bounded (fun p => beqL (seg c k p) (seg c' k p)) M with
  | inl h =>
    have t := seg_eq c c' k M (fun p hp => beqL_eq _ _ (h p hp))
    have t1 : read (asg c) 0 (k * M) = c := by
      have u := read_asg c
      rw [hc] at u
      exact u
    have t2 : read (asg c') 0 (k * M) = c' := by
      have u := read_asg c'
      rw [hc'] at u
      exact u
    rw [t1, t2] at t
    exact absurd t hne
  | inr h =>
    cases h with
    | intro p hp =>
      refine Exists.intro p (And.intro hp.1 (fun e => ?_))
      have t := hp.2
      rw [e, beqL_refl] at t
      exact Bool.noConfusion t

/-! ## Element distinctness -/

def blk (a : Nat -> Bool) (b j : Nat) : List Bool := read a (j * b) b

def ninB (a : Nat -> Bool) (b j : Nat) : Nat -> Bool
  | 0 => true
  | i + 1 => ninB a b j i && !(beqL (blk a b i) (blk a b j))

def edB (a : Nat -> Bool) (b : Nat) : Nat -> Bool
  | 0 => true
  | m + 1 => edB a b m && ninB a b m m

theorem nin_false (a : Nat -> Bool) (b j : Nat) : forall n i, i < n -> blk a b i = blk a b j -> ninB a b j n = false
  | 0, i, h, _ => absurd h (Nat.not_lt_zero i)
  | n + 1, i, h, e => by
    show (ninB a b j n && !(beqL (blk a b n) (blk a b j))) = false
    cases Nat.lt_or_ge i n with
    | inl l => rw [nin_false a b j n i l e]; rfl
    | inr g =>
      rw [← Nat.le_antisymm (Nat.le_of_lt_succ h) g, e, beqL_refl]
      cases ninB a b j i <;> rfl

theorem ed_false (a : Nat -> Bool) (b : Nat) : forall m i j, i < j -> j < m -> blk a b i = blk a b j -> edB a b m = false
  | 0, _, j, _, h, _ => absurd h (Nat.not_lt_zero j)
  | m + 1, i, j, hij, hj, e => by
    show (edB a b m && ninB a b m m) = false
    cases Nat.lt_or_ge j m with
    | inl l => rw [ed_false a b m i j hij l e]; rfl
    | inr g =>
      have jm : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
      rw [jm] at e hij
      rw [nin_false a b m m i hij e]
      cases edB a b m <;> rfl

theorem nin_true (a : Nat -> Bool) (b j : Nat) : forall n, (forall i, i < n -> blk a b i = blk a b j -> False) -> ninB a b j n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (ninB a b j n && !(beqL (blk a b n) (blk a b j))) = true
    rw [nin_true a b j n (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    cases e : beqL (blk a b n) (blk a b j) with
    | false => rfl
    | true => exact absurd (beqL_eq _ _ e) (h n (Nat.lt_succ_self n))

theorem ed_true (a : Nat -> Bool) (b : Nat) : forall m, (forall i j, i < j -> j < m -> blk a b i = blk a b j -> False) -> edB a b m = true
  | 0, _ => rfl
  | m + 1, h => by
    show (edB a b m && ninB a b m m) = true
    rw [ed_true a b m (fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj)),
      nin_true a b m m (fun i hi => h i m hi (Nat.lt_succ_self m))]
    rfl

end Found.Pnp231

#print axioms Found.Pnp231.half_spec
#print axioms Found.Pnp231.bits_inj
#print axioms Found.Pnp231.read_split
#print axioms Found.Pnp231.seg_diff
#print axioms Found.Pnp231.ed_false
#print axioms Found.Pnp231.ed_true
