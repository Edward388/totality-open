/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 24. found/Owf24 -- the second-moment count for the subset sums of a seed
  (Goldreich--Levin): the votes h (rT n t s), t ranging over the nonzero selections of length l,
  are a pairwise independent family.

    * filt, mem_filt, count_filt_le, count_filt_true: filtering a list of strings;
    * sel l: the nonzero selections of length l;
    * eq_of_xor, anyB_xor: different selections of the same length have a nonzero sum;
    * sum_pair: the sum of bv (h v) bv (h w) over all pairs is c^2;
    * gl_cheb: if (2^n k) + 2d <= 2 c k for c = #{v : h v}, then the seeds where at most half of
      the votes are true number B with 4 B M d^2 <= 2^(n l) (2^n k)^2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf23

namespace Found.Owf24

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (beqL count)
open Found.Owf2 (bv beqL_refl)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr mul_comm' mul_assoc')
open Found.Owf12 (swap4)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL)
open Found.Owf20 (rT anyB rT_unif)
open Found.Owf22 (pair_unif)

def filt (g : List Bool -> Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: A => match g x with
    | true => x :: filt g A
    | false => filt g A

theorem mem_filt (g : List Bool -> Bool) (t : List Bool) : forall A, InL t (filt g A) -> g t = true /\ InL t A
  | [], h => absurd h id
  | x :: A, h => by
    cases eg : g x with
    | false =>
      have h' : InL t (filt g A) := by
        have e : filt g (x :: A) = filt g A := by show (match g x with | true => _ | false => _) = _; rw [eg]
        rw [e] at h
        exact h
      have r := mem_filt g t A h'
      exact And.intro r.1 (Or.inr r.2)
    | true =>
      have e : filt g (x :: A) = x :: filt g A := by show (match g x with | true => _ | false => _) = _; rw [eg]
      rw [e] at h
      cases h with
      | inl hx => rw [hx]; exact And.intro eg (Or.inl rfl)
      | inr h' =>
        have r := mem_filt g t A h'
        exact And.intro r.1 (Or.inr r.2)

theorem count_filt_le (g g' : List Bool -> Bool) : forall A, count g' (filt g A) <= count g' A
  | [] => Nat.le_refl 0
  | x :: A => by
    cases eg : g x with
    | false =>
      have e : filt g (x :: A) = filt g A := by show (match g x with | true => _ | false => _) = _; rw [eg]
      rw [e]
      exact Nat.le_trans (count_filt_le g g' A) (Nat.le_add_right _ _)
    | true =>
      have e : filt g (x :: A) = x :: filt g A := by show (match g x with | true => _ | false => _) = _; rw [eg]
      rw [e]
      exact Nat.add_le_add_right (count_filt_le g g' A) _

theorem count_filt_true (g : List Bool -> Bool) : forall A, count (fun _ => true) (filt g A) = count g A
  | [] => rfl
  | x :: A => by
    cases eg : g x with
    | false =>
      have e : filt g (x :: A) = filt g A := by show (match g x with | true => _ | false => _) = _; rw [eg]
      rw [e, count_filt_true g A]
      show count g A = count g A + bv (g x)
      rw [eg]
      rfl
    | true =>
      have e : filt g (x :: A) = x :: filt g A := by show (match g x with | true => _ | false => _) = _; rw [eg]
      rw [e]
      show count (fun _ => true) (filt g A) + 1 = count g A + bv (g x)
      rw [count_filt_true g A, eg]
      rfl

/-- The nonzero selections of length l. -/
def sel (l : Nat) : List (List Bool) := filt anyB (allBits l)

theorem eq_of_xor : forall (t t' : List Bool), t.length = t'.length -> anyB (xorL t t') = false -> t = t'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h, _ => absurd h (fun e => Nat.noConfusion e)
  | a :: t, b :: t', hl, h => by
    have h1 : Found.Owf7.xb a b = false := Found.Owf7.or_false_l h
    have h2 : anyB (xorL t t') = false := Found.Owf7.or_false_r h
    have hab : a = b := by
      cases a with
      | false => cases b with
        | false => rfl
        | true => exact Bool.noConfusion h1
      | true => cases b with
        | false => exact Bool.noConfusion h1
        | true => rfl
    rw [hab, eq_of_xor t t' (Nat.succ.inj hl) h2]

theorem anyB_xor (t t' : List Bool) (hl : t.length = t'.length) (hb : beqL t' t = false) : anyB (xorL t t') = true := by
  cases ea : anyB (xorL t t') with
  | true => rfl
  | false =>
    have e := eq_of_xor t t' hl ea
    rw [e, beqL_refl] at hb
    exact Bool.noConfusion hb

theorem sum_pair (h : List Bool -> Bool) (A : List (List Bool)) :
    sumL (fun v => sumL (fun w => bv (h v) * bv (h w)) A) A = count h A * count h A := by
  rw [sumL_congr _ _ (fun v => Found.Owf13.count_blocks.sumL_mulL (bv (h v)) (fun w => bv (h w)) A) A,
    sumL_mulR (fun v => bv (h v)), sumL_bv]

/-- Chebyshev for the votes of a seed. -/
theorem gl_cheb (n l : Nat) (h : List Bool -> Bool) (k d : Nat)
    (hd : pow2 n * k + (d + d) <= count h (allBits n) * k + count h (allBits n) * k) :
    let M := count (fun _ => true) (sel l)
    let D := count (fun s => Nat.ble (sumL (fun t => bv (h (rT n t s))) (sel l) +
      sumL (fun t => bv (h (rT n t s))) (sel l)) M) (allBits (n * l)) * (M * (d * d))
    D + D + (D + D) <= pow2 (n * l) * ((pow2 n * k) * (pow2 n * k)) := by
  intro M D
  let c := count h (allBits n)
  have hlen : forall t, InL t (sel l) -> t.length = l := fun t ht => allBits_len l t (mem_filt _ t _ ht).2
  have hany : forall t, InL t (sel l) -> anyB t = true := fun t ht => (mem_filt _ t _ ht).1
  have H1 : forall t, InL t (sel l) -> sumL (fun s => bv (h (rT n t s))) (allBits (n * l)) * (pow2 n * k) =
      count (fun _ => true) (allBits (n * l)) * (c * k) := by
    intro t ht
    have u := rT_unif n h t (hany t ht)
    rw [hlen t ht] at u
    rw [sumL_bv (fun s => h (rT n t s)), ← mul_assoc', u, len_allBits, mul_assoc']
  have H2 : forall t, InL t (sel l) -> forall t', InL t' (sel l) -> beqL t' t = false ->
      sumL (fun s => bv (h (rT n t s)) * bv (h (rT n t' s))) (allBits (n * l)) * ((pow2 n * k) * (pow2 n * k)) =
        count (fun _ => true) (allBits (n * l)) * ((c * k) * (c * k)) := by
    intro t ht t' ht' hb
    have hl' : t.length = t'.length := Eq.trans (hlen t ht) (hlen t' ht').symm
    have u := pair_unif n (fun v w => bv (h v) * bv (h w)) t t' hl' (hany t ht) (hany t' ht')
      (anyB_xor t t' hl' hb)
    rw [hlen t ht, sum_pair] at u
    rw [swap4 (pow2 n) k (pow2 n) k, ← mul_assoc', u, len_allBits, swap4 c k c k, mul_assoc']
  have H3 : forall t, count (fun t' => beqL t' t) (sel l) <= 1 := fun t =>
    Nat.le_trans (count_filt_le _ _ _) (Found.Owf2.count_le_one l t)
  have hq : c * k <= pow2 n * k := Nat.mul_le_mul_right k (Found.Owf5.count_le_pow h n)
  have r := Found.Owf23.cheb (allBits (n * l)) (sel l) (fun t s => h (rT n t s)) (c * k) (pow2 n * k) d hq hd H1 H2 H3
  rw [len_allBits] at r
  exact r

end Found.Owf24

#print axioms Found.Owf24.mem_filt
#print axioms Found.Owf24.count_filt_le
#print axioms Found.Owf24.count_filt_true
#print axioms Found.Owf24.eq_of_xor
#print axioms Found.Owf24.anyB_xor
#print axioms Found.Owf24.sum_pair
#print axioms Found.Owf24.gl_cheb
