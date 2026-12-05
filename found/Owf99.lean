/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 99. found/Owf99 -- the guess field: the layer index is read from l seed bits as a
  binary value clamped to n + 1; every index k <= n + 1 < 2^l is hit by at least one l-bit
  pattern.  And the isolation count only reads the first k n seed bits.

    * valB, cl, cl_le, cl_eq: binary value and clamping;
    * half, exists_val: every k < 2^l is the value of an l-bit string;
    * count_ge_one, cnt_val: at least one pattern gives the index k;
    * nIso_app: nIso f n k x (h ++ q) = nIso f n k x h when k n <= |h|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf98

namespace Found.Owf99

open Found.Pnp8 (allBits InL allBits_len allBits_complete)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf20 (rT)
open Found.Owf81 (rT_app_le)
open Found.Owf92 (nIso)

def valB : List Bool -> Nat
  | [] => 0
  | b :: l => bv b + 2 * valB l

def cl (v M : Nat) : Nat :=
  match Nat.ble v M with
  | true => v
  | false => M

theorem cl_le (v M : Nat) : cl v M <= M := by
  unfold cl
  cases e : Nat.ble v M with
  | true => exact Nat.le_of_ble_eq_true e
  | false => exact Nat.le_refl M

theorem cl_eq (v M : Nat) (h : v <= M) : cl v M = v := by
  unfold cl
  cases e : Nat.ble v M with
  | true => rfl
  | false =>
    rw [Nat.ble_eq_true_of_le h] at e
    exact Bool.noConfusion e

theorem half : forall k : Nat, Exists fun j : Nat => Exists fun b : Bool => k = bv b + 2 * j
  | 0 => Exists.intro 0 (Exists.intro false rfl)
  | k + 1 => by
    have ⟨j, b, hk⟩ := half k
    cases b with
    | false =>
      refine Exists.intro j (Exists.intro true ?_)
      rw [hk]
      show 0 + 2 * j + 1 = 1 + 2 * j
      generalize 2 * j = a
      lib_nat
    | true =>
      refine Exists.intro (j + 1) (Exists.intro false ?_)
      rw [hk]
      show 1 + 2 * j + 1 = 0 + 2 * (j + 1)
      generalize j = a
      lib_nat

theorem exists_val : forall l k : Nat, k < pow2 l -> Exists fun v : List Bool => v.length = l /\ valB v = k
  | 0, k, h => by
    have hk : k = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le k)
    exact Exists.intro [] (And.intro rfl hk.symm)
  | l + 1, k, h => by
    have ⟨j, b, hk⟩ := half k
    have hj : j < pow2 l := by
      cases Nat.lt_or_ge j (pow2 l) with
      | inl hl => exact hl
      | inr hg =>
        exfalso
        have h2 : pow2 l + pow2 l <= k := by
          rw [hk]
          refine Nat.le_trans ?_ (Nat.le_add_left _ _)
          have e2 : 2 * j = j + j := by lib_nat
          rw [e2]
          exact Nat.add_le_add hg hg
        exact Nat.not_succ_le_self _ (Nat.le_trans h h2)
    have ⟨v, hv, hval⟩ := exists_val l j hj
    refine Exists.intro (b :: v) (And.intro (congrArg Nat.succ hv) ?_)
    show bv b + 2 * valB v = k
    rw [hval, hk]

theorem count_ge_one (g : List Bool -> Bool) : forall (A : List (List Bool)) (v : List Bool),
    InL v A -> g v = true -> 1 <= count g A
  | [], _, h, _ => False.elim h
  | q :: qs, v, h, hg => by
    show 1 <= count g qs + (match g q with | true => 1 | false => 0)
    cases h with
    | inl hq =>
      rw [← hq, hg]
      exact Nat.le_add_left _ _
    | inr hq => exact Nat.le_trans (count_ge_one g qs v hq hg) (Nat.le_add_right _ _)

/-- At least one l-bit pattern gives the index k. -/
theorem cnt_val (l M k : Nat) (hk : k <= M) (hkl : k < pow2 l) :
    1 <= count (fun v => Nat.beq (cl (valB v) M) k) (allBits l) := by
  have ⟨v, hv, hval⟩ := exists_val l k hkl
  have hm := allBits_complete v
  rw [hv] at hm
  refine count_ge_one _ _ v hm ?_
  show Nat.beq (cl (valB v) M) k = true
  rw [hval, cl_eq k M hk]
  exact Found.Owf18.beq_self k

/-- The isolation count only reads the first k n seed bits. -/
theorem nIso_app (f : List Bool -> List Bool) (n k : Nat) (x h q : List Bool) (hx : x.length = n)
    (hh : k * n <= h.length) : nIso f n k x (h ++ q) = nIso f n k x h := by
  unfold nIso
  refine Found.Owf3.count_ext_len n _ _ (fun x' hx' => ?_)
  rw [rT_app_le k x h q (by rw [hx]; exact hh), rT_app_le k x' h q (by rw [hx']; exact hh)]

end Found.Owf99

#print axioms Found.Owf99.cl_le
#print axioms Found.Owf99.cl_eq
#print axioms Found.Owf99.half
#print axioms Found.Owf99.exists_val
#print axioms Found.Owf99.count_ge_one
#print axioms Found.Owf99.cnt_val
#print axioms Found.Owf99.nIso_app
