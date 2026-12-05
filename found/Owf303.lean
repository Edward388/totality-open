/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 303. found/Owf303 -- the length split of the input length, computed (T332L,
  Liu--Pass backward, 12).

    * spl_cap2: 2^B <= 2 N + 2 along the split;
    * sst_len: the length of a state;
    * cf_spl: z |-> sst B N (2^B) with (B, N) = spl |z| is computed on every string
      (Owf229.cf_iterG with the step of Owf302, |z| iterations from sst 0 0 1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf302

namespace Found.Owf303

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Owf292 (ltB)
open Found.Owf296 (le_of_ltB)
open Found.Owf300 (spl spl_inv)
open Found.Owf302 (sst IsS sstep cf_sstep it_spl le_of_ltB_false)

theorem spl_cap2 : forall m, pow2 (spl m).1 <= (spl m).2 + (spl m).2 + 2
  | 0 => Nat.le_succ 1
  | m + 1 => by
    have ih := spl_cap2 m
    have iv := (spl_inv m).2
    cases hc : ltB ((spl m).2 + 1) (pow2 (spl m).1) with
    | true =>
      have e : spl (m + 1) = ((spl m).1, (spl m).2 + 1) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      show pow2 (spl m).1 <= ((spl m).2 + 1) + ((spl m).2 + 1) + 2
      refine Nat.le_trans ih ?_
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)) 2
    | false =>
      have e : spl (m + 1) = ((spl m).1 + 1, (spl m).2) := by
        show (match ltB ((spl m).2 + 1) (pow2 (spl m).1) with
          | true => ((spl m).1, (spl m).2 + 1) | false => ((spl m).1 + 1, (spl m).2)) = _
        rw [hc]
      rw [e]
      have hP : pow2 (spl m).1 <= (spl m).2 + 1 := le_of_ltB_false _ _ hc
      show pow2 (spl m).1 + pow2 (spl m).1 <= (spl m).2 + (spl m).2 + 2
      refine Nat.le_trans (Nat.add_le_add hP hP) (Nat.le_of_eq ?_)
      generalize (spl m).2 = N
      lib_nat

theorem sst_len (B N P : Nat) : (sst B N P).length = (B + B + 2) + ((N + N + 2) + ((P + P + 2) + 0)) := by
  unfold sst
  rw [enc_len, enc_len, enc_len, tr_len, tr_len, tr_len]
  try rfl

def splB : PE := .add (.mul (.c 8) .x) (.c 10)

theorem st_bound (B N P L : Nat) (hBN : B + N <= L) (hP : P <= N + N + 2) :
    (B + B + 2) + ((N + N + 2) + ((P + P + 2) + 0)) <= 8 * L + 10 := by
  have hB : B <= L := Nat.le_trans (Nat.le_add_right B N) hBN
  have hN : N <= L := Nat.le_trans (Nat.le_add_left N B) hBN
  have hP' : P <= L + L + 2 := Nat.le_trans hP (Nat.add_le_add_right (Nat.add_le_add hN hN) 2)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hB hB) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hN hN) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hP' hP') 2) 0))) (Nat.le_of_eq ?_)
  lib_nat

set_option maxHeartbeats 0 in
theorem cf_spl : CompF (fun _ => True) (fun z => sst (spl z.length).1 (spl z.length).2 (pow2 (spl z.length).1)) := by
  have cx0 : CompF (fun _ => True) (fun _ => sst 0 0 1) :=
    Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil _) (Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil _)
      (Found.Owf274.cf_cons2 _ _ _ (Found.Owf274.cf_one _) (Found.Owf222.cf_nil _)))
  have c := Found.Owf229.cf_iterG (fun _ => True) IsS sstep (fun _ => sst 0 0 1) (fun z => tr z.length)
    (fun z => z.length) cf_sstep cx0 (Found.Owf222.cf_len _) (fun _ _ => rfl) splB
    (fun z _ i hi => by
      rw [it_spl i]
      refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))) ?_
      rw [sst_len]
      exact st_bound _ _ _ _ (Nat.le_trans (Nat.le_of_eq (spl_inv i).1) (Nat.le_of_succ_le hi)) (spl_cap2 i))
  refine Found.Owf219.cf_ext _ _ _ c (fun z _ => ?_)
  show sst (spl z.length).1 (spl z.length).2 (pow2 (spl z.length).1) = iterL sstep z.length (sst 0 0 1)
  rw [it_spl]

end Found.Owf303

#print axioms Found.Owf303.spl_cap2
#print axioms Found.Owf303.sst_len
#print axioms Found.Owf303.st_bound
#print axioms Found.Owf303.cf_spl
