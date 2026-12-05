/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 110. found/Owf110 -- the isolated right guesses are not rare.  With the guess read
  from lg(n) seed bits placed after the (n+1) n hash bits,
      kfG lg n s = cl (valB (bits (n+1) n .. (n+1) n + lg n of s)) (n + 1),
  and n + 1 < 2^lg(n), every input length N = n + ((n+1) n + (lg n + q)) with nOf N = n has
      2^N <= #{w : sgI w} * 2 * 2^lg(n):
  for each x one guess pattern g0 has value kv(x), and for that guess at least half of the hash
  seeds isolate x (piece 92, since 2 pc(x) <= 2^kv(x)); the hash count reads only the first
  kv(x) n seed bits (piece 99).
    * sumL_ge_mem, compl_half: a sum is at least a term; complement halves;
    * iso_cnt: 2^((n+1)n) <= #{h : nIso(h) = 1} * 2;
    * kfG, kfG_le, kfG_at, sgI_at: the guess and the part on decomposed seeds;
    * sgI_count: the lower bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf109

namespace Found.Owf110

open Found.Pnp8 (allBits InL allBits_len allBits_complete)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_add sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Owf21 (sumL_split)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf71 (pc)
open Found.Owf73 (clog clog_up)
open Found.Owf77 (kv kv_le)
open Found.Owf81 (kI)
open Found.Owf92 (nIso iso_half)
open Found.Owf93 (sgI)
open Found.Owf99 (valB cl cl_le cl_eq exists_val nIso_app)

theorem sumL_ge_mem (g : List Bool -> Nat) : forall (A : List (List Bool)) (a : List Bool), InL a A -> g a <= sumL g A
  | [], _, h => False.elim h
  | x :: A, a, h => by
    show g a <= sumL g A + g x
    cases h with
    | inl hq => rw [hq]; exact Nat.le_add_left _ _
    | inr hq => exact Nat.le_trans (sumL_ge_mem g A a hq) (Nat.le_add_right _ _)

theorem compl_half (g : List Bool -> Bool) (k : Nat) (h : count (fun s => !(g s)) (allBits k) * 2 <= pow2 k) :
    pow2 k <= count g (allBits k) * 2 := by
  have hs : count g (allBits k) + count (fun s => !(g s)) (allBits k) = pow2 k := by
    rw [← sumL_bv, ← sumL_bv, ← sumL_add]
    rw [sumL_congr _ (fun _ => 1) (fun s => by
      show bv (g s) + bv (!(g s)) = 1
      cases g s <;> rfl)]
    rw [sumL_const_eq, len_allBits, Nat.mul_one]
  rw [← hs] at h ⊢
  revert h
  generalize count g (allBits k) = cP
  generalize count (fun s => !(g s)) (allBits k) = cN
  intro h
  have e1 : cN * 2 = cN + cN := by lib_nat
  rw [e1] at h
  have hle : cN <= cP := by
    cases Nat.lt_or_ge cP cN with
    | inr g' => exact g'
    | inl l =>
      exfalso
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h (Nat.add_lt_add_right l cN))
  have e2 : cP * 2 = cP + cP := by lib_nat
  rw [e2]
  exact Nat.add_le_add_left hle cP

theorem iso_cnt (f : List Bool -> List Bool) (n : Nat) (x : List Bool) (hx : x.length = n) :
    pow2 ((n + 1) * n) <= count (fun h => Nat.beq (nIso f n (kv f n x) x h) 1) (allBits ((n + 1) * n)) * 2 := by
  have hm := kv_le f n x
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ (Nat.mul_le_mul_right n hm)
  rw [← hr]
  have hpc : pc f n x * 2 <= pow2 (kv f n x) := by
    show pc f n x * 2 <= pow2 (clog (pc f n x)) + pow2 (clog (pc f n x))
    have := clog_up (pc f n x)
    have e : pc f n x * 2 = pc f n x + pc f n x := by lib_nat
    rw [e]
    exact Nat.add_le_add this this
  have hh := compl_half _ _ (iso_half f n (kv f n x) x hx hpc)
  have ec : count (fun h => Nat.beq (nIso f n (kv f n x) x h) 1) (allBits (kv f n x * n + r)) =
      count (fun h => Nat.beq (nIso f n (kv f n x) x h) 1) (allBits (kv f n x * n)) * pow2 r := by
    rw [← sumL_bv, sumL_split r (kv f n x * n), ← sumL_bv, ← sumL_mulR]
    refine sumL_congr_mem _ _ _ (fun h1 hm1 => ?_)
    have hl1 := allBits_len _ h1 hm1
    show sumL (fun h2 => bv (Nat.beq (nIso f n (kv f n x) x (h1 ++ h2)) 1)) (allBits r) =
      bv (Nat.beq (nIso f n (kv f n x) x h1) 1) * pow2 r
    have e : sumL (fun h2 => bv (Nat.beq (nIso f n (kv f n x) x (h1 ++ h2)) 1)) (allBits r) =
        sumL (fun _ => bv (Nat.beq (nIso f n (kv f n x) x h1) 1)) (allBits r) :=
      sumL_congr _ _ (fun h2 => by rw [nIso_app f n (kv f n x) x h1 h2 hx (Nat.le_of_eq hl1.symm)]) _
    rw [e, sumL_const_eq, len_allBits, Nat.mul_comm]
  rw [ec, Found.Owf5.pow2_add]
  revert hh
  generalize count (fun h => Nat.beq (nIso f n (kv f n x) x h) 1) (allBits (kv f n x * n)) = c
  generalize pow2 (kv f n x * n) = A
  generalize pow2 r = B
  intro hh
  have e : c * B * 2 = c * 2 * B := by lib_nat
  rw [e]
  exact Nat.mul_le_mul_right B hh

/-- The guess read after the hash bits. -/
def kfG (lg : Nat -> Nat) (n : Nat) (s : List Bool) : Nat := cl (valB (tk (lg n) (dp ((n + 1) * n) s))) (n + 1)

theorem kfG_le (lg : Nat -> Nat) (n : Nat) (s : List Bool) : kfG lg n s <= n + 1 := cl_le _ _

theorem kfG_at (lg : Nat -> Nat) (n : Nat) (h g q : List Bool) (hh : h.length = (n + 1) * n)
    (hg : g.length = lg n) : kfG lg n (h ++ (g ++ q)) = cl (valB g) (n + 1) := by
  unfold kfG
  rw [dp_app' _ h _ hh, tk_app' _ g q hg]

theorem sgI_at (f : List Bool -> List Bool) (lg : Nat -> Nat) (N n : Nat) (x h g q : List Bool)
    (hn : nOf (Nl kI) N = n) (hx : x.length = n) (hh : h.length = (n + 1) * n) (hg : g.length = lg n)
    (hv : valB g = kv f n x) :
    sgI f (kfG lg) N (x ++ (h ++ (g ++ q))) = Nat.beq (nIso f n (kv f n x) x h) 1 := by
  unfold sgI Found.Owf91.sgS
  rw [hn, tk_app' n x _ hx, dp_app' n x _ hx, kfG_at lg n h g q hh hg, hv, cl_eq _ _ (kv_le f n x),
    Found.Owf18.beq_self, nIso_app f n (kv f n x) x h (g ++ q) hx
      (by rw [hh]; exact Nat.mul_le_mul_right n (kv_le f n x))]
  rfl

/-- The isolated right guesses are not rare. -/
theorem sgI_count (f : List Bool -> List Bool) (lg : Nat -> Nat) (hlg : forall n, n + 1 < pow2 (lg n))
    (n q N : Nat) (hN : N = n + ((n + 1) * n + (lg n + q))) (hn : nOf (Nl kI) N = n) :
    pow2 N <= count (sgI f (kfG lg) N) (allBits N) * 2 * pow2 (lg n) := by
  have eA : allBits N = allBits (n + ((n + 1) * n + (lg n + q))) := by rw [hN]
  have eP : pow2 N = pow2 (n + ((n + 1) * n + (lg n + q))) := by rw [hN]
  rw [eP, eA, ← sumL_bv, sumL_split ((n + 1) * n + (lg n + q)) n, Found.Owf5.pow2_add, ← len_allBits n,
    ← sumL_const_eq, ← sumL_mulR, ← sumL_mulR]
  refine sumL_mono _ _ _ (fun x hxm => ?_)
  have hx := allBits_len n x hxm
  show pow2 ((n + 1) * n + (lg n + q)) <=
    sumL (fun s => bv (sgI f (kfG lg) N (x ++ s))) (allBits ((n + 1) * n + (lg n + q))) * 2 * pow2 (lg n)
  have ⟨g0, hg0, hv0⟩ := exists_val (lg n) (kv f n x) (Nat.lt_of_le_of_lt (kv_le f n x) (hlg n))
  have hlow : count (fun h => Nat.beq (nIso f n (kv f n x) x h) 1) (allBits ((n + 1) * n)) * pow2 q <=
      sumL (fun s => bv (sgI f (kfG lg) N (x ++ s))) (allBits ((n + 1) * n + (lg n + q))) := by
    rw [sumL_split (lg n + q) ((n + 1) * n), ← sumL_bv, ← sumL_mulR]
    refine sumL_mono _ _ _ (fun h hhm => ?_)
    have hh := allBits_len _ h hhm
    show bv (Nat.beq (nIso f n (kv f n x) x h) 1) * pow2 q <=
      sumL (fun s => bv (sgI f (kfG lg) N (x ++ (h ++ s)))) (allBits (lg n + q))
    rw [sumL_split q (lg n)]
    have hmem : InL g0 (allBits (lg n)) := by
      have := allBits_complete g0
      rw [hg0] at this
      exact this
    refine Nat.le_trans ?_ (sumL_ge_mem (fun g => sumL (fun s => bv (sgI f (kfG lg) N (x ++ (h ++ (g ++ s)))))
      (allBits q)) _ g0 hmem)
    show bv (Nat.beq (nIso f n (kv f n x) x h) 1) * pow2 q <=
      sumL (fun s => bv (sgI f (kfG lg) N (x ++ (h ++ (g0 ++ s))))) (allBits q)
    have e : sumL (fun s => bv (sgI f (kfG lg) N (x ++ (h ++ (g0 ++ s))))) (allBits q) =
        sumL (fun _ => bv (Nat.beq (nIso f n (kv f n x) x h) 1)) (allBits q) :=
      sumL_congr _ _ (fun s => by rw [sgI_at f lg N n x h g0 s hn hx hh hg0 hv0]) _
    rw [e, sumL_const_eq, len_allBits, Nat.mul_comm]
    exact Nat.le_refl _
  have hiso := iso_cnt f n x hx
  rw [Found.Owf5.pow2_add]
  revert hlow hiso
  generalize count (fun h => Nat.beq (nIso f n (kv f n x) x h) 1) (allBits ((n + 1) * n)) = c
  generalize sumL (fun s => bv (sgI f (kfG lg) N (x ++ s))) (allBits ((n + 1) * n + (lg n + q))) = S
  generalize pow2 ((n + 1) * n) = A
  intro hlow hiso
  rw [Found.Owf5.pow2_add]
  have t1 : A * (pow2 (lg n) * pow2 q) <= c * 2 * (pow2 (lg n) * pow2 q) := Nat.mul_le_mul_right _ hiso
  have e : c * 2 * (pow2 (lg n) * pow2 q) = c * pow2 q * 2 * pow2 (lg n) := by lib_nat
  rw [e] at t1
  exact Nat.le_trans t1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlow))

end Found.Owf110

#print axioms Found.Owf110.sumL_ge_mem
#print axioms Found.Owf110.compl_half
#print axioms Found.Owf110.iso_cnt
#print axioms Found.Owf110.kfG_le
#print axioms Found.Owf110.kfG_at
#print axioms Found.Owf110.sgI_at
#print axioms Found.Owf110.sgI_count
