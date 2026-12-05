/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 214. found/Owf214 -- the block length and the good candidate index (T332L, the
  general generator, P5a 4).

  The block input length is Nb n = Nl kI n + lgC n (so nOf (Nl kI) (Nb n) = n and the isolated
  right guesses have density at least 1 / pDl (Owf110.sgI_count)).  Every Good index is at most
  T K (the real mean is at most 2^K R K), so the first-hash length m1 = bl K (t + 1) + 1 - m2 is
  positive; and a Good index exists.
    * Nb, nb_ge, nb_nOf, nb_dense;
    * good_le, good_ex;
    * fool_cand: Owf213.cand_goodP at the block length Nb n, for every Good m2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf213

namespace Found.Owf214

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf8 (sumL)
open Found.Owf27 (StrongOWa)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf93 (sgI)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf118 (realS unifS)
open Found.Owf120 (Good exists_good)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pDl pB pG pd pL)
open Found.Owf212 (encN)

def Nb (n : Nat) : Nat := Nl kI n + lgC n

theorem nb_ge (n : Nat) : n <= Nb n := Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)

theorem lgC_le (n : Nat) : lgC n <= n + 2 :=
  Found.Owf77.clog_le (n + 2) (n + 2) (Found.Owf73.le_pow2 (n + 2))

theorem nb_nOf (n : Nat) : nOf (Nl kI) (Nb n) = n := by
  refine Found.Owf190.nOf_char (Nb n) n ?_ ?_
  · show (n + 1) * (n + 1) <= n + (n + 1) * n + lgC n + 1
    exact Nat.le.intro (k := lgC n) (by generalize lgC n = A; lib_nat)
  · show n + (n + 1) * n + lgC n + 1 + 1 <= (n + 2) * (n + 2)
    have h := lgC_le n
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h _) 1) 1) ?_
    exact Nat.le.intro (k := n) (by lib_nat)

theorem nb_dense (f : List Bool -> List Bool) (n : Nat) :
    pow2 (Nb n) <= count (sgI f (kfG lgC) (Nb n)) (allBits (Nb n)) * pDl (Nb n) := by
  have h := Found.Owf110.sgI_count f lgC Found.Owf123.lgC_big n 0 (Nb n)
    (by show n + (n + 1) * n + lgC n = n + ((n + 1) * n + (lgC n + 0)); generalize lgC n = A; lib_nat) (nb_nOf n)
  refine Nat.le_trans h ?_
  rw [Found.Owf10.mul_assoc']
  refine Nat.mul_le_mul_left _ ?_
  have h1 : pow2 (lgC n) <= (n + 2) + (n + 2) := Found.Owf73.clog_dn (n + 2) (Nat.le_add_left 1 (n + 1))
  show 2 * pow2 (lgC n) <= 4 * (Nb n + 2)
  refine Nat.le_trans (Nat.mul_le_mul_left 2 h1) ?_
  refine Nat.le_trans (Nat.le_of_eq (by lib_nat : 2 * (n + 2 + (n + 2)) = 4 * (n + 2))) ?_
  exact Nat.mul_le_mul_left 4 (Nat.add_le_add_right (nb_ge n) 2)

theorem good_le (T a R P0 c' ee m2 K : Nat) (hRP : 1 <= R * P0) (ha : a <= P0 * (R * K))
    (hg : Good T a R P0 c' ee m2) : m2 <= T * K := by
  have ⟨q, r, hq, _, hc⟩ := hg
  have h1 : q * (R * P0) <= T * K * (R * P0) := by
    refine Nat.le_trans (Nat.le_trans (Nat.le_add_right _ r) (Nat.le_of_eq hq.symm)) ?_
    refine Nat.le_trans (Nat.mul_le_mul_left T ha) (Nat.le_of_eq ?_)
    lib_nat
  have hqT : q <= T * K := by
    refine Found.Owf10.mul_cancel_le (R * P0) q (T * K) hRP ?_
    rw [Nat.mul_comm (R * P0) q, Nat.mul_comm (R * P0) (T * K)]
    exact h1
  cases hc with
  | inl h => rw [h.2]; exact Nat.zero_le _
  | inr h => exact Nat.le_trans (Nat.le_trans (Nat.le_add_left m2 _) (Nat.le_of_eq h)) hqT

theorem good_ex (f : List Bool -> List Bool) (N : Nat) :
    Exists fun m2 => m2 <= pL N * pG N * (N + N) /\
      Good (pL N * pG N) (sumL (gRh (pcB (RBu (FG (kfG lgC) f) N) (N + N)) (pL N * pG N)) (allBits (N + N)))
        (pL N * pG N) (pow2 (N + N)) ((N + N) * (pG N * pd N + N * pL N) + 1) N m2 := by
  have hRP : 1 <= pL N * pG N * pow2 (N + N) :=
    Found.Owf211.one_le_mul (Found.Owf211.one_le_LG N) (Found.Owf1.pow2_pos _)
  have ⟨m2, hm⟩ := exists_good (pL N * pG N)
    (sumL (gRh (pcB (RBu (FG (kfG lgC) f) N) (N + N)) (pL N * pG N)) (allBits (N + N)))
    (pL N * pG N) (pow2 (N + N)) ((N + N) * (pG N * pd N + N * pL N) + 1) N hRP
  refine Exists.intro m2 (And.intro ?_ hm)
  refine good_le _ _ _ _ _ _ m2 (N + N) hRP ?_ hm
  refine Nat.le_trans (Found.Owf115.sum_le_const (N + N) _ _ (fun u => ?_)) (Nat.le_of_eq (Nat.mul_comm _ _))
  exact Found.Owf115.gRh_le _ (N + N) _ (fun u' => Found.Owf115.pcB_le _ (N + N) u') u

/-- The good candidate at the block length Nb n. -/
theorem fool_cand (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 : Nat),
      t + 1 = pL (Nb n) * pG (Nb n) ->
      Good (pL (Nb n) * pG (Nb n)) (sumL (gRh (pcB (RBu (FG (kfG lgC) f) (Nb n)) (Nb n + Nb n)) (pL (Nb n) * pG (Nb n)))
          (allBits (Nb n + Nb n)))
        (pL (Nb n) * pG (Nb n)) (pow2 (Nb n + Nb n)) ((Nb n + Nb n) * (pG (Nb n) * pd (Nb n) + Nb n * pL (Nb n)) + 1)
        (Nb n) m2 ->
      m1 + m2 = bl (Nb n + Nb n) (t + 1) + 1 ->
      realS RMN encN (FG (kfG lgC) f) (LFG (kfG lgC) f) D b (Nb n) a t m1 m2 * 2 * (pe e (Nb n) + 2) *
          pow2 (Nb n) * pow2 (Nb n + 1) <=
        unifS RMN encN (LFG (kfG lgC) f) D b (Nb n) a t m1 m2 * (pe e (Nb n) + 2) * pow2 (Nb n) * pow2 (Nb n + 1) +
        pow2 (m2 * bl (Nb n + Nb n) (t + 1)) * pow2 m2 *
          pow2 (m1 * ((t + 1) * (LFG (kfG lgC) f (Nb n) + (Nb n + 1)))) * pow2 m1 *
          ((pe e (Nb n) + 2) * 2 * pow2 (Nb n + 1) + (pe e (Nb n) + 2) * 6 * pow2 (Nb n) +
            (t + 1) * pow2 (Nb n) * pow2 (Nb n + 1)) := by
  have ⟨n0, h0⟩ := Found.Owf213.cand_goodP f hf Lf hlf cf hLf hw D b e
  refine Exists.intro (n0 + 1) (fun n hn a t m1 m2 ht hg hm => ?_)
  have hn0 : n0 <= Nb n := Nat.le_trans (Nat.le_trans (Nat.le_add_right n0 1) hn) (nb_ge n)
  have h2 : 2 <= Nb n := by
    have h1 : 1 <= n := Nat.le_trans (Nat.le_add_left 1 n0) hn
    show 2 <= n + (n + 1) * n + lgC n
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.add_le_add h1 (Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm)
      (Nat.mul_le_mul_right n (Nat.le_add_left 1 n))))) (Nat.le_refl _)
  exact h0 (Nb n) hn0 a t m1 m2 ht h2 (nb_dense f n) hg hm

end Found.Owf214

#print axioms Found.Owf214.nb_ge
#print axioms Found.Owf214.lgC_le
#print axioms Found.Owf214.nb_nOf
#print axioms Found.Owf214.nb_dense
#print axioms Found.Owf214.good_le
#print axioms Found.Owf214.good_ex
#print axioms Found.Owf214.fool_cand
