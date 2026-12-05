/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 237. found/Owf237 -- the XOR combination at one seed length (T332L, the general
  generator, P5d 1).

  If D'' (advice y, a; string w) acts as D on (a, y xor w) for |y| = L, and A fools D'' at one
  seed length n1 against every advice (in the form of Owf233.stretch_at), then
  q, s to B q xor A s fools D at seed length nB + n1 (the other part's seed q is moved into the
  advice and the uniform count is invariant under the shift by B q, Owf19.count_shift).
    * xor_sec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf233
import found.Owf236

namespace Found.Owf237

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_mulR sumL_const)
open Found.Owf19 (xorL count_shift)

theorem xor_sec (M : OM) (encA encX : List Bool -> List Bool -> List Bool) (D D'' : M.Prog) (b b'' : PE) (N : Nat)
    (A B : List Bool -> List Bool) (n1 nB L F : Nat) (hB : forall q, (B q).length = L)
    (hA : forall s, s.length = n1 -> (A s).length = L)
    (hlaw : forall y a w, y.length = L -> w.length = L ->
      acc M D'' (pe b'' N) (encA (encX y a) w) = acc M D (pe b N) (encA a (xorL y w)))
    (hsec : forall a', count (fun s => acc M D'' (pe b'' N) (encA a' (A s))) (allBits n1) * pow2 L * F <=
      count (fun u => acc M D'' (pe b'' N) (encA a' u)) (allBits L) * pow2 n1 * F + pow2 (n1 + L))
    (a : List Bool) :
    sumL (fun q => count (fun s => acc M D (pe b N) (encA a (xorL (B q) (A s)))) (allBits n1)) (allBits nB) *
        pow2 L * F <=
      count (fun u => acc M D (pe b N) (encA a u)) (allBits L) * pow2 n1 * pow2 nB * F + pow2 nB * pow2 (n1 + L) := by
  have hq : forall q, count (fun s => acc M D (pe b N) (encA a (xorL (B q) (A s)))) (allBits n1) * pow2 L * F <=
      count (fun u => acc M D (pe b N) (encA a u)) (allBits L) * pow2 n1 * F + pow2 (n1 + L) := by
    intro q
    have e1 : count (fun s => acc M D (pe b N) (encA a (xorL (B q) (A s)))) (allBits n1) =
        count (fun s => acc M D'' (pe b'' N) (encA (encX (B q) a) (A s))) (allBits n1) :=
      Found.Owf3.count_ext_len n1 _ _ (fun s hs => (hlaw (B q) a (A s) (hB q) (hA s hs)).symm)
    have e2 : count (fun u => acc M D'' (pe b'' N) (encA (encX (B q) a) u)) (allBits L) =
        count (fun u => acc M D (pe b N) (encA a u)) (allBits L) :=
      (Found.Owf3.count_ext_len L _ _ (fun u hu => hlaw (B q) a u (hB q) hu)).trans
        (count_shift L (B q) (fun u => acc M D (pe b N) (encA a u)) (hB q))
    have t := hsec (encX (B q) a)
    rw [e2] at t
    rw [e1]
    exact t
  have hs := sumL_mono (fun q => count (fun s => acc M D (pe b N) (encA a (xorL (B q) (A s)))) (allBits n1) * pow2 L * F)
    (fun _ => count (fun u => acc M D (pe b N) (encA a u)) (allBits L) * pow2 n1 * F + pow2 (n1 + L)) (allBits nB)
    (fun q _ => hq q)
  rw [sumL_mulR, sumL_mulR] at hs
  have t := sumL_const (count (fun u => acc M D (pe b N) (encA a u)) (allBits L) * pow2 n1 * F + pow2 (n1 + L)) (allBits nB)
  rw [len_allBits] at t
  refine Nat.le_trans hs (Nat.le_trans t (Nat.le_of_eq ?_))
  generalize count (fun u => acc M D (pe b N) (encA a u)) (allBits L) = c
  generalize pow2 n1 = x
  generalize pow2 nB = y
  generalize pow2 (n1 + L) = z
  lib_nat

end Found.Owf237

#print axioms Found.Owf237.xor_sec
