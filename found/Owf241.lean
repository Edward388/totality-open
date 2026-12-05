/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 241. found/Owf241 -- the XOR bound over one concatenated seed (T332L, P5d).

  For a seed w = p ++ (s ++ q) with |p| = nP, |s| = n1, |q| = nQ, the count of seeds w with
  g (p ++ q) s equals the sum over pq of length nP + nQ of the count over s (xor_split).  With
  Owf237.xor_sec this gives the XOR bound with the good candidate seed s in the middle of the
  seed and the other seeds p, q around it (xor_seed).
    * xor_split, xor_seed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf240

namespace Found.Owf241

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL)
open Found.Owf21 (sumL_split)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')

/-- The seed of the good candidate sits between the other seeds. -/
def sMid (nP n1 : Nat) (w : List Bool) : List Bool := tk n1 (dp nP w)

/-- The other seeds, p ++ q. -/
def sOut (nP n1 : Nat) (w : List Bool) : List Bool := tk nP w ++ dp n1 (dp nP w)

theorem xor_split (nP n1 nQ : Nat) (g : List Bool -> List Bool -> Bool) :
    count (fun w => g (sOut nP n1 w) (sMid nP n1 w)) (allBits (nP + (n1 + nQ))) =
      sumL (fun pq => count (fun s => g pq s) (allBits n1)) (allBits (nP + nQ)) := by
  rw [← sumL_bv, sumL_split (n1 + nQ) nP, sumL_split nQ nP]
  refine sumL_congr_mem _ _ _ (fun p hp => ?_)
  have lp := allBits_len _ p hp
  show sumL (fun v => bv (g (sOut nP n1 (p ++ v)) (sMid nP n1 (p ++ v)))) (allBits (n1 + nQ)) = _
  rw [sumL_split nQ n1]
  have e1 : sumL (fun s => sumL (fun q => bv (g (sOut nP n1 (p ++ (s ++ q))) (sMid nP n1 (p ++ (s ++ q)))))
        (allBits nQ)) (allBits n1) =
      sumL (fun s => sumL (fun q => bv (g (p ++ q) s)) (allBits nQ)) (allBits n1) := by
    refine sumL_congr_mem _ _ _ (fun s hs => ?_)
    have ls := allBits_len _ s hs
    refine sumL_congr_mem _ _ _ (fun q _ => ?_)
    show bv (g (tk nP (p ++ (s ++ q)) ++ dp n1 (dp nP (p ++ (s ++ q)))) (tk n1 (dp nP (p ++ (s ++ q))))) =
      bv (g (p ++ q) s)
    rw [tk_app' nP p _ lp, dp_app' nP p _ lp, dp_app' n1 s q ls, tk_app' n1 s q ls]
  rw [e1, sumL_swap (fun s q => bv (g (p ++ q) s))]
  refine sumL_congr_mem _ _ _ (fun q _ => ?_)
  exact sumL_bv (fun s => g (p ++ q) s) (allBits n1)

theorem xor_seed (M : OM) (encA encX : List Bool -> List Bool -> List Bool) (D D'' : M.Prog) (b b'' : PE) (N : Nat)
    (A B : List Bool -> List Bool) (n1 nP nQ L F : Nat) (hB : forall q, (B q).length = L)
    (hA : forall s, s.length = n1 -> (A s).length = L)
    (hlaw : forall y a w, y.length = L -> w.length = L ->
      acc M D'' (pe b'' N) (encA (encX y a) w) = acc M D (pe b N) (encA a (xorL y w)))
    (hsec : forall a', count (fun s => acc M D'' (pe b'' N) (encA a' (A s))) (allBits n1) * pow2 L * F <=
      count (fun u => acc M D'' (pe b'' N) (encA a' u)) (allBits L) * pow2 n1 * F + pow2 (n1 + L))
    (a : List Bool) :
    count (fun w => acc M D (pe b N) (encA a (xorL (B (sOut nP n1 w)) (A (sMid nP n1 w)))))
        (allBits (nP + (n1 + nQ))) * pow2 L * F <=
      count (fun u => acc M D (pe b N) (encA a u)) (allBits L) * pow2 n1 * pow2 (nP + nQ) * F +
        pow2 (nP + nQ) * pow2 (n1 + L) := by
  rw [xor_split nP n1 nQ (fun pq s => acc M D (pe b N) (encA a (xorL (B pq) (A s))))]
  exact Found.Owf237.xor_sec M encA encX D D'' b b'' N A B n1 (nP + nQ) L F hB hA hlaw hsec a

end Found.Owf241

#print axioms Found.Owf241.xor_split
#print axioms Found.Owf241.xor_seed
