/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 253. found/Owf253 -- one fooled candidate makes the XOR of all candidates fool
  (T332L, P5d).

  If every candidate output has length L, the XOR law (hlaw) moves D to D'', and the candidate at
  position k = |ls1| fools D'' (hsec), then the XOR of all candidate outputs on one concatenated
  seed of length sum ls1 + (n1 + sum ls2) fools D (xor_all; Owf252.xor_mid with Owf241.xor_seed).
    * allLen_app, allLen_outs, xor_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf252

namespace Found.Owf253

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf19 (xorL)
open Found.Owf37 (tk dp)
open Found.Owf240 (xorAll AllLen len_xorAll)
open Found.Owf241 (sMid sOut)
open Found.Owf252 (sumN outs)

theorem allLen_app (L : Nat) : forall (x y : List (List Bool)), AllLen L x -> AllLen L y -> AllLen L (x ++ y)
  | [], _, _, hy => hy
  | _ :: x, y, hx, hy => And.intro hx.1 (allLen_app L x y hx.2 hy)

theorem allLen_outs (Gi : Nat -> List Bool -> List Bool) (L : Nat) (hG : forall i s, (Gi i s).length = L) :
    forall (ls : List Nat) (i : Nat) (w : List Bool), AllLen L (outs Gi i ls w)
  | [], _, _ => True.intro
  | n :: ls, i, w => And.intro (hG i (tk n w)) (allLen_outs Gi L hG ls (i + 1) (dp n w))

theorem xor_all (M : OM) (encA encX : List Bool -> List Bool -> List Bool) (D D'' : M.Prog) (b b'' : PE) (N : Nat)
    (Gi : Nat -> List Bool -> List Bool) (L F : Nat) (hG : forall i s, (Gi i s).length = L)
    (ls1 ls2 : List Nat) (n1 : Nat)
    (hlaw : forall y a w, y.length = L -> w.length = L ->
      acc M D'' (pe b'' N) (encA (encX y a) w) = acc M D (pe b N) (encA a (xorL y w)))
    (hsec : forall a', count (fun s => acc M D'' (pe b'' N) (encA a' (Gi ls1.length s))) (allBits n1) * pow2 L * F <=
      count (fun u => acc M D'' (pe b'' N) (encA a' u)) (allBits L) * pow2 n1 * F + pow2 (n1 + L))
    (a : List Bool) :
    count (fun w => acc M D (pe b N) (encA a (xorAll L (outs Gi 0 (ls1 ++ n1 :: ls2) w))))
        (allBits (sumN ls1 + (n1 + sumN ls2))) * pow2 L * F <=
      count (fun u => acc M D (pe b N) (encA a u)) (allBits L) * pow2 n1 * pow2 (sumN ls1 + sumN ls2) * F +
        pow2 (sumN ls1 + sumN ls2) * pow2 (n1 + L) := by
  have e : count (fun w => acc M D (pe b N) (encA a (xorAll L (outs Gi 0 (ls1 ++ n1 :: ls2) w))))
        (allBits (sumN ls1 + (n1 + sumN ls2))) =
      count (fun w => acc M D (pe b N) (encA a (xorL
          (xorAll L (outs Gi 0 ls1 (tk (sumN ls1) (sOut (sumN ls1) n1 w)) ++
            outs Gi (ls1.length + 1) ls2 (dp (sumN ls1) (sOut (sumN ls1) n1 w))))
          (Gi ls1.length (sMid (sumN ls1) n1 w)))))
        (allBits (sumN ls1 + (n1 + sumN ls2))) :=
    Found.Owf3.count_ext_len _ _ _ (fun w hw => by
      show acc M D (pe b N) (encA a (xorAll L (outs Gi 0 (ls1 ++ n1 :: ls2) w))) = _
      rw [Found.Owf252.xor_mid Gi L ls1 ls2 n1 w hw])
  rw [e]
  exact Found.Owf241.xor_seed M encA encX D D'' b b'' N (Gi ls1.length)
    (fun pq => xorAll L (outs Gi 0 ls1 (tk (sumN ls1) pq) ++ outs Gi (ls1.length + 1) ls2 (dp (sumN ls1) pq)))
    n1 (sumN ls1) (sumN ls2) L F
    (fun pq => len_xorAll L _ (allLen_app L _ _ (allLen_outs Gi L hG ls1 0 _) (allLen_outs Gi L hG ls2 _ _)))
    (fun s _ => hG _ s) hlaw hsec a

end Found.Owf253

#print axioms Found.Owf253.allLen_app
#print axioms Found.Owf253.allLen_outs
#print axioms Found.Owf253.xor_all
