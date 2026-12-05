/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 262. found/Owf262 -- the combined generator fools in PRGa form at the seed lengths
  S(N) (T332L, P5e).

  At N = Nb n with t = pL N pG N - 1 and output length S + 1 (S = total seed length of all
  candidates), the combined generator Gfin (Owf256) satisfies, for every distinguisher D with fuel
  pe b N and every polynomial e0, at every large n:
      #{w : |w| = S, D(a, Gfin w)} 2 (e0(N) + 2) <= #{u : |u| = S + 1, D(a, u)} (e0(N) + 2) + 2^(S+1).
  (fool_all with L = LP, e = eP, c = lP; side conditions Owf261; Owf258.conv_prg.)
    * tOf, tOf_eq, fool_S.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf261

namespace Found.Owf262

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pG pL)
open Found.Owf212 (encN)
open Found.Owf214 (Nb)
open Found.Owf252 (sumN)
open Found.Owf256 (lsAll Gfin)
open Found.Owf261 (lP eP LP)

/-- t with t + 1 = pL N * pG N. -/
def tOf (N : Nat) : Nat := pL N * pG N - 1

theorem tOf_eq (N : Nat) : tOf N + 1 = pL N * pG N :=
  Found.Owf211.sub1 _ (Found.Owf211.one_le_LG N)

theorem fool_S (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (D : RMN.Prog) (b e0 : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun w => acc RMN D (pe b (Nb n)) (encN a
          (Gfin f (Nb n) (tOf (Nb n)) (sumN (lsAll f (Nb n) (tOf (Nb n))) + 1) w)))
          (allBits (sumN (lsAll f (Nb n) (tOf (Nb n))))) * 2 * (pe e0 (Nb n) + 2) <=
        count (fun u => acc RMN D (pe b (Nb n)) (encN a u)) (allBits (sumN (lsAll f (Nb n) (tOf (Nb n))) + 1)) *
            (pe e0 (Nb n) + 2) +
          pow2 (sumN (lsAll f (Nb n) (tOf (Nb n))) + 1) := by
  have ⟨n0, h0⟩ := Found.Owf256.fool_all f hf Lf hlf cf hLf hw (LP cf) (eP cf e0) (lP cf) D b
  have ⟨n1, h1⟩ := Found.Owf261.side_K cf e0
  refine Exists.intro (n0 + n1) (fun n hn a => ?_)
  have hn0 : n0 <= n := Nat.le_trans (Nat.le_add_right n0 n1) hn
  have hn1 : n1 <= Nb n := Nat.le_trans (Nat.le_trans (Nat.le_add_left n1 n0) hn) (Found.Owf214.nb_ge n)
  have ht := tOf_eq (Nb n)
  have hlc : sumN (lsAll f (Nb n) (tOf (Nb n))) + 1 <= pe (lP cf) (Nb n) :=
    Nat.add_le_add_right (Found.Owf260.S_poly f Lf hlf cf hLf (Nb n) (tOf (Nb n)) ht) 1
  have h := h0 n hn0 a (tOf (Nb n)) (sumN (lsAll f (Nb n) (tOf (Nb n))) + 1) (pe e0 (Nb n) + 2) ht
    (Nat.le_add_left 1 _) hlc (h1 (Nb n) _ hn1 hlc)
    (Found.Owf261.side_e cf e0 (Nb n) (tOf (Nb n)) _ hlc ht)
    (fun i hi => Found.Owf261.side_P f Lf hlf cf hLf (Nb n) (tOf (Nb n)) _ i ht hlc hi)
    (fun i hi => Found.Owf261.side_S f Lf hlf cf hLf (Nb n) (tOf (Nb n)) i ht hi)
  exact Found.Owf258.conv_prg _ _ _ _ h

end Found.Owf262

#print axioms Found.Owf262.tOf_eq
#print axioms Found.Owf262.fool_S
