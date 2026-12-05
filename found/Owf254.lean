/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 254. found/Owf254 -- the XOR of all candidates fools D once one candidate fools the
  XOR adversary (T332L, P5d, RMN form).

  For D with fuel pe b and an output-length polynomial c, Owf238.xor_law gives D'' (fuel pe b'')
  that reads the advice y and the input w and runs D on y XOR w.  If at N every candidate output
  has length Lo <= pe c N and the candidate at position |ls1| fools D'' at N, then the XOR of all
  candidates on one concatenated seed fools D at N (Owf253.xor_all with encA = encN).
    * xor_fool.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf253

namespace Found.Owf254

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf143 (encPQu)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf240 (xorAll)
open Found.Owf252 (sumN outs)

theorem xor_fool (c : PE) (D : RMN.Prog) (b : PE) :
    Exists fun D'' : RMN.Prog => Exists fun b'' : PE =>
      forall (N : Nat) (Gi : Nat -> List Bool -> List Bool) (Lo F : Nat), Lo <= pe c N ->
        (forall i s, (Gi i s).length = Lo) ->
        forall (ls1 ls2 : List Nat) (n1 : Nat),
        (forall a', count (fun s => acc RMN D'' (pe b'' N) (encN a' (Gi ls1.length s))) (allBits n1) * pow2 Lo * F <=
          count (fun u => acc RMN D'' (pe b'' N) (encN a' u)) (allBits Lo) * pow2 n1 * F + pow2 (n1 + Lo)) ->
        forall a : List Bool,
        count (fun w => acc RMN D (pe b N) (encN a (xorAll Lo (outs Gi 0 (ls1 ++ n1 :: ls2) w))))
            (allBits (sumN ls1 + (n1 + sumN ls2))) * pow2 Lo * F <=
          count (fun u => acc RMN D (pe b N) (encN a u)) (allBits Lo) * pow2 n1 * pow2 (sumN ls1 + sumN ls2) * F +
            pow2 (sumN ls1 + sumN ls2) * pow2 (n1 + Lo) := by
  have ⟨D'', b'', hx⟩ := Found.Owf238.xor_law c D b
  refine Exists.intro D'' (Exists.intro b'' (fun N Gi Lo F hLo hG ls1 ls2 n1 hsec a => ?_))
  exact Found.Owf253.xor_all RMN encN (fun y a => encPQu N [] [] (enc y a)) D D'' b b'' N Gi Lo F hG ls1 ls2 n1
    (fun y a w hy hw => hx N y a w (hy.trans hw.symm) (Nat.le_trans (Nat.le_of_eq hw) hLo)) hsec a

end Found.Owf254

#print axioms Found.Owf254.xor_fool
