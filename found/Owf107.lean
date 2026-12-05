/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 107. found/Owf107 -- the generator assembly, step C (computational): the real blocks
  can be replaced by the pseudo blocks under the first hash.  From an advice distinguisher D on
  (s1 ++ h1) ++ q, the copy law (prefix [], suffix q) and the hash law give a distinguisher on
  the t + 1 block outputs; piece 96 (blocks unpredictable on sg) and the seed-string form of the
  hybrid ends (piece 104) give, for all large n and all a, t, m1, s1, q,
      2^(t+1) * #{W : D((s1 ++ rT m1 (Gt RBu W) s1) ++ q)} * E
        <= #{W' : D((s1 ++ rT m1 (Gt PBu W') s1) ++ q)} * E + gap,
  E = e(n) + 2, gap = (t+1) (2 * 4^n)^t (2 * 4^n).
    * stepC: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf106

namespace Found.Owf107

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf28 (PredLaw)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw H_ext)
open Found.Owf83 (bl)
open Found.Owf87 (HardOn)
open Found.Owf94 (Gt)
open Found.Owf96 (copy_dist_sig)
open Found.Owf100 (RBu PBu)
open Found.Owf104 (H_real H_pseudo)

theorem stepC (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (sg : Nat -> List Bool -> Bool) (encPQ : List Bool -> List Bool -> List Bool -> List Bool)
    (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardOn M encA F sg) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 : Nat) (s1 q : List Bool),
      pow2 (t + 1) * sumL (fun W => bv (acc M D (pe b n) (encA a ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ q))))
          (allBits (bl (n + n) (t + 1))) * (pe e n + 2) <=
        sumL (fun W => bv (acc M D (pe b n) (encA a ((s1 ++ rT m1 (Gt (PBu F (sg n) n) (n + (n + 1)) (t + 1) W) s1) ++ q))))
            (allBits (bl (n + (n + 1)) (t + 1))) * (pe e n + 2) +
          (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) := by
  cases hcl D b with
  | intro D1 h1 =>
    cases h1 with
    | intro b1 h1 =>
      cases hhl D1 b1 with
      | intro D2 h2 =>
        cases h2 with
        | intro b2 h2 =>
          cases copy_dist_sig M encA F sg encPQ hc hl hcl D2 b2 e with
          | intro n0 hn0 =>
            refine Exists.intro n0 (fun n hn a t m1 s1 q => ?_)
            have c := hn0 n hn (encS m1 s1 (encPQ [] q a)) t
            have hd : forall w, acc M D2 (pe b2 n) (encA (encS m1 s1 (encPQ [] q a)) w) =
                acc M D (pe b n) (encA a ((s1 ++ rT m1 w s1) ++ q)) :=
              fun w => (h2 n m1 s1 (encPQ [] q a) w).trans (h1 n [] q a (s1 ++ rT m1 w s1))
            rw [H_ext _ _ hd, H_ext _ _ hd, H_real, H_pseudo] at c
            exact c

end Found.Owf107

#print axioms Found.Owf107.stepC
