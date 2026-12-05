/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 121. found/Owf121 -- the candidate generator as a function on seeds.  For the block
  count t + 1, the first-hash length m1 and the second-hash length m2 (with
  Ls = m1 (t + 1)(LF n + n + 1), K0 = bl (n + n) (t + 1), Q2 = m2 K0), a seed
  s = s1 ++ (W ++ s2) with |s1| = Ls, |W| = K0, |s2| = Q2 is mapped to
      GC s = (s1 ++ h1_{s1}(Gt RBu W)) ++ (s2 ++ h2_{s2}(W)).
  Then the acceptance sum on generator outputs of piece 118 is the count over seeds, and the sum
  on uniform strings is the count over all strings of the output length:
      #{s : D(a, GC s)} = realS,   #{u : |u| = Ls + m1 + (Q2 + m2), D(a, u)} = unifS.
    * GC, real_count, unif_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf120

namespace Found.Owf121

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits allBits_len)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf21 (sumL_split)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf83 (bl)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu)
open Found.Owf118 (realS unifS)

/-- The candidate generator. -/
def GC (F : List Bool -> List Bool) (LF : Nat -> Nat) (n t m1 m2 : Nat) (s : List Bool) : List Bool :=
  (tk (m1 * ((t + 1) * (LF n + (n + 1)))) s ++
      rT m1 (Gt (RBu F n) (n + n) (t + 1) (tk (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s)))
        (tk (m1 * ((t + 1) * (LF n + (n + 1)))) s)) ++
    (dp (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s) ++
      rT m2 (tk (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s))
        (dp (bl (n + n) (t + 1)) (dp (m1 * ((t + 1) * (LF n + (n + 1)))) s)))

theorem GC_app (F : List Bool -> List Bool) (LF : Nat -> Nat) (n t m1 m2 : Nat) (s1 W s2 : List Bool)
    (h1 : s1.length = m1 * ((t + 1) * (LF n + (n + 1)))) (hW : W.length = bl (n + n) (t + 1)) :
    GC F LF n t m1 m2 (s1 ++ (W ++ s2)) =
      (s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ (s2 ++ rT m2 W s2) := by
  unfold GC
  rw [tk_app' _ s1 _ h1, dp_app' _ s1 _ h1, tk_app' _ W _ hW, dp_app' _ W _ hW]

section
variable (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)

/-- Generator outputs: the count over seeds. -/
theorem real_count (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (t m1 m2 : Nat) :
    count (fun s => acc M D (pe b n) (encA a (GC F LF n t m1 m2 s)))
        (allBits (m1 * ((t + 1) * (LF n + (n + 1))) + (bl (n + n) (t + 1) + m2 * bl (n + n) (t + 1)))) =
      realS M encA F LF D b n a t m1 m2 := by
  rw [← sumL_bv, sumL_split (bl (n + n) (t + 1) + m2 * bl (n + n) (t + 1))]
  unfold realS
  refine sumL_congr_mem _ _ _ (fun s1 h1 => ?_)
  have l1 := allBits_len _ s1 h1
  show sumL (fun v => Found.Owf2.bv (acc M D (pe b n) (encA a (GC F LF n t m1 m2 (s1 ++ v)))))
      (allBits (bl (n + n) (t + 1) + m2 * bl (n + n) (t + 1))) = _
  rw [sumL_split (m2 * bl (n + n) (t + 1))]
  refine sumL_congr_mem _ _ _ (fun W hW => ?_)
  have lW := allBits_len _ W hW
  refine sumL_congr_mem _ _ _ (fun s2 _ => ?_)
  show Found.Owf2.bv (acc M D (pe b n) (encA a (GC F LF n t m1 m2 (s1 ++ (W ++ s2))))) = _
  rw [GC_app F LF n t m1 m2 s1 W s2 l1 lW]

/-- Uniform strings: the count over all strings of the output length. -/
theorem unif_count (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (t m1 m2 : Nat) :
    count (fun u => acc M D (pe b n) (encA a u))
        (allBits (m1 * ((t + 1) * (LF n + (n + 1))) + m1 + (m2 * bl (n + n) (t + 1) + m2))) =
      unifS M encA LF D b n a t m1 m2 := by
  rw [← sumL_bv, sumL_split (m2 * bl (n + n) (t + 1) + m2)]
  rw [sumL_swap (fun x q => Found.Owf2.bv (acc M D (pe b n) (encA a (x ++ q))))]
  unfold unifS
  refine sumL_congr _ _ (fun q => ?_) _
  show sumL (fun x => Found.Owf2.bv (acc M D (pe b n) (encA a (x ++ q))))
      (allBits (m1 * ((t + 1) * (LF n + (n + 1))) + m1)) = _
  rw [sumL_split m1]
end

end Found.Owf121

#print axioms Found.Owf121.GC_app
#print axioms Found.Owf121.real_count
#print axioms Found.Owf121.unif_count
