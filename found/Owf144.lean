/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 144. found/Owf144 -- t copies of a hard-core bit with the unbounded copy law
  (T332L, the rearrangement laws, 6).

  Owf40.copy_dist with CopyLaw replaced by Owf143.CopyLawU (true in RMF, Owf143.copy_law_u):
  the advice of D1 is encPQn n p q a and only the middle block w = f x ++ (r ++ [u]) needs a
  length bound, which holds when |f x| + |x| + 1 <= pe c |x|.
    * sumL_congrM: congruence of sums over members only;
    * copy_distU: the same conclusion as Owf40.copy_dist.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf143
import found.Owf40

namespace Found.Owf144

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf19 (ip)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf38 (cntH cntV hc_dist)
open Found.Owf39 (H hyb_full)
open Found.Owf40 (realB idealB sumL_gen2 sumL_genI len_realB len_idealB)
open Found.Owf143 (CopyLawU)

theorem sumL_congrM (f g : List Bool -> Nat) : forall A : List (List Bool), (forall r, InL r A -> f r = g r) ->
    sumL f A = sumL g A
  | [], _ => rfl
  | x :: A, h => by
    show sumL f A + f x = sumL g A + g x
    rw [sumL_congrM f g A (fun r hr => h r (Or.inr hr)), h x (Or.inl rfl)]

theorem w_len (f : List Bool -> List Bool) (c : PE) (hfl : forall x, (f x).length + (x.length + 1) <= pe c x.length)
    (n : Nat) (x r : List Bool) (u : Bool) (hx : x.length = n) (hr : r.length = n) :
    (f x ++ (r ++ [u])).length <= pe c n := by
  rw [Found.Owf140.lenB_app, Found.Owf140.lenB_app]
  have h := hfl x
  rw [hx] at h
  show (f x).length + (r.length + 1) <= pe c n
  rw [hr]
  exact h

theorem copy_distU (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (encPQn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (c : PE)
    (hfl : forall x, (f x).length + (x.length + 1) <= pe c x.length)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLawU M encA encPQn c) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t : Nat),
      H (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealB f n) (t + 1) 0 * (pe e n + 2) <=
        H (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealB f n) 0 (t + 1) * (pe e n + 2) +
          (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) := by
  cases hcl D b with
  | intro D1 h1 =>
    cases h1 with
    | intro b1 h1 =>
      cases hc_dist M encA f hc hl D1 b1 e with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn a t => ?_)
        have hp : forall p q : List Bool,
            sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (realB f n) * 2 * (pe e n + 2) <=
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (idealB f n) * (pe e n + 2) +
                (pow2 n * pow2 n + pow2 n * pow2 n) := by
          intro p q
          have h := hn0 n hn (encPQn n p q a)
          have eR : cntH f (fun u => acc M D1 (pe b1 n) (encA (encPQn n p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (realB f n) := by
            rw [realB, sumL_gen2]
            refine sumL_congrM _ _ (allBits n) (fun x hx => sumL_congrM _ _ (allBits n) (fun r hr => ?_))
            show bv (acc M D1 (pe b1 n) (encA (encPQn n p q a) (f x ++ (r ++ [ip x r])))) = _
            rw [h1 n p q a _ (w_len f c hfl n x r _ (Found.Pnp8.allBits_len n x hx) (Found.Pnp8.allBits_len n r hr))]
          have eI : cntV f (fun u => acc M D1 (pe b1 n) (encA (encPQn n p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (idealB f n) := by
            rw [idealB, sumL_genI]
            refine sumL_congrM _ _ (allBits n) (fun x hx => sumL_congrM _ _ (allBits n) (fun r hr => ?_))
            show bv (acc M D1 (pe b1 n) (encA (encPQn n p q a) (f x ++ (r ++ [false])))) +
              bv (acc M D1 (pe b1 n) (encA (encPQn n p q a) (f x ++ (r ++ [true])))) = _
            rw [h1 n p q a _ (w_len f c hfl n x r _ (Found.Pnp8.allBits_len n x hx) (Found.Pnp8.allBits_len n r hr)),
              h1 n p q a _ (w_len f c hfl n x r _ (Found.Pnp8.allBits_len n x hx) (Found.Pnp8.allBits_len n r hr))]
          rw [eR, eI] at h
          exact h
        have hfull := hyb_full (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealB f n) (pe e n + 2)
          (pow2 n * pow2 n + pow2 n * pow2 n) hp (by rw [len_idealB, len_realB]) t
        rw [len_realB] at hfull
        exact hfull

end Found.Owf144

#print axioms Found.Owf144.sumL_congrM
#print axioms Found.Owf144.w_len
#print axioms Found.Owf144.copy_distU
