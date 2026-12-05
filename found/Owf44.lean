/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 44. found/Owf44 -- the injective-OWF generator as a function on seed strings.

    * blk f n v = f x ++ r ++ [<x, r>] for v = x r (|x| = |r| = n), bls f n j w: the j blocks of a
      seed w of length j (n + n);
    * sum_realB, sum_pw: sums over the real block lists are sums over seed strings;
    * Ginj f n m j w = s ++ h_s(bls f n j w') for w = s w', |s| = m (j (L + n + 1));
    * inj_prg: the inequality of Owf43.inj_gen with the generator count
        2^(t+1) * #{w : D(Ginj w)}, w ranging over all strings of length m Ls + (t+1)(n+n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf43

namespace Found.Owf44

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf21 (sumL_split)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf36 (InjOn)
open Found.Owf37 (tk dp)
open Found.Owf39 (H sw pw cat sumL_cat app_nil3)
open Found.Owf40 (realB idealB CopyLaw sumL_gen2)
open Found.Owf41 (tk_app dp_app)
open Found.Owf43 (HashLaw inj_gen)

def blk (f : List Bool -> List Bool) (n : Nat) (v : List Bool) : List Bool :=
  f (tk n v) ++ (dp n v ++ [ip (tk n v) (dp n v)])

def bls (f : List Bool -> List Bool) (n : Nat) : Nat -> List Bool -> List Bool
  | 0, _ => []
  | j + 1, w => bls f n j (tk (j * (n + n)) w) ++ blk f n (dp (j * (n + n)) w)

theorem tk_app' (k : Nat) (u s : List Bool) (hl : u.length = k) : tk k (u ++ s) = u := by
  rw [← hl]; exact tk_app u s

theorem dp_app' (k : Nat) (u s : List Bool) (hl : u.length = k) : dp k (u ++ s) = s := by
  rw [← hl]; exact dp_app u s

theorem sum_realB (f : List Bool -> List Bool) (n : Nat) (h : List Bool -> Nat) :
    sumL h (realB f n) = sumL (fun v => h (blk f n v)) (allBits (n + n)) := by
  rw [realB, sumL_gen2, sumL_split n n]
  refine sumL_congr_mem _ _ _ (fun x hx => sumL_congr_mem _ _ _ (fun r hr => ?_))
  show h (f x ++ (r ++ [ip x r])) = h (f (tk n (x ++ r)) ++ (dp n (x ++ r) ++ [ip (tk n (x ++ r)) (dp n (x ++ r))]))
  rw [tk_app' n x r (allBits_len n x hx), dp_app' n x r (allBits_len n x hx)]

theorem sum_pw (f : List Bool -> List Bool) (n : Nat) : forall (j : Nat) (h : List Bool -> Nat),
    sumL h (pw (realB f n) j) = sumL (fun w => h (bls f n j w)) (allBits (j * (n + n)))
  | 0, h => by
    show 0 + h [] = sumL (fun w => h (bls f n 0 w)) (allBits (0 * (n + n)))
    rw [Nat.zero_mul]
    rfl
  | j + 1, h => by
    show sumL h (cat (realB f n) (pw (realB f n) j)) = _
    rw [sumL_cat, sum_pw f n j (fun p => sumL (fun z => h (p ++ z)) (realB f n)),
      Nat.succ_mul, sumL_split (n + n) (j * (n + n))]
    refine sumL_congr_mem _ _ _ (fun w hw => ?_)
    rw [sum_realB]
    refine sumL_congr_mem _ _ _ (fun v _ => ?_)
    show h (bls f n j w ++ blk f n v) = h (bls f n j (tk (j * (n + n)) (w ++ v)) ++ blk f n (dp (j * (n + n)) (w ++ v)))
    rw [tk_app' _ w v (allBits_len _ w hw), dp_app' _ w v (allBits_len _ w hw)]

/-- The generator on seed strings. -/
def Ginj (f : List Bool -> List Bool) (n m Ls j : Nat) (w : List Bool) : List Bool :=
  tk (m * Ls) w ++ rT m (bls f n j (dp (m * Ls) w)) (tk (m * Ls) w)

theorem real_count (M : OM) (encA : List Bool -> List Bool -> List Bool) (D : M.Prog) (b : PE) (n : Nat)
    (a : List Bool) (f : List Bool -> List Bool) (m Ls t : Nat) :
    sumL (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) (t + 1) 0)
        (allBits (m * Ls)) =
      pow2 (t + 1) * count (fun w => acc M D (pe b n) (encA a (Ginj f n m Ls (t + 1) w)))
        (allBits (m * Ls + (t + 1) * (n + n))) := by
  rw [← sumL_bv, sumL_split ((t + 1) * (n + n)) (m * Ls), Nat.mul_comm (pow2 (t + 1)), ← sumL_mulR]
  refine sumL_congr_mem _ _ _ (fun s hs => ?_)
  show pow2 (t + 1) * sumL (fun p => sumL (fun q => bv (acc M D (pe b n) (encA a (s ++ rT m (p ++ q) s)))) [[]])
      (pw (realB f n) (t + 1)) = _
  rw [sum_pw, Nat.mul_comm]
  refine congrArg (fun x => x * pow2 (t + 1)) (sumL_congr_mem _ _ _ (fun w _ => ?_))
  show 0 + bv (acc M D (pe b n) (encA a (s ++ rT m (bls f n (t + 1) w ++ []) s))) =
    bv (acc M D (pe b n) (encA a (Ginj f n m Ls (t + 1) (s ++ w))))
  rw [Nat.zero_add, app_nil3]
  show bv (acc M D (pe b n) (encA a (s ++ rT m (bls f n (t + 1) w) s))) =
    bv (acc M D (pe b n) (encA a (tk (m * Ls) (s ++ w) ++ rT m (bls f n (t + 1) (dp (m * Ls) (s ++ w))) (tk (m * Ls) (s ++ w)))))
  rw [tk_app' _ s w (allBits_len _ s hs), dp_app' _ s w (allBits_len _ s hs)]

/-- One-to-one one-way functions give a generator on seed strings. -/
theorem inj_prg (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m ee : Nat),
      pow2 m * pow2 (2 * ee) <= Nat.pow (pow2 (n + (n + 1))) (t + 1) ->
      pow2 (t + 1) * count (fun w => acc M D (pe b n) (encA a (Ginj f n m ((t + 1) * (Lf n + (n + 1))) (t + 1) w)))
          (allBits (m * ((t + 1) * (Lf n + (n + 1))) + (t + 1) * (n + n))) * (pe e n + 2) * pow2 m * pow2 ee <=
        Nat.pow (pow2 (n + (n + 1))) (t + 1) *
            sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits m))
              (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 ee +
          pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * pow2 m * Nat.pow (pow2 (n + (n + 1))) (t + 1) * (pe e n + 2) +
          pow2 (m * ((t + 1) * (Lf n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n))) *
            pow2 m * pow2 ee := by
  cases inj_gen M encA f Lf hi hlf encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a t m ee hK => ?_)
    have h := hn0 n hn a t m ee hK
    rw [real_count] at h
    exact h

end Found.Owf44

#print axioms Found.Owf44.tk_app'
#print axioms Found.Owf44.dp_app'
#print axioms Found.Owf44.sum_realB
#print axioms Found.Owf44.sum_pw
#print axioms Found.Owf44.real_count
#print axioms Found.Owf44.inj_prg
