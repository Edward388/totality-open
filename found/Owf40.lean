/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 40. found/Owf40 -- t copies of a hard-core bit next to f(x) are pseudorandom:
  the hybrid of Owf39 fed with the one-copy bound of Owf38.

    * rowF, gen2, sumL_gen2: the list of all blocks F x r;
    * rowI, genI, sumL_genI: the list of all blocks f x, r, u with a uniform bit u;
    * realB, idealB and their sizes 4^n and 2 * 4^n;
    * CopyLaw: from a distinguisher D on concatenations, a distinguisher D1 that reads a prefix p
      and a suffix q from its advice and calls D on p ++ w ++ q;
    * copy_dist: HardCore, PredLaw and CopyLaw give, for every distinguisher D,
        H(t+1, 0) * (E+2) <= H(0, t+1) * (E+2) + (t+1) * (2 * 4^n)^t * (2 * 4^n),
      i.e. t+1 real copies (f x_i, r_i, <x_i, r_i>) against t+1 copies (f x_i, r_i, u_i).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf39

namespace Found.Owf40

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL sumL_app len_allBits)
open Found.Owf10 (sumL_congr)
open Found.Owf19 (ip)
open Found.Owf20 (sumL_const_eq)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf38 (cntH cntV hc_dist)
open Found.Owf39 (H hyb_full)

def rowF (F : List Bool -> List Bool -> List Bool) (x : List Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | r :: B => F x r :: rowF F x B

def gen2 (F : List Bool -> List Bool -> List Bool) (B : List (List Bool)) : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: A => rowF F x B ++ gen2 F B A

theorem sumL_rowF (h : List Bool -> Nat) (F : List Bool -> List Bool -> List Bool) (x : List Bool) :
    forall B : List (List Bool), sumL h (rowF F x B) = sumL (fun r => h (F x r)) B
  | [] => rfl
  | r :: B => by
    show sumL h (rowF F x B) + h (F x r) = sumL (fun r => h (F x r)) B + h (F x r)
    rw [sumL_rowF h F x B]

theorem sumL_gen2 (h : List Bool -> Nat) (F : List Bool -> List Bool -> List Bool) (B : List (List Bool)) :
    forall A : List (List Bool), sumL h (gen2 F B A) = sumL (fun x => sumL (fun r => h (F x r)) B) A
  | [] => rfl
  | x :: A => by
    show sumL h (rowF F x B ++ gen2 F B A) = sumL (fun x => sumL (fun r => h (F x r)) B) A + sumL (fun r => h (F x r)) B
    rw [sumL_app, sumL_rowF, sumL_gen2 h F B A, Nat.add_comm]

def rowI (F : List Bool -> List Bool -> Bool -> List Bool) (x : List Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | r :: B => F x r false :: F x r true :: rowI F x B

def genI (F : List Bool -> List Bool -> Bool -> List Bool) (B : List (List Bool)) : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: A => rowI F x B ++ genI F B A

theorem sumL_rowI (h : List Bool -> Nat) (F : List Bool -> List Bool -> Bool -> List Bool) (x : List Bool) :
    forall B : List (List Bool), sumL h (rowI F x B) = sumL (fun r => h (F x r false) + h (F x r true)) B
  | [] => rfl
  | r :: B => by
    show sumL h (rowI F x B) + h (F x r true) + h (F x r false) =
      sumL (fun r => h (F x r false) + h (F x r true)) B + (h (F x r false) + h (F x r true))
    rw [sumL_rowI h F x B, Nat.add_assoc, Nat.add_comm (h (F x r true))]

theorem sumL_genI (h : List Bool -> Nat) (F : List Bool -> List Bool -> Bool -> List Bool) (B : List (List Bool)) :
    forall A : List (List Bool), sumL h (genI F B A) =
      sumL (fun x => sumL (fun r => h (F x r false) + h (F x r true)) B) A
  | [] => rfl
  | x :: A => by
    show sumL h (rowI F x B ++ genI F B A) =
      sumL (fun x => sumL (fun r => h (F x r false) + h (F x r true)) B) A + sumL (fun r => h (F x r false) + h (F x r true)) B
    rw [sumL_app, sumL_rowI, sumL_genI h F B A, Nat.add_comm]

def realB (f : List Bool -> List Bool) (n : Nat) : List (List Bool) :=
  gen2 (fun x r => f x ++ (r ++ [ip x r])) (allBits n) (allBits n)

def idealB (f : List Bool -> List Bool) (n : Nat) : List (List Bool) :=
  genI (fun x r u => f x ++ (r ++ [u])) (allBits n) (allBits n)

theorem cnt_sum (L : List (List Bool)) : count (fun _ => true) L = sumL (fun _ => 1) L := by
  rw [sumL_const_eq, Nat.mul_one]

theorem len_realB (f : List Bool -> List Bool) (n : Nat) :
    count (fun _ => true) (realB f n) = pow2 n * pow2 n := by
  rw [cnt_sum, realB, sumL_gen2, sumL_congr _ (fun _ => count (fun _ => true) (allBits n) * 1)
    (fun _ => sumL_const_eq 1 (allBits n)), sumL_const_eq, len_allBits, Nat.mul_one]

theorem len_idealB (f : List Bool -> List Bool) (n : Nat) :
    count (fun _ => true) (idealB f n) = 2 * (pow2 n * pow2 n) := by
  rw [cnt_sum, idealB, sumL_genI, sumL_congr _ (fun _ => count (fun _ => true) (allBits n) * 2)
    (fun _ => sumL_const_eq 2 (allBits n)), sumL_const_eq, len_allBits]
  generalize pow2 n = P
  rw [Nat.mul_comm 2 (P * P), Found.Owf10.mul_assoc']

def CopyLaw (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D1 : M.Prog => Exists fun b1 : PE =>
    forall n p q a w, acc M D1 (pe b1 n) (encA (encPQ p q a) w) = acc M D (pe b n) (encA a (p ++ (w ++ q)))

/-- t + 1 copies of a hard-core bit next to f(x) fool every advice distinguisher. -/
theorem copy_dist (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (D : M.Prog) (b e : PE) :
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
          have h := hn0 n hn (encPQ p q a)
          have eR : cntH f (fun u => acc M D1 (pe b1 n) (encA (encPQ p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (realB f n) := by
            rw [realB, sumL_gen2]
            refine sumL_congr _ _ (fun x => sumL_congr _ _ (fun r => ?_) (allBits n)) (allBits n)
            show bv (acc M D1 (pe b1 n) (encA (encPQ p q a) (f x ++ (r ++ [ip x r])))) = _
            rw [h1 n p q a]
          have eI : cntV f (fun u => acc M D1 (pe b1 n) (encA (encPQ p q a) u)) n =
              sumL (fun z => bv (acc M D (pe b n) (encA a (p ++ (z ++ q))))) (idealB f n) := by
            rw [idealB, sumL_genI]
            refine sumL_congr _ _ (fun x => sumL_congr _ _ (fun r => ?_) (allBits n)) (allBits n)
            show bv (acc M D1 (pe b1 n) (encA (encPQ p q a) (f x ++ (r ++ [false])))) +
              bv (acc M D1 (pe b1 n) (encA (encPQ p q a) (f x ++ (r ++ [true])))) = _
            rw [h1 n p q a, h1 n p q a]
          rw [eR, eI] at h
          exact h
        have hfull := hyb_full (fun w => acc M D (pe b n) (encA a w)) (realB f n) (idealB f n) (pe e n + 2)
          (pow2 n * pow2 n + pow2 n * pow2 n) hp (by rw [len_idealB, len_realB]) t
        rw [len_realB] at hfull
        exact hfull

end Found.Owf40

#print axioms Found.Owf40.sumL_rowF
#print axioms Found.Owf40.sumL_gen2
#print axioms Found.Owf40.sumL_rowI
#print axioms Found.Owf40.sumL_genI
#print axioms Found.Owf40.cnt_sum
#print axioms Found.Owf40.len_realB
#print axioms Found.Owf40.len_idealB
#print axioms Found.Owf40.copy_dist
