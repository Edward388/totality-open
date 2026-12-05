/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 38. found/Owf38 -- a hard-core bit is pseudorandom next to f(x), for any f (no
  permutation needed): (f(x), r, <x, r>) cannot be told from (f(x), r, u) with u a uniform bit.
  This is the one-copy step of the injective-OWF generator (the hybrid over copies and the
  leftover hash lemma of Owf37 do the rest).

    * sum_id2: the two predictor counts, the half-uniform count and the hard-core count, as in
      Owf28.sum_id but with the uniform bit next to f(x) instead of a uniform string;
    * hc_dist: HardCore and PredLaw give, for every distinguisher D,
        #{(x,r) : D(f x, r, <x,r>)} * 2 * (E+2) <= #{(x,r,u) : D(f x, r, u)} * (E+2) + 2 * 2^n 2^n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf28

namespace Found.Owf38

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf7 (xb)
open Found.Owf8 (sumL len_allBits)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf19 (ip)
open Found.Owf20 (sumL_const_eq)
open Found.Owf26 (corrX)
open Found.Owf27 (predBit predX HardCore)
open Found.Owf28 (bit_id cond_bit dsum_add PredLaw prg_ar)

/-- Hard-core count with the uniform bit placed next to f(x). -/
def cntH (f : List Bool -> List Bool) (d : List Bool -> Bool) (n : Nat) : Nat :=
  sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [ip x r])))) (allBits n)) (allBits n)

def cntV (f : List Bool -> List Bool) (d : List Bool -> Bool) (n : Nat) : Nat :=
  sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [false]))) + bv (d (f x ++ (r ++ [true])))) (allBits n))
    (allBits n)

theorem sum_id2 (f : List Bool -> List Bool) (d : List Bool -> Bool) (n : Nat) :
    sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
        (d (f x ++ (r ++ [true]))) false) (ip x r)))) (allBits n)) (allBits n) +
      sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
        (d (f x ++ (r ++ [true]))) true) (ip x r)))) (allBits n)) (allBits n) +
      cntV f d n =
    pow2 n * pow2 n + (cntH f d n + cntH f d n) := by
  show _ = pow2 n * pow2 n + (sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [ip x r])))) (allBits n)) (allBits n) +
    sumL (fun x => sumL (fun r => bv (d (f x ++ (r ++ [ip x r])))) (allBits n)) (allBits n))
  unfold cntV
  rw [← dsum_add, ← dsum_add, ← dsum_add]
  rw [sumL_congr _ _ (fun x => sumL_congr _ _ (fun r => by
      rw [bit_id, ← cond_bit d (f x) r (ip x r)]) (allBits n)) (allBits n)]
  rw [dsum_add (fun _ _ => 1), sumL_congr _ _ (fun x => sumL_const_eq 1 (allBits n)) (allBits n), sumL_const_eq,
    len_allBits, Nat.mul_one]

/-- A hard-core bit next to f(x) fools every advice distinguisher. -/
theorem hc_dist (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      cntH f (fun u => acc M D (pe b n) (encA a u)) n * 2 * (pe e n + 2) <=
        cntV f (fun u => acc M D (pe b n) (encA a u)) n * (pe e n + 2) + (pow2 n * pow2 n + pow2 n * pow2 n) := by
  cases hl D b with
  | intro P hP =>
    cases hP with
    | intro eP hP =>
      let eH : PE := .add eP e
      have hmono : forall n, pe eP n <= pe eH n := fun n => Nat.le_add_right _ _
      cases hc P eH with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn a => ?_)
        let d : List Bool -> Bool := fun u => acc M D (pe b n) (encA a u)
        have hC : forall b0 : Bool,
            sumL (fun x => corrX n (predX M encA f P eH n (b0 :: a) x) x) (allBits n) =
              sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
                (d (f x ++ (r ++ [true]))) b0) (ip x r)))) (allBits n)) (allBits n) := by
          intro b0
          refine sumL_congr _ _ (fun x => ?_) (allBits n)
          show Found.Owf1.count (fun r => !(xb (predBit (M.run P (pe eH n) (encA (b0 :: a) (f x ++ r)))) (ip x r))) (allBits n) = _
          rw [← sumL_bv]
          refine sumL_congr _ _ (fun r => ?_) (allBits n)
          rw [hP eH hmono n a b0 (f x) r]
        have h0 := hn0 n hn (false :: a)
        have h1 := hn0 n hn (true :: a)
        rw [hC false] at h0
        rw [hC true] at h1
        have hs := sum_id2 f d n
        have hE : pe e n + 2 <= pe eH n + 2 := Nat.add_le_add_right (Nat.le_add_left _ _) 2
        exact prg_ar _ _ _ _ _ _ _ hs hE h0 h1

end Found.Owf38

#print axioms Found.Owf38.sum_id2
#print axioms Found.Owf38.hc_dist
