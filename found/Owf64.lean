/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 64. found/Owf64 -- the collision-form generator (piece 63) with fixed parameters:
  t + 1 = 5n + 5 copies, ee = n, m = (5n+5)(2n) + 1 output bits; the seed has
  l = m Ls + (5n+5)(2n) bits and the output l + 1 bits (one-bit stretch).

    * reg_norm: the bound of piece 63 normalized as in Owf45.inj_norm;
    * npow_pow, size_okR: 2^m 2^(2n) 3^(5n+5) <= 2^(5n+5) 2^((2n+1)(5n+5)) (since 3^5 <= 2^8);
    * mR, LsR, lenR: the parameters;
    * reg_fixed: for every distinguisher D and every e, eventually, with E = e(n) + 2,
        2 G E 2^n <= U E 2^n + 2^(l+1) E + 2 (5n+5) 2^l 2^n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf63

namespace Found.Owf64

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL count_split)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf36 (img)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf44 (Ginj real_count)
open Found.Owf45 (src_size gap_eq norm_ar)
open Found.Owf46 (pow_mul2 pow2_mono fixed_ar)
open Found.Owf52 (coll)
open Found.Owf63 (reg_gen npow_le)

/-- Normalized bound for the collision-form generator. -/
theorem reg_norm (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hcol : forall n, coll (img f (allBits n)) * 2 <= 3 * pow2 n)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m ee : Nat),
      pow2 m * pow2 (2 * ee) * Nat.pow 3 (t + 1) <= pow2 (t + 1) * Nat.pow (pow2 (n + (n + 1))) (t + 1) ->
      count (fun w => acc M D (pe b n) (encA a (Ginj f n m ((t + 1) * (Lf n + (n + 1))) (t + 1) w)))
          (allBits (m * ((t + 1) * (Lf n + (n + 1))) + (t + 1) * (n + n))) * (pe e n + 2) * pow2 m * pow2 ee <=
        Nat.pow (pow2 n * pow2 n) (t + 1) *
            sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits m))
              (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 ee +
          Nat.pow (pow2 n * pow2 n) (t + 1) * pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * pow2 m * (pe e n + 2) +
          Nat.pow (pow2 n * pow2 n) (t + 1) * pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * (t + 1) * pow2 m * pow2 ee := by
  cases reg_gen M encA f Lf hcol hlf encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a t m ee hK => ?_)
    have h := hn0 n hn a t m ee hK
    rw [real_count, src_size, gap_eq] at h
    exact norm_ar _ _ _ _ _ _ _ _ _ (Found.Owf1.pow2_pos (t + 1)) h

theorem npow_pow (a b : Nat) : forall c, Nat.pow a (b * c) = Nat.pow (Nat.pow a b) c
  | 0 => rfl
  | c + 1 => by
    show Nat.pow a (b * c + b) = Nat.pow (Nat.pow a b) c * Nat.pow a b
    rw [← Found.Owf39.npow_add, npow_pow a b c]

def mR (n : Nat) : Nat := (5 * n + 4 + 1) * (n + n) + 1

def LsR (Lf : Nat -> Nat) (n : Nat) : Nat := (5 * n + 4 + 1) * (Lf n + (n + 1))

def lenR (Lf : Nat -> Nat) (n : Nat) : Nat := mR n * LsR Lf n + (5 * n + 4 + 1) * (n + n)

theorem three_pow (n : Nat) : Nat.pow 3 (5 * n + 4 + 1) <= pow2 (8 * (n + 1)) := by
  have e1 : 5 * n + 4 + 1 = 5 * (n + 1) := by lib_nat
  rw [e1, npow_pow, ← pow_mul2]
  exact npow_le _ _ (Nat.le_add_right 243 13) (n + 1)

theorem size_okR (n : Nat) :
    pow2 (mR n) * pow2 (2 * n) * Nat.pow 3 (5 * n + 4 + 1) <=
      pow2 (5 * n + 4 + 1) * Nat.pow (pow2 (n + (n + 1))) (5 * n + 4 + 1) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (three_pow n)) ?_
  rw [pow_mul2, ← Found.Owf5.pow2_add, ← Found.Owf5.pow2_add, ← Found.Owf5.pow2_add]
  apply pow2_mono
  show (5 * n + 4 + 1) * (n + n) + 1 + 2 * n + 8 * (n + 1) <= 5 * n + 4 + 1 + (n + (n + 1)) * (5 * n + 4 + 1)
  have e : 5 * n + 4 + 1 + (n + (n + 1)) * (5 * n + 4 + 1) =
      ((5 * n + 4 + 1) * (n + n) + 1 + 2 * n + 8 * (n + 1)) + 1 := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem m_eqR (n : Nat) : pow2 (mR n) = 2 * Nat.pow (pow2 n * pow2 n) (5 * n + 4 + 1) := by
  have e : pow2 n * pow2 n = pow2 (n + n) := (Found.Owf5.pow2_add n n).symm
  rw [e, pow_mul2]
  show pow2 ((5 * n + 4 + 1) * (n + n) + 1) = 2 * pow2 ((n + n) * (5 * n + 4 + 1))
  rw [Found.Owf5.pow2_add, Nat.mul_comm (5 * n + 4 + 1) (n + n)]
  exact Nat.mul_comm _ _

theorem seed_eqR (Lf : Nat -> Nat) (n : Nat) :
    pow2 (lenR Lf n) = pow2 (mR n * LsR Lf n) * Nat.pow (pow2 n * pow2 n) (5 * n + 4 + 1) := by
  have e : pow2 n * pow2 n = pow2 (n + n) := (Found.Owf5.pow2_add n n).symm
  rw [e, pow_mul2, lenR, Found.Owf5.pow2_add, Nat.mul_comm (n + n) (5 * n + 4 + 1)]

/-- The collision-form generator with fixed parameters (one-bit stretch). -/
theorem reg_fixed (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hcol : forall n, coll (img f (allBits n)) * 2 <= 3 * pow2 n)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun w => acc M D (pe b n) (encA a (Ginj f n (mR n) (LsR Lf n) (5 * n + 4 + 1) w))) (allBits (lenR Lf n)) *
          2 * (pe e n + 2) * pow2 n <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (mR n * LsR Lf n + mR n)) * (pe e n + 2) * pow2 n +
          2 * pow2 (lenR Lf n) * (pe e n + 2) + 2 * (5 * n + 4 + 1) * pow2 (lenR Lf n) * pow2 n := by
  cases reg_norm M encA f Lf hcol hlf encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a => ?_)
    have h := hn0 n hn a (5 * n + 4) (mR n) n (size_okR n)
    have eU : sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits (mR n)))
          (allBits (mR n * ((5 * n + 4 + 1) * (Lf n + (n + 1))))) =
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (mR n * LsR Lf n + mR n)) := by
      rw [count_split]
      exact sumL_congr _ _ (fun s => sumL_bv _ _) _
    rw [eU, m_eqR] at h
    have hZ : 1 <= Nat.pow (pow2 n * pow2 n) (5 * n + 4 + 1) := by
      rw [← Found.Owf5.pow2_add, pow_mul2]
      exact Found.Owf1.pow2_pos _
    have r := fixed_ar _ _ _ _ _ _ _ hZ h
    have es : pow2 (mR n * ((5 * n + 4 + 1) * (Lf n + (n + 1)))) * Nat.pow (pow2 n * pow2 n) (5 * n + 4 + 1) =
        pow2 (lenR Lf n) := (seed_eqR Lf n).symm
    rw [es] at r
    exact r

end Found.Owf64

#print axioms Found.Owf64.reg_norm
#print axioms Found.Owf64.npow_pow
#print axioms Found.Owf64.three_pow
#print axioms Found.Owf64.size_okR
#print axioms Found.Owf64.m_eqR
#print axioms Found.Owf64.seed_eqR
#print axioms Found.Owf64.reg_fixed
