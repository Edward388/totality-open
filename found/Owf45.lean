/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 45. found/Owf45 -- the injective-OWF generator bound in normalized form.

  With P = 2^(t+1), Z = 4^(n(t+1)) (so the seed has Hs * Z strings), K = P Z the source size,
  gap = (t+1) P Z, the inequality of Owf44.inj_prg divides by K:
    * src_size: 2^((2n+1)(t+1)) = P Z;  gap_eq: (t+1)(2 4^n)^t (2 4^n) = (t+1) P Z;
    * inj_norm: G * E * M * Q <= Z * U * E * Q + Z * Hs * M * E + Z * Hs * (t+1) * M * Q,
      where G = #{w : D(Ginj w)} over all seeds, U = #{(s, y) : D(s y)}, M = 2^m, Q = 2^ee,
      i.e.  G / (Hs Z) <= U / (Hs M) + 2^(-ee) + (t+1)/E.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf44

namespace Found.Owf45

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf36 (InjOn)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf44 (Ginj inj_prg)

theorem src_size (n t : Nat) :
    Nat.pow (pow2 (n + (n + 1))) (t + 1) = pow2 (t + 1) * Nat.pow (pow2 n * pow2 n) (t + 1) := by
  rw [Found.Owf39.pow_two_mul, Found.Owf5.pow2_add n (n + 1), Found.Owf5.pow2_add n 1]
  show Nat.pow (pow2 n * (pow2 n * (1 + 1))) (t + 1) = Nat.pow (2 * (pow2 n * pow2 n)) (t + 1)
  generalize pow2 n = X
  have e : X * (X * (1 + 1)) = 2 * (X * X) := by lib_nat
  rw [e]

theorem gap_eq (n t : Nat) :
    (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) =
      (t + 1) * (pow2 (t + 1) * Nat.pow (pow2 n * pow2 n) (t + 1)) := by
  rw [Found.Owf39.pow_two_mul]
  show (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)) =
    (t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (2 * (pow2 n * pow2 n)))
  generalize pow2 n * pow2 n = X
  have e : X + X = 2 * X := by lib_nat
  rw [e]

theorem norm_ar (P Z G E M Q U Hs t : Nat) (hP : 1 <= P)
    (h : P * G * E * M * Q <= P * Z * U * E * Q + Hs * M * (P * Z) * E + Hs * ((t + 1) * (P * Z)) * M * Q) :
    G * E * M * Q <= Z * U * E * Q + Z * Hs * M * E + Z * Hs * (t + 1) * M * Q := by
  apply Found.Owf10.mul_cancel_le P _ _ hP
  have e1 : P * G * E * M * Q = P * (G * E * M * Q) := by lib_nat
  have e2 : P * Z * U * E * Q + Hs * M * (P * Z) * E + Hs * ((t + 1) * (P * Z)) * M * Q =
      P * (Z * U * E * Q + Z * Hs * M * E + Z * Hs * (t + 1) * M * Q) := by lib_nat
  rw [e1, e2] at h
  exact h

/-- Normalized bound for the injective-OWF generator. -/
theorem inj_norm (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m ee : Nat),
      pow2 m * pow2 (2 * ee) <= Nat.pow (pow2 (n + (n + 1))) (t + 1) ->
      count (fun w => acc M D (pe b n) (encA a (Ginj f n m ((t + 1) * (Lf n + (n + 1))) (t + 1) w)))
          (allBits (m * ((t + 1) * (Lf n + (n + 1))) + (t + 1) * (n + n))) * (pe e n + 2) * pow2 m * pow2 ee <=
        Nat.pow (pow2 n * pow2 n) (t + 1) *
            sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits m))
              (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 ee +
          Nat.pow (pow2 n * pow2 n) (t + 1) * pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * pow2 m * (pe e n + 2) +
          Nat.pow (pow2 n * pow2 n) (t + 1) * pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * (t + 1) * pow2 m * pow2 ee := by
  cases inj_prg M encA f Lf hi hlf encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a t m ee hK => ?_)
    have h := hn0 n hn a t m ee hK
    rw [src_size, gap_eq] at h
    exact norm_ar _ _ _ _ _ _ _ _ _ (Found.Owf1.pow2_pos (t + 1)) h

end Found.Owf45

#print axioms Found.Owf45.src_size
#print axioms Found.Owf45.gap_eq
#print axioms Found.Owf45.norm_ar
#print axioms Found.Owf45.inj_norm
