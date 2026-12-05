/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 46. found/Owf46 -- the injective-OWF generator with fixed parameters: t + 1 = 2n + 2
  copies, ee = n, m = (2n+2)(2n) + 1 output bits; then the seed has l = m Ls + (2n+2)(2n) bits and
  the output l + 1 bits (one-bit stretch).

    * pow_mul2, pow2_mono, size_ok: 2^m 2^(2n) <= 2^((2n+1)(2n+2));
    * mP, LsP, lenP: the parameters;
    * fixed_ar: the arithmetic after dividing by Z = 4^(n(2n+2));
    * inj_fixed: for every distinguisher D and every e, eventually, with E = e(n) + 2,
        2 G E 2^n <= U E 2^n + 2^(l+1) E + 2 (2n+2) 2^l 2^n,
      where G = #{w in {0,1}^l : D(G(w))} and U = #{u in {0,1}^(l+1) : D(u)}; i.e.
        Pr[D(G)] <= Pr[D(U)] + 2^(-n) + (2n+2)/E.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf45

namespace Found.Owf46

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
open Found.Owf36 (InjOn)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf44 (Ginj)
open Found.Owf45 (inj_norm)

theorem pow_mul2 (a : Nat) : forall j, Nat.pow (pow2 a) j = pow2 (a * j)
  | 0 => rfl
  | j + 1 => by
    show Nat.pow (pow2 a) j * pow2 a = pow2 (a * j + a)
    rw [pow_mul2 a j, Found.Owf5.pow2_add]

theorem pow2_mono (a b : Nat) (h : a <= b) : pow2 a <= pow2 b := by
  have ⟨d, hd⟩ := Found.Owf10.exists_add a b h
  rw [← hd, Found.Owf5.pow2_add]
  have := Nat.mul_le_mul_left (pow2 a) (Found.Owf1.pow2_pos d)
  rw [Nat.mul_one] at this
  exact this

def mP (n : Nat) : Nat := (n + n + 1 + 1) * (n + n) + 1

def LsP (Lf : Nat -> Nat) (n : Nat) : Nat := (n + n + 1 + 1) * (Lf n + (n + 1))

def lenP (Lf : Nat -> Nat) (n : Nat) : Nat := mP n * LsP Lf n + (n + n + 1 + 1) * (n + n)

theorem size_ok (n : Nat) : pow2 (mP n) * pow2 (2 * n) <= Nat.pow (pow2 (n + (n + 1))) (n + n + 1 + 1) := by
  rw [pow_mul2, ← Found.Owf5.pow2_add]
  apply pow2_mono
  show (n + n + 1 + 1) * (n + n) + 1 + 2 * n <= (n + (n + 1)) * (n + n + 1 + 1)
  have e : (n + (n + 1)) * (n + n + 1 + 1) = ((n + n + 1 + 1) * (n + n) + 1 + 2 * n) + 1 := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem fixed_ar (G E Q U Hs Z t : Nat) (hZ : 1 <= Z)
    (h : G * E * (2 * Z) * Q <= Z * U * E * Q + Z * Hs * (2 * Z) * E + Z * Hs * (t + 1) * (2 * Z) * Q) :
    G * 2 * E * Q <= U * E * Q + 2 * (Hs * Z) * E + 2 * (t + 1) * (Hs * Z) * Q := by
  apply Found.Owf10.mul_cancel_le Z _ _ hZ
  have e1 : G * E * (2 * Z) * Q = Z * (G * 2 * E * Q) := by lib_nat
  have e2 : Z * U * E * Q + Z * Hs * (2 * Z) * E + Z * Hs * (t + 1) * (2 * Z) * Q =
      Z * (U * E * Q + 2 * (Hs * Z) * E + 2 * (t + 1) * (Hs * Z) * Q) := by lib_nat
  rw [e1, e2] at h
  exact h

theorem m_eq (n : Nat) : pow2 (mP n) = 2 * Nat.pow (pow2 n * pow2 n) (n + n + 1 + 1) := by
  have e : pow2 n * pow2 n = pow2 (n + n) := (Found.Owf5.pow2_add n n).symm
  rw [e, pow_mul2]
  show pow2 ((n + n + 1 + 1) * (n + n) + 1) = 2 * pow2 ((n + n) * (n + n + 1 + 1))
  rw [Found.Owf5.pow2_add, Nat.mul_comm (n + n + 1 + 1) (n + n)]
  exact Nat.mul_comm _ _

theorem seed_eq (Lf : Nat -> Nat) (n : Nat) :
    pow2 (lenP Lf n) = pow2 (mP n * LsP Lf n) * Nat.pow (pow2 n * pow2 n) (n + n + 1 + 1) := by
  have e : pow2 n * pow2 n = pow2 (n + n) := (Found.Owf5.pow2_add n n).symm
  rw [e, pow_mul2, lenP, Found.Owf5.pow2_add, Nat.mul_comm (n + n) (n + n + 1 + 1)]

/-- The injective-OWF generator with fixed parameters (one-bit stretch). -/
theorem inj_fixed (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun w => acc M D (pe b n) (encA a (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) w))) (allBits (lenP Lf n)) *
          2 * (pe e n + 2) * pow2 n <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (mP n * LsP Lf n + mP n)) * (pe e n + 2) * pow2 n +
          2 * pow2 (lenP Lf n) * (pe e n + 2) + 2 * (n + n + 1 + 1) * pow2 (lenP Lf n) * pow2 n := by
  cases inj_norm M encA f Lf hi hlf encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a => ?_)
    have h := hn0 n hn a (n + n + 1) (mP n) n (size_ok n)
    have eU : sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits (mP n)))
          (allBits (mP n * ((n + n + 1 + 1) * (Lf n + (n + 1))))) =
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (mP n * LsP Lf n + mP n)) := by
      rw [count_split]
      exact sumL_congr _ _ (fun s => sumL_bv _ _) _
    rw [eU, m_eq] at h
    have hZ : 1 <= Nat.pow (pow2 n * pow2 n) (n + n + 1 + 1) := by
      rw [← Found.Owf5.pow2_add, pow_mul2]
      exact Found.Owf1.pow2_pos _
    have r := fixed_ar _ _ _ _ _ _ _ hZ h
    have es : pow2 (mP n * ((n + n + 1 + 1) * (Lf n + (n + 1)))) * Nat.pow (pow2 n * pow2 n) (n + n + 1 + 1) =
        pow2 (lenP Lf n) := (seed_eq Lf n).symm
    rw [es] at r
    exact r

end Found.Owf46

#print axioms Found.Owf46.pow_mul2
#print axioms Found.Owf46.pow2_mono
#print axioms Found.Owf46.size_ok
#print axioms Found.Owf46.fixed_ar
#print axioms Found.Owf46.m_eq
#print axioms Found.Owf46.seed_eq
#print axioms Found.Owf46.inj_fixed
