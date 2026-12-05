/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 47. found/Owf47 -- the injective-OWF generator in the generator form of piece 9, at
  the seed lengths l(n) = lenP Lf n: for every distinguisher D and every polynomial e0, eventually
      #{w : D(G w)} * 2 * (e0(n) + 2) <= #{u : D(u)} * (e0(n) + 2) + 2^(l(n) + 1),
  i.e. Pr[D(G)] <= Pr[D(U)] + 1/(e0(n) + 2).

    * eH: the hard-core parameter 2 (2n+2) (e0 + 2) chosen from e0;
    * choose_ar: the arithmetic (multiply by E0, use 2 E0 <= 2^n and 2 (2n+2) E0 <= E, cancel E 2^n);
    * inj_gen_l: the generator inequality at seed length l(n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf46

namespace Found.Owf47

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf36 (InjOn)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf44 (Ginj)
open Found.Owf46 (mP LsP lenP inj_fixed)

def eH (e0 : PE) : PE := .mul (.c 2) (.mul (.add (.add .x .x) (.c 2)) (.add e0 (.c 2)))

theorem choose_ar (G U S E Q E0 T : Nat) (hEQ : 1 <= E * Q)
    (h : G * 2 * E * Q <= U * E * Q + 2 * S * E + 2 * T * S * Q)
    (hQ : 2 * E0 <= Q) (hE : 2 * T * E0 <= E) :
    G * 2 * E0 <= U * E0 + 2 * S := by
  apply Found.Owf10.mul_cancel_le (E * Q) _ _ hEQ
  have h1 := Nat.mul_le_mul_right E0 h
  have k1 : 2 * E0 * E <= Q * E := Nat.mul_le_mul_right E hQ
  have k2 : 2 * T * E0 * Q <= E * Q := Nat.mul_le_mul_right Q hE
  have k3 : 2 * (E0 * E + T * E0 * Q) <= 2 * (E * Q) := by
    have e1 : 2 * (E0 * E + T * E0 * Q) = 2 * E0 * E + 2 * T * E0 * Q := by lib_nat
    rw [e1]
    refine Nat.le_trans (Nat.add_le_add k1 k2) (Nat.le_of_eq ?_)
    lib_nat
  have k4 : E0 * E + T * E0 * Q <= E * Q := Found.Owf10.mul_cancel_le 2 _ _ (Nat.le_succ 1) k3
  have k5 := Nat.mul_le_mul_left (2 * S) k4
  have e3 : (U * E * Q + 2 * S * E + 2 * T * S * Q) * E0 = U * E * Q * E0 + 2 * S * (E0 * E + T * E0 * Q) := by lib_nat
  rw [e3] at h1
  have h2 := Nat.le_trans h1 (Nat.add_le_add_left k5 _)
  have e4 : G * 2 * E * Q * E0 = E * Q * (G * 2 * E0) := by lib_nat
  have e5 : U * E * Q * E0 + 2 * S * (E * Q) = E * Q * (U * E0 + 2 * S) := by lib_nat
  rw [e4, e5] at h2
  exact h2

/-- The injective-OWF generator fools every distinguisher at the seed lengths l(n). -/
theorem inj_gen_l (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e0 : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun w => acc M D (pe b n) (encA a (Ginj f n (mP n) (LsP Lf n) (n + n + 1 + 1) w))) (allBits (lenP Lf n)) *
          2 * (pe e0 n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (mP n * LsP Lf n + mP n)) * (pe e0 n + 2) +
          2 * pow2 (lenP Lf n) := by
  cases inj_fixed M encA f Lf hi hlf encPQ encS hc hl hcl hhl D b (eH e0) with
  | intro n0 hn0 =>
    cases Found.Owf17.eventually_pow2 (.mul (.c 2) (.add e0 (.c 2))) with
    | intro n1 hn1 =>
      refine Exists.intro (n0 + n1) (fun n hn a => ?_)
      have h := hn0 n (Nat.le_trans (Nat.le_add_right n0 n1) hn) a
      have hQ : 2 * (pe e0 n + 2) <= pow2 n := hn1 n (Nat.le_trans (Nat.le_add_left n1 n0) hn)
      have hE : 2 * (n + n + 1 + 1) * (pe e0 n + 2) <= pe (eH e0) n + 2 := by
        show 2 * (n + n + 1 + 1) * (pe e0 n + 2) <= 2 * ((n + n + 2) * (pe e0 n + 2)) + 2
        have e : 2 * (n + n + 1 + 1) * (pe e0 n + 2) = 2 * ((n + n + 2) * (pe e0 n + 2)) := by lib_nat
        rw [e]
        exact Nat.le_add_right _ _
      have hEQ : 1 <= (pe (eH e0) n + 2) * pow2 n :=
        Nat.le_trans (Found.Owf1.pow2_pos n) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
          (Nat.mul_le_mul_right (pow2 n) (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _))))
      exact choose_ar _ _ _ _ _ _ _ hEQ h hQ hE

end Found.Owf47

#print axioms Found.Owf47.choose_ar
#print axioms Found.Owf47.inj_gen_l
