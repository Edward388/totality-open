/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 26. found/Owf26 -- counting the good seeds (Goldreich--Levin).

    * corrX n P x: number of r with P r = <x, r>; count_hh: shifting by e_i keeps it;
    * coord_bound: if 2^n (E + 1) <= corrX (2E), the seeds bad for coordinate i number B with
      B M <= 2^(n l) E^2;
    * anyN, sumN, union_N: union over the coordinates;
    * seeds_half: if moreover 2 n E^2 <= M, at least half of the seeds are good for every
      coordinate.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf25

namespace Found.Owf26

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (add_mul' add_cancel_le)
open Found.Owf7 (xb)
open Found.Owf8 (sumL len_allBits)
open Found.Owf10 (mul_comm' mul_assoc' mul_cancel_le)
open Found.Owf12 (swap4)
open Found.Owf19 (xorL ip count_shift)
open Found.Owf20 (rT xorL_comm)
open Found.Owf23 (add_swap4 le_half)
open Found.Owf24 (sel gl_cheb)
open Found.Owf25 (eU hh len_eU)

def corrX (n : Nat) (P : List Bool -> Bool) (x : List Bool) : Nat :=
  count (fun r => !(xb (P r) (ip x r))) (allBits n)

theorem count_hh (n : Nat) (P : List Bool -> Bool) (x : List Bool) (i : Nat) :
    count (hh n P x i) (allBits n) = corrX n P x := by
  rw [Found.Owf3.count_ext (hh n P x i) (fun r => (fun v => !(xb (P v) (ip x v))) (xorL (eU n i) r))
    (fun r => by show (!(xb (P (xorL r (eU n i))) (ip x (xorL r (eU n i))))) = _; rw [xorL_comm])]
  exact count_shift n (eU n i) (fun v => !(xb (P v) (ip x v))) (len_eU n i)

def badI (n : Nat) (P : List Bool -> Bool) (x : List Bool) (l i : Nat) (s : List Bool) : Bool :=
  Nat.ble (sumL (fun t => bv (hh n P x i (rT n t s))) (sel l) + sumL (fun t => bv (hh n P x i (rT n t s))) (sel l))
    (count (fun _ => true) (sel l))

/-- One coordinate. -/
theorem coord_bound (n : Nat) (P : List Bool -> Bool) (x : List Bool) (l i E : Nat)
    (hg : pow2 n * (E + 1) <= corrX n P x * (E + E)) :
    count (badI n P x l i) (allBits (n * l)) * count (fun _ => true) (sel l) <= pow2 (n * l) * (E * E) := by
  let q := pow2 n
  let c := count (hh n P x i) (allBits n)
  have hc : c = corrX n P x := count_hh n P x i
  have hd : q * (E + E) + (q + q) <= c * (E + E) + c * (E + E) := by
    rw [hc]
    have e : q * (E + E) + (q + q) = q * (E + 1) + q * (E + 1) := by
      rw [Nat.mul_succ, Nat.mul_add, add_swap4]
    rw [e]
    exact Nat.add_le_add hg hg
  have r := gl_cheb n l (hh n P x i) (E + E) q hd
  let B := count (badI n P x l i) (allBits (n * l))
  let M := count (fun _ => true) (sel l)
  have r' : B * (M * (q * q)) + B * (M * (q * q)) + (B * (M * (q * q)) + B * (M * (q * q))) <=
      pow2 (n * l) * ((q * (E + E)) * (q * (E + E))) := r
  have e1 : pow2 (n * l) * ((q * (E + E)) * (q * (E + E))) =
      (q * q) * ((pow2 (n * l) * (E * E) + pow2 (n * l) * (E * E)) + (pow2 (n * l) * (E * E) + pow2 (n * l) * (E * E))) := by
    rw [swap4 q (E + E) q (E + E), ← mul_assoc' (pow2 (n * l)) (q * q) ((E + E) * (E + E)),
      mul_comm' (pow2 (n * l)) (q * q), mul_assoc' (q * q) (pow2 (n * l)) ((E + E) * (E + E)),
      Nat.mul_add (E + E) E E, add_mul' E E E,
      Nat.mul_add (pow2 (n * l)) (E * E + E * E) (E * E + E * E), Nat.mul_add (pow2 (n * l)) (E * E) (E * E)]
  have e2 : B * (M * (q * q)) = (q * q) * (B * M) := by
    rw [← mul_assoc' B M (q * q), mul_comm' (B * M) (q * q)]
  rw [e1, e2, ← Nat.mul_add (q * q) (B * M) (B * M), ← Nat.mul_add (q * q) (B * M + B * M) (B * M + B * M)] at r'
  have hq : 1 <= q * q := Nat.mul_le_mul (Found.Owf1.pow2_pos n) (Found.Owf1.pow2_pos n)
  exact le_half (le_half (mul_cancel_le _ _ _ hq r'))

def anyN (F : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | n + 1 => F n || anyN F n

def sumN (F : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumN F n + F n

theorem union_N (B : Nat -> List Bool -> Bool) (A : List (List Bool)) : forall n,
    count (fun s => anyN (fun i => B i s) n) A <= sumN (fun i => count (B i) A) n
  | 0 => Nat.le_of_eq (Found.Owf2.count_zero _ (fun _ => rfl) A)
  | n + 1 => by
    refine Nat.le_trans (Found.Owf2.count_le_add _ (B n) _ (fun u => Found.Owf2.bv_or _ _) A) ?_
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add_right (union_N B A n) _)

theorem anyN_false (F : Nat -> Bool) : forall n, anyN F n = false -> forall i, i < n -> F i = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h1 : F n = false := Found.Owf7.or_false_l h
    have h2 : anyN F n = false := Found.Owf7.or_false_r h
    cases Nat.lt_or_ge i n with
    | inl hl => exact anyN_false F n h2 i hl
    | inr hg =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg]
      exact h1

theorem sumN_le (F : Nat -> Nat) (c : Nat) (h : forall i, F i <= c) : forall n, sumN F n <= n * c
  | 0 => Nat.le_of_eq (Nat.zero_mul c).symm
  | n + 1 => by
    show sumN F n + F n <= (n + 1) * c
    rw [Nat.succ_mul]
    exact Nat.add_le_add (sumN_le F c h n) (h n)

theorem sumN_mulR (F : Nat -> Nat) (c : Nat) : forall n, sumN (fun i => F i * c) n = sumN F n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sumN (fun i => F i * c) n + F n * c = (sumN F n + F n) * c
    rw [sumN_mulR F c n, add_mul']

/-- At least half of the seeds are good for every coordinate. -/
theorem seeds_half (n : Nat) (P : List Bool -> Bool) (x : List Bool) (l E : Nat) (hE : 1 <= E)
    (hg : pow2 n * (E + 1) <= corrX n P x * (E + E))
    (hM : n * (E * E) * 2 <= count (fun _ => true) (sel l)) :
    pow2 (n * l) <= (1 + 1) * count (fun s => !(anyN (fun i => badI n P x l i s) n)) (allBits (n * l)) := by
  let N := pow2 (n * l)
  let M := count (fun _ => true) (sel l)
  let U := count (fun s => anyN (fun i => badI n P x l i s) n) (allBits (n * l))
  let G := count (fun s => !(anyN (fun i => badI n P x l i s) n)) (allBits (n * l))
  have hGU : G + U = N := by
    show G + U = pow2 (n * l)
    rw [← len_allBits]
    exact Found.Owf16.count_not (fun s => anyN (fun i => badI n P x l i s) n) (allBits (n * l))
  have hU : U + U <= N := by
    cases n with
    | zero =>
      have hU0 : U = 0 := Found.Owf2.count_zero _ (fun _ => rfl) _
      rw [hU0]
      exact Nat.zero_le _
    | succ n' =>
      have h1 : U * M <= (n' + 1) * (N * (E * E)) := by
        refine Nat.le_trans (Nat.mul_le_mul_right M (union_N (fun i s => badI (n' + 1) P x l i s) _ (n' + 1))) ?_
        rw [← sumN_mulR]
        exact sumN_le _ _ (fun i => coord_bound (n' + 1) P x l i E hg) (n' + 1)
      have h2 : U * ((n' + 1) * (E * E) * 2) <= (n' + 1) * (N * (E * E)) :=
        Nat.le_trans (Nat.mul_le_mul_left U hM) h1
      have e3 : U * ((n' + 1) * (E * E) * 2) = ((n' + 1) * (E * E)) * (U + U) := by
        rw [Found.Owf5.mul_two', Nat.mul_add, Nat.mul_add, mul_comm' U]
      have e4 : (n' + 1) * (N * (E * E)) = ((n' + 1) * (E * E)) * N := by
        rw [mul_comm' N (E * E), ← mul_assoc']
      rw [e3, e4] at h2
      have hp : 1 <= (n' + 1) * (E * E) := Nat.mul_le_mul (Nat.succ_pos n') (Nat.mul_le_mul hE hE)
      exact mul_cancel_le _ _ _ hp h2
  have h5 : U + U <= U + G := by
    rw [Nat.add_comm U G, hGU]
    exact hU
  have h6 : U <= G := add_cancel_le U U G h5
  show N <= (1 + 1) * G
  rw [← hGU, add_mul' 1 1 G, Nat.one_mul]
  exact Nat.add_le_add_left h6 G

end Found.Owf26

#print axioms Found.Owf26.count_hh
#print axioms Found.Owf26.coord_bound
#print axioms Found.Owf26.union_N
#print axioms Found.Owf26.anyN_false
#print axioms Found.Owf26.sumN_le
#print axioms Found.Owf26.sumN_mulR
#print axioms Found.Owf26.seeds_half
