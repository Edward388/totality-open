/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 105. found/Owf105 -- the generator assembly, step A (statistical, second hash): in
  the generator output (s1, h1(Gt W), s2, h2(W)) the second hash h2(W) = rT m2 W s2 can be
  replaced by a uniform z.  For any test Dt(s1, y, s2, z), with B = bl K t, Hm = 2^(m2 B) and
  out = #(outside the real window),
      (sum_{s1,W,s2} [Dt(s1, Gt W, s2, h2 W)]) * 2^m2 * 2^e
        <= (sum_{s1,W,s2,z} [Dt(s1, Gt W, s2, z)]) * 2^e
           + 2^Ls (Hm 2^m2 2^B) + 2^Ls (out Hm 2^m2 2^e)
  once 2^m2 2^(2e) <= 2^Lam (piece 102 inside the window, the trivial bound outside).
    * split_w, inner_le, count_le_all: splitting along the window and trivial bounds;
    * stepA1: one first seed; stepA: summed over the first seeds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf104

namespace Found.Owf105

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_add sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf83 (bl)
open Found.Owf94 (Gt)
open Found.Owf102 (rwin h2_lhl)

theorem split_w (g : List Bool -> Bool) (f : List Bool -> Nat) (A : List (List Bool)) :
    sumL f A = sumL (fun x => bv (g x) * f x) A + sumL (fun x => bv (!(g x)) * f x) A := by
  rw [← sumL_add]
  refine sumL_congr _ _ (fun x => ?_) A
  cases g x with
  | true => show f x = 1 * f x + 0 * f x; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  | false => show f x = 0 * f x + 1 * f x; rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add]

theorem bv_le_one (b : Bool) : bv b <= 1 := by
  cases b with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem inner_le (T : List Bool -> Bool) (k : Nat) : sumL (fun s => bv (T s)) (allBits k) <= pow2 k := by
  refine Nat.le_trans (sumL_mono _ (fun _ => 1) _ (fun s _ => bv_le_one (T s))) (Nat.le_of_eq ?_)
  rw [sumL_const_eq, len_allBits, Nat.mul_one]

/-- Summing a linear bound over a list. -/
theorem sum_lin (a b : List Bool -> Nat) (M E c1 c2 : Nat) (h : forall x, a x * M * E <= b x * E + c1 + c2) :
    forall A : List (List Bool), sumL a A * M * E <=
      sumL b A * E + count (fun _ => true) A * c1 + count (fun _ => true) A * c2
  | [] => by
    show 0 * M * E <= 0 * E + 0 * c1 + 0 * c2
    have e : 0 * M * E = 0 := by lib_nat
    rw [e]
    exact Nat.zero_le _
  | x :: A => by
    show (sumL a A + a x) * M * E <=
      (sumL b A + b x) * E + (count (fun _ => true) A + 1) * c1 + (count (fun _ => true) A + 1) * c2
    have ih := sum_lin a b M E c1 c2 h A
    have hx := h x
    revert ih hx
    generalize sumL a A = SA
    generalize sumL b A = SB
    generalize count (fun _ => true) A = cA
    generalize a x = ax
    generalize b x = bx
    intro ih hx
    have e1 : (SA + ax) * M * E = SA * M * E + ax * M * E := by lib_nat
    have e2 : (SB + bx) * E + (cA + 1) * c1 + (cA + 1) * c2 =
        (SB * E + cA * c1 + cA * c2) + (bx * E + c1 + c2) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add ih hx

theorem count_le_all (g : List Bool -> Bool) (k : Nat) : count g (allBits k) <= pow2 k := by
  rw [← sumL_bv]
  exact inner_le g k

theorem bv_mul_le (b : Bool) (x : Nat) : bv b * x <= x := by
  cases b with
  | true => exact Nat.le_of_eq (Nat.one_mul x)
  | false => rw [show bv false * x = 0 * x from rfl, Nat.zero_mul]; exact Nat.zero_le x

section stepA
variable (G : List Bool -> List Bool) (K L : Nat) (hG : forall u, u.length = K -> (G u).length = L)
  (R Lam t m2 e : Nat) (hR : 1 <= R) (hm : pow2 m2 * pow2 (2 * e) <= pow2 Lam)

include hG hR hm in
theorem stepA1 (T : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun W => sumL (fun s => bv (T s (Gt G K t W) (rT m2 W s))) (allBits (m2 * bl K t))) (allBits (bl K t)) *
        pow2 m2 * pow2 e <=
      sumL (fun W => sumL (fun s => sumL (fun z => bv (T s (Gt G K t W) z)) (allBits m2)) (allBits (m2 * bl K t)))
          (allBits (bl K t)) * pow2 e +
        pow2 (m2 * bl K t) * pow2 m2 * pow2 (bl K t) +
        count (fun W => !(rwin G K R Lam t W)) (allBits (bl K t)) * pow2 (m2 * bl K t) * pow2 m2 * pow2 e := by
  have hs := split_w (rwin G K R Lam t)
    (fun W => sumL (fun s => bv (T s (Gt G K t W) (rT m2 W s))) (allBits (m2 * bl K t))) (allBits (bl K t))
  have h1 := h2_lhl G K L hG m2 e R Lam t hR hm T
  have hsec : sumL (fun W => bv (!(rwin G K R Lam t W)) *
        sumL (fun s => bv (T s (Gt G K t W) (rT m2 W s))) (allBits (m2 * bl K t))) (allBits (bl K t)) <=
      count (fun W => !(rwin G K R Lam t W)) (allBits (bl K t)) * pow2 (m2 * bl K t) := by
    rw [← sumL_bv, ← sumL_mulR]
    exact sumL_mono _ _ _ (fun W _ => Nat.mul_le_mul_left _ (inner_le _ _))
  have hmid : sumL (fun W => bv (rwin G K R Lam t W) * sumL (fun s => sumL (fun z => bv (T s (Gt G K t W) z))
        (allBits m2)) (allBits (m2 * bl K t))) (allBits (bl K t)) <=
      sumL (fun W => sumL (fun s => sumL (fun z => bv (T s (Gt G K t W) z)) (allBits m2)) (allBits (m2 * bl K t)))
        (allBits (bl K t)) :=
    sumL_mono _ _ _ (fun W _ => bv_mul_le _ _)
  have hc := count_le_all (rwin G K R Lam t) (bl K t)
  rw [hs]
  revert h1 hsec hmid hc
  generalize sumL (fun W => bv (rwin G K R Lam t W) *
    sumL (fun s => bv (T s (Gt G K t W) (rT m2 W s))) (allBits (m2 * bl K t))) (allBits (bl K t)) = F1
  generalize sumL (fun W => bv (!(rwin G K R Lam t W)) *
    sumL (fun s => bv (T s (Gt G K t W) (rT m2 W s))) (allBits (m2 * bl K t))) (allBits (bl K t)) = S1
  generalize sumL (fun W => bv (rwin G K R Lam t W) * sumL (fun s => sumL (fun z => bv (T s (Gt G K t W) z))
    (allBits m2)) (allBits (m2 * bl K t))) (allBits (bl K t)) = Mw
  generalize sumL (fun W => sumL (fun s => sumL (fun z => bv (T s (Gt G K t W) z)) (allBits m2))
    (allBits (m2 * bl K t))) (allBits (bl K t)) = Mi
  generalize count (rwin G K R Lam t) (allBits (bl K t)) = cr
  generalize count (fun W => !(rwin G K R Lam t W)) (allBits (bl K t)) = co
  generalize pow2 (m2 * bl K t) = Hm
  generalize pow2 m2 = M
  generalize pow2 e = E
  generalize pow2 (bl K t) = Bp
  intro h1 hsec hmid hc
  have a1 : F1 * M * E <= Mi * E + Hm * M * Bp :=
    Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right _ hmid) (Nat.mul_le_mul_left _ hc))
  have a2 : S1 * M * E <= co * Hm * M * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsec)
  have e1 : (F1 + S1) * M * E = F1 * M * E + S1 * M * E := by lib_nat
  rw [e1]
  exact Nat.add_le_add a1 a2

include hG hR hm in
theorem stepA (Ls : Nat) (Dt : List Bool -> List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s1 => sumL (fun W => sumL (fun s => bv (Dt s1 (Gt G K t W) s (rT m2 W s))) (allBits (m2 * bl K t)))
        (allBits (bl K t))) (allBits Ls) * pow2 m2 * pow2 e <=
      sumL (fun s1 => sumL (fun W => sumL (fun s => sumL (fun z => bv (Dt s1 (Gt G K t W) s z)) (allBits m2))
          (allBits (m2 * bl K t))) (allBits (bl K t))) (allBits Ls) * pow2 e +
        pow2 Ls * (pow2 (m2 * bl K t) * pow2 m2 * pow2 (bl K t)) +
        pow2 Ls * (count (fun W => !(rwin G K R Lam t W)) (allBits (bl K t)) * pow2 (m2 * bl K t) * pow2 m2 * pow2 e) := by
  have h := sum_lin _ _ (pow2 m2) (pow2 e) _ _
    (fun s1 => stepA1 G K L hG R Lam t m2 e hR hm (fun s y z => Dt s1 y s z)) (allBits Ls)
  rw [len_allBits] at h
  exact h

end stepA

end Found.Owf105

#print axioms Found.Owf105.split_w
#print axioms Found.Owf105.inner_le
#print axioms Found.Owf105.bv_le_one
#print axioms Found.Owf105.count_le_all
#print axioms Found.Owf105.sum_lin
#print axioms Found.Owf105.bv_mul_le
#print axioms Found.Owf105.stepA1
#print axioms Found.Owf105.stepA
