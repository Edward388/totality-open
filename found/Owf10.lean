/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 10. found/Owf10 -- stretching a one-bit generator to any polynomial length
  (Blum--Micali / Yao hybrid argument, counting form, security against programs with advice).

  With L a polynomial and l = L(n) >= 1 for large n, the generator s -> Gk G l s (Owf9) is
  pseudorandom against programs with advice:
    * chain: summing the hybrid steps Owf9.pair along i + m = l,
        hyb i m * 2^m * E <= hyb (i + m) 0 * E + m * 2^(i + n + m);
    * hyb_top, hyb_bot: hyb 0 l is the count on generator outputs, hyb l 0 is 2^n times the
      count on uniform strings of length l;
    * cancel: X (l F + 2) <= Y (l F + 2) + l Z with l >= 1 gives X F <= Y F + Z;
    * stretch_prg: for every D, budget b and polynomial e there is n0 with, for all n >= n0
      and every advice a,
        cG a * 2^l * (e + 2) <= cU a * 2^n * (e + 2) + 2^(n + l),
      i.e. advantage cG / 2^n - cU / 2^l at most 1 / (e(n) + 2).
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Owf9

namespace Found.Owf10

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc add_mul' add_cancel_le)
open Found.Owf5 (pow2_add)
open Found.Owf6 (count_const)
open Found.Owf8 (sumL)
open Found.Owf9 (Gk hyb PRGa HybLaw pair sumL_mulR)

theorem mul_assoc' (a b : Nat) : forall c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [mul_assoc' a b c, Nat.mul_add]

theorem mul_comm' (a : Nat) : forall b, a * b = b * a
  | 0 => (Nat.zero_mul a).symm
  | b + 1 => by
    show a * b + a = (b + 1) * a
    rw [add_mul', Nat.one_mul, mul_comm' a b]

theorem app_nil : forall r : List Bool, r ++ [] = r
  | [] => rfl
  | x :: r => congrArg (x :: ·) (app_nil r)

theorem sumL_bv (g : List Bool -> Bool) : forall A : List (List Bool), sumL (fun r => bv (g r)) A = count g A
  | [] => rfl
  | x :: A => by
    show sumL (fun r => bv (g r)) A + bv (g x) = count g A + bv (g x)
    rw [sumL_bv g A]

theorem sumL_congr (f g : List Bool -> Nat) (h : forall r, f r = g r) : forall A : List (List Bool),
    sumL f A = sumL g A
  | [] => rfl
  | x :: A => by
    show sumL f A + f x = sumL g A + g x
    rw [sumL_congr f g h A, h x]

section
variable (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)

theorem hyb_top (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (l : Nat) :
    hyb M encA G D b n a 0 l = count (fun s => acc M D (pe b n) (encA a (Gk G l s))) (allBits n) :=
  Nat.zero_add _

theorem hyb_bot (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (l : Nat) :
    hyb M encA G D b n a l 0 = count (fun u => acc M D (pe b n) (encA a u)) (allBits l) * pow2 n := by
  show sumL (fun r => count (fun _ => acc M D (pe b n) (encA a (r ++ []))) (allBits n)) (allBits l) = _
  rw [sumL_congr _ (fun r => bv (acc M D (pe b n) (encA a r)) * pow2 n)
    (fun r => by rw [count_const, app_nil]) (allBits l), sumL_mulR, sumL_bv]

end

theorem pow_step (i n m : Nat) : pow2 i * pow2 (n + 1) * pow2 m = pow2 (i + n + (m + 1)) := by
  rw [← pow2_add, ← pow2_add]
  refine congrArg pow2 ?_
  rw [← Nat.add_assoc i n 1, Nat.add_assoc (i + n) 1 m, Nat.add_comm 1 m]

theorem chain (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (E : Nat)
    (hp : forall i j, hyb M encA G D b n a i (j + 1) * 2 * E <=
      hyb M encA G D b n a (i + 1) j * E + pow2 i * pow2 (n + 1)) :
    forall m i, hyb M encA G D b n a i m * pow2 m * E <=
      hyb M encA G D b n a (i + m) 0 * E + m * pow2 (i + n + m) := by
  intro m
  induction m with
  | zero =>
    intro i
    show hyb M encA G D b n a i 0 * 1 * E <= hyb M encA G D b n a i 0 * E + 0 * pow2 (i + n + 0)
    rw [Nat.mul_one]
    exact Nat.le_add_right _ _
  | succ m ih =>
    intro i
    have h1 : hyb M encA G D b n a i (m + 1) * pow2 (m + 1) * E =
        hyb M encA G D b n a i (m + 1) * 2 * E * pow2 m := by
      rw [mul_assoc', mul_assoc', mul_assoc']
      refine congrArg (hyb M encA G D b n a i (m + 1) * ·) ?_
      show (pow2 m + pow2 m) * E = 2 * (E * pow2 m)
      rw [mul_comm' 2 (E * pow2 m), Found.Owf5.mul_two', mul_comm' E (pow2 m), add_mul']
    rw [h1]
    have h2 := Nat.mul_le_mul_right (pow2 m) (hp i m)
    rw [add_mul', pow_step] at h2
    refine Nat.le_trans h2 ?_
    have h3 : hyb M encA G D b n a (i + 1) m * E * pow2 m = hyb M encA G D b n a (i + 1) m * pow2 m * E := by
      rw [mul_assoc', mul_comm' E, ← mul_assoc']
    rw [h3]
    refine Nat.le_trans (Nat.add_le_add_right (ih (i + 1)) _) ?_
    have e1 : i + 1 + m = i + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
    have e2 : i + 1 + n + m = i + n + (m + 1) := by
      rw [Nat.add_assoc i 1 n, Nat.add_comm 1 n, ← Nat.add_assoc, Nat.add_assoc (i + n) 1 m, Nat.add_comm 1 m]
    rw [e1, e2, Nat.add_assoc, add_mul', Nat.one_mul]
    exact Nat.le_refl _

theorem mul_cancel_le (a b c : Nat) (ha : 1 <= a) (h : a * b <= a * c) : b <= c := by
  cases Nat.lt_or_ge c b with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have t : a * (c + 1) <= a * b := Nat.mul_le_mul_left a hlt
    rw [Nat.mul_add, Nat.mul_one] at t
    have t2 : a * c + a <= a * c + 0 := Nat.le_trans t (Nat.le_trans h (Nat.le_of_eq (Nat.add_zero _).symm))
    exact absurd (Nat.le_trans ha (add_cancel_le _ _ _ t2)) (Nat.not_succ_le_zero 0)

theorem exists_add (a b : Nat) (h : a <= b) : Exists fun d => a + d = b := by
  induction h with
  | refl => exact Exists.intro 0 rfl
  | step _ ih =>
    cases ih with
    | intro d hd => exact Exists.intro (d + 1) (congrArg Nat.succ hd)

theorem cancel (X Y Z l F : Nat) (hl : 1 <= l) (h : X * (l * F + 2) <= Y * (l * F + 2) + l * Z) :
    X * F <= Y * F + Z := by
  cases Nat.lt_or_ge Y X with
  | inr hle => exact Nat.le_trans (Nat.mul_le_mul_right F hle) (Nat.le_add_right _ _)
  | inl hlt =>
    cases exists_add Y X (Nat.le_of_lt hlt) with
    | intro d hd =>
      rw [← hd] at h
      rw [← hd, add_mul']
      refine Nat.add_le_add_left ?_ _
      rw [add_mul'] at h
      have h1 : d * (l * F + 2) <= l * Z := add_cancel_le _ _ _ h
      have h2 : l * (d * F) <= l * Z := by
        refine Nat.le_trans ?_ h1
        rw [Nat.mul_add, ← mul_assoc' d l F, mul_comm' d l, mul_assoc']
        exact Nat.le_add_right _ _
      exact mul_cancel_le l _ _ hl h2

/-- The stretched generator is pseudorandom against programs with advice. -/
theorem stretch_prg (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (encR : List Bool -> List Bool -> List Bool) (hp : PRGa M encA G) (hl : HybLaw M encA G encR)
    (L : PE) (n1 : Nat) (hL : forall n, n1 <= n -> 1 <= pe L n) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      count (fun s => acc M D (pe b n) (encA a (Gk G (pe L n) s))) (allBits n) * pow2 (pe L n) * (pe e n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (pe L n)) * pow2 n * (pe e n + 2) +
          pow2 (n + pe L n) := by
  cases pair M encA G encR hp hl D b (PE.mul L (PE.add e (PE.c 2))) with
  | intro n0 hn =>
    refine Exists.intro (n0 + n1) (fun n hn01 a => ?_)
    have h0 : n0 <= n := Nat.le_trans (Nat.le_add_right n0 n1) hn01
    have h1 : n1 <= n := Nat.le_trans (Nat.le_add_left n1 n0) hn01
    have hc := chain M encA G D b n a _ (fun i j => hn n h0 a i j) (pe L n) 0
    rw [hyb_top, Nat.zero_add (pe L n), hyb_bot, Nat.zero_add n] at hc
    exact cancel _ _ _ (pe L n) (pe e n + 2) (hL n h1) hc

end Found.Owf10

#print axioms Found.Owf10.mul_assoc'
#print axioms Found.Owf10.mul_comm'
#print axioms Found.Owf10.app_nil
#print axioms Found.Owf10.sumL_bv
#print axioms Found.Owf10.sumL_congr
#print axioms Found.Owf10.hyb_top
#print axioms Found.Owf10.hyb_bot
#print axioms Found.Owf10.pow_step
#print axioms Found.Owf10.chain
#print axioms Found.Owf10.mul_cancel_le
#print axioms Found.Owf10.exists_add
#print axioms Found.Owf10.cancel
#print axioms Found.Owf10.stretch_prg
