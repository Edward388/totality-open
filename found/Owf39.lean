/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 39. found/Owf39 -- the hybrid over t independent copies (counting part).

  Real blocks S and ideal blocks I (for the injective-OWF generator: S = (f x, r, <x,r>) and
  I = (f x, r, u)). A test d on concatenations of t blocks satisfies, for every fixed prefix p
  and suffix q, the one-copy bound
      #{z in S : d(p z q)} * 2 * E <= #{z in I : d(p z q)} * E + g.
  Then with i real copies followed by j ideal ones,
      H(i, j) = 2^i * sum_{p in S^i} sum_{q in I^j} [d(p q)],
  and
    * step_sum: the one-copy bound summed over a list of suffixes;
    * hyb_step: H(i+1, j) * E <= H(i, j+1) * E + 2^i |S|^i |I|^j g;
    * hyb_chain: in the balanced case |I| = 2|S|,
        H(i, j+1) E <= H(0, i+j+1) E + i (2|S|)^(i+j) g;
    * hyb_full: H(t+1, 0) E <= H(0, t+1) E + (t+1) (2|S|)^t g.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf38

namespace Found.Owf39

open Found.Pnp8 (InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (add_mul')
open Found.Owf8 (sumL sumL_app)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_congr mul_assoc' mul_comm')
open Found.Owf14 (sumL_swap)
open Found.Owf20 (sumL_const_eq)

theorem app_assoc3 : forall (u v w : List Bool), (u ++ v) ++ w = u ++ (v ++ w)
  | [], _, _ => rfl
  | a :: u, v, w => by
    show a :: ((u ++ v) ++ w) = a :: (u ++ (v ++ w))
    rw [app_assoc3 u v w]

theorem app_nil3 : forall u : List Bool, u ++ [] = u
  | [] => rfl
  | a :: u => by
    show a :: (u ++ []) = a :: u
    rw [app_nil3 u]

def pre (z : List Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | q :: Q => (z ++ q) :: pre z Q

/-- All concatenations z ++ q, z from Z, q from Q. -/
def cat (Q : List (List Bool)) : List (List Bool) -> List (List Bool)
  | [] => []
  | z :: Z => pre z Q ++ cat Q Z

theorem sumL_pre (h : List Bool -> Nat) (z : List Bool) : forall Q : List (List Bool),
    sumL h (pre z Q) = sumL (fun q => h (z ++ q)) Q
  | [] => rfl
  | q :: Q => by
    show sumL h (pre z Q) + h (z ++ q) = sumL (fun q => h (z ++ q)) Q + h (z ++ q)
    rw [sumL_pre h z Q]

theorem sumL_cat (h : List Bool -> Nat) (Q : List (List Bool)) : forall Z : List (List Bool),
    sumL h (cat Q Z) = sumL (fun z => sumL (fun q => h (z ++ q)) Q) Z
  | [] => rfl
  | z :: Z => by
    show sumL h (pre z Q ++ cat Q Z) = sumL (fun z => sumL (fun q => h (z ++ q)) Q) Z + sumL (fun q => h (z ++ q)) Q
    rw [sumL_app, sumL_pre, sumL_cat h Q Z, Nat.add_comm]

theorem len_cat (Q Z : List (List Bool)) :
    count (fun _ => true) (cat Q Z) = count (fun _ => true) Z * count (fun _ => true) Q := by
  have e := sumL_cat (fun _ => 1) Q Z
  rw [sumL_const_eq, Nat.mul_one] at e
  rw [e, sumL_congr _ (fun _ => count (fun _ => true) Q * 1) (fun _ => sumL_const_eq 1 Q), sumL_const_eq, Nat.mul_one]

/-- i real blocks (prefixes) and j ideal blocks (suffixes). -/
def pw (S : List (List Bool)) : Nat -> List (List Bool)
  | 0 => [[]]
  | i + 1 => cat S (pw S i)

def sw (I : List (List Bool)) : Nat -> List (List Bool)
  | 0 => [[]]
  | j + 1 => cat (sw I j) I

def H (d : List Bool -> Bool) (S I : List (List Bool)) (i j : Nat) : Nat :=
  pow2 i * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (sw I j)) (pw S i)

theorem len_pw (S : List (List Bool)) : forall i, count (fun _ => true) (pw S i) = Nat.pow (count (fun _ => true) S) i
  | 0 => rfl
  | i + 1 => by
    show count (fun _ => true) (cat S (pw S i)) = Nat.pow (count (fun _ => true) S) i * count (fun _ => true) S
    rw [len_cat, len_pw S i]

theorem npow_add (a m : Nat) : forall n, Nat.pow a m * Nat.pow a n = Nat.pow a (m + n)
  | 0 => Nat.mul_one _
  | n + 1 => by
    show Nat.pow a m * (Nat.pow a n * a) = Nat.pow a (m + n) * a
    rw [← mul_assoc', npow_add a m n]

theorem len_sw (I : List (List Bool)) : forall j, count (fun _ => true) (sw I j) = Nat.pow (count (fun _ => true) I) j
  | 0 => rfl
  | j + 1 => by
    show count (fun _ => true) (cat (sw I j) I) = Nat.pow (count (fun _ => true) I) j * count (fun _ => true) I
    rw [len_cat, len_sw I j, Nat.mul_comm]

theorem sum_le (f g : List Bool -> Nat) (c E k : Nat) (h : forall x, f x * c <= g x * E + k) :
    forall A : List (List Bool), sumL f A * c <= sumL g A * E + count (fun _ => true) A * k
  | [] => by
    show 0 * c <= 0 * E + 0 * k
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | x :: A => by
    show (sumL f A + f x) * c <= (sumL g A + g x) * E + (count (fun _ => true) A + 1) * k
    rw [add_mul', add_mul', add_mul', Nat.one_mul]
    refine Nat.le_trans (Nat.add_le_add (sum_le f g c E k h A) (h x)) (Nat.le_of_eq ?_)
    exact Found.Owf23.add_swap4 _ _ _ _

/-- The one-copy bound summed over a list of suffixes. -/
theorem step_sum (d : List Bool -> Bool) (S I : List (List Bool)) (E g : Nat)
    (hp : forall p q : List Bool,
      sumL (fun z => bv (d (p ++ (z ++ q)))) S * 2 * E <= sumL (fun z => bv (d (p ++ (z ++ q)))) I * E + g)
    (p : List Bool) : forall Q : List (List Bool),
    sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) Q) S * 2 * E <=
      sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) Q) I * E + count (fun _ => true) Q * g := by
  intro Q
  rw [sumL_swap (fun z q => bv (d (p ++ (z ++ q)))) Q S, sumL_swap (fun z q => bv (d (p ++ (z ++ q)))) Q I, mul_assoc']
  exact sum_le _ _ (2 * E) E g (fun q => by rw [← mul_assoc']; exact hp p q) Q

theorem hyb_step (d : List Bool -> Bool) (S I : List (List Bool)) (E g : Nat)
    (hp : forall p q : List Bool,
      sumL (fun z => bv (d (p ++ (z ++ q)))) S * 2 * E <= sumL (fun z => bv (d (p ++ (z ++ q)))) I * E + g)
    (i j : Nat) :
    H d S I (i + 1) j * E <=
      H d S I i (j + 1) * E + pow2 i * Nat.pow (count (fun _ => true) S) i * Nat.pow (count (fun _ => true) I) j * g := by
  have hl : H d S I (i + 1) j = pow2 i * (sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) S) (pw S i) * 2) := by
    show (pow2 i + pow2 i) * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (sw I j)) (cat S (pw S i)) = _
    rw [← Found.Owf5.mul_two' (pow2 i), sumL_cat, sumL_congr _ _ (fun p => sumL_congr _ _ (fun z => sumL_congr _ _ (fun q => by
      rw [app_assoc3]) (sw I j)) S)]
    rw [mul_assoc', Nat.mul_comm 2]
  have hr : H d S I i (j + 1) = pow2 i * sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) I) (pw S i) := by
    show pow2 i * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (cat (sw I j) I)) (pw S i) = _
    rw [sumL_congr _ _ (fun p => sumL_cat (fun q => bv (d (p ++ q))) (sw I j) I)]
  rw [hl, hr]
  have hs : sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) S) (pw S i) * 2 * E <=
      sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) I) (pw S i) * E +
        count (fun _ => true) (pw S i) * (count (fun _ => true) (sw I j) * g) := by
    rw [mul_assoc']
    exact sum_le _ _ (2 * E) E _ (fun p => by rw [← mul_assoc']; exact step_sum d S I E g hp p (sw I j)) (pw S i)
  rw [len_pw, len_sw] at hs
  have h2 := Nat.mul_le_mul_left (pow2 i) hs
  rw [Nat.mul_add] at h2
  have e1 : pow2 i * (sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) S) (pw S i) * 2) * E =
      pow2 i * (sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) S) (pw S i) * 2 * E) := by
    rw [mul_assoc' (pow2 i)]
  have e2 : pow2 i * sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) I) (pw S i) * E =
      pow2 i * (sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) I) (pw S i) * E) := by
    rw [mul_assoc']
  rw [e1, e2]
  refine Nat.le_trans h2 (Nat.le_of_eq ?_)
  refine congrArg (fun w : Nat => pow2 i * (sumL (fun p => sumL (fun z => sumL (fun q => bv (d (p ++ (z ++ q)))) (sw I j)) I) (pw S i) * E) + w) ?_
  generalize Nat.pow (count (fun _ => true) S) i = A
  generalize Nat.pow (count (fun _ => true) I) j = B
  generalize pow2 i = P
  show P * (A * (B * g)) = P * A * B * g
  rw [mul_assoc' P A B, mul_assoc' P (A * B) g, mul_assoc' A B g]

theorem pow_two_mul (K : Nat) : forall i, pow2 i * Nat.pow K i = Nat.pow (2 * K) i
  | 0 => rfl
  | i + 1 => by
    show (pow2 i + pow2 i) * (Nat.pow K i * K) = Nat.pow (2 * K) i * (2 * K)
    rw [← pow_two_mul K i]
    generalize pow2 i = P
    generalize Nat.pow K i = Q
    rw [Nat.mul_comm 2 K, Found.Owf5.mul_two' K, Nat.mul_add, add_mul', mul_assoc' P Q K]

/-- The whole hybrid: i + j copies moved from real to ideal one at a time. -/
theorem hyb_chain (d : List Bool -> Bool) (S I : List (List Bool)) (E g : Nat)
    (hp : forall p q : List Bool,
      sumL (fun z => bv (d (p ++ (z ++ q)))) S * 2 * E <= sumL (fun z => bv (d (p ++ (z ++ q)))) I * E + g)
    (hI : count (fun _ => true) I = 2 * count (fun _ => true) S) :
    forall i j, H d S I i (j + 1) * E <= H d S I 0 (i + j + 1) * E + i * (Nat.pow (2 * count (fun _ => true) S) (i + j) * g) := by
  intro i
  induction i with
  | zero =>
    intro j
    rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | succ i ih =>
    intro j
    have h1 := hyb_step d S I E g hp i (j + 1)
    have h2 := ih (j + 1)
    rw [hI, pow_two_mul _ i] at h1
    have e : i + (j + 1) = i + 1 + j := by rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]
    rw [e] at h2
    refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_of_eq ?_))
    have e3 : Nat.pow (2 * count (fun _ => true) S) i * Nat.pow (2 * count (fun _ => true) S) (j + 1) * g =
        Nat.pow (2 * count (fun _ => true) S) (i + 1 + j) * g := by rw [npow_add, e]
    rw [e3, Nat.add_assoc, add_mul' i 1, Nat.one_mul]

theorem hyb_full (d : List Bool -> Bool) (S I : List (List Bool)) (E g : Nat)
    (hp : forall p q : List Bool,
      sumL (fun z => bv (d (p ++ (z ++ q)))) S * 2 * E <= sumL (fun z => bv (d (p ++ (z ++ q)))) I * E + g)
    (hI : count (fun _ => true) I = 2 * count (fun _ => true) S) (t : Nat) :
    H d S I (t + 1) 0 * E <= H d S I 0 (t + 1) * E + (t + 1) * (Nat.pow (2 * count (fun _ => true) S) t * g) := by
  have h1 := hyb_step d S I E g hp t 0
  have h2 := hyb_chain d S I E g hp hI t 0
  rw [hI, pow_two_mul _ t] at h1
  rw [Nat.add_zero] at h2
  refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_of_eq ?_))
  have e : Nat.pow (2 * count (fun _ => true) S) t * Nat.pow (2 * count (fun _ => true) S) 0 * g =
      Nat.pow (2 * count (fun _ => true) S) t * g := by rw [npow_add, Nat.add_zero]
  rw [e, Nat.add_assoc, add_mul' t 1, Nat.one_mul]
  rfl

end Found.Owf39

#print axioms Found.Owf39.app_assoc3
#print axioms Found.Owf39.sumL_cat
#print axioms Found.Owf39.len_cat
#print axioms Found.Owf39.len_pw
#print axioms Found.Owf39.len_sw
#print axioms Found.Owf39.npow_add
#print axioms Found.Owf39.sum_le
#print axioms Found.Owf39.step_sum
#print axioms Found.Owf39.hyb_step
#print axioms Found.Owf39.pow_two_mul
#print axioms Found.Owf39.hyb_chain
#print axioms Found.Owf39.hyb_full
