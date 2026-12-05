/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 34. found/Owf34 -- the leftover hash lemma for the linear hash family (a step of
  HILL: one-way functions give generators).

    * cs_sub: Cauchy--Schwarz restricted to a test T: the difference of the T-parts of two sums is
      bounded by the sum of all squared differences;
    * row, prs, sG_prs: the list of all pairs (seed, output) and sums over it;
    * lhl: for a source S of n-bit strings with collision count C, the hash h_s(x) = rT m x s of
      Owf32, and any test T on (seed, output), with H = 2^(mn), M = 2^m, K = |S|,
        A = sum_{(s,y) in T} N(s,y) M,  B = |T| K,
        A^2 + B^2 <= 2 A B + H M (C H M M),
      i.e. |Pr[T(s, h_s x)] - Pr[T(s, y)]|^2 <= M C / K^2 (= 2^m / K for a flat source).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf33

namespace Found.Owf34

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (sumL_const_eq)
open Found.Pnp218 (sG sG_app)
open Found.Pnp222 (sG_add sG_const sG_le_mem)
open Found.Owf31 (cs2)
open Found.Owf33 (N row_sum coll_bound)

theorem pt (t : Bool) (u v : Nat) :
    u * v + u * v + (bv t * u) * (bv t * u) + (bv t * v) * (bv t * v) <=
      u * u + v * v + (bv t * u) * (bv t * v) + (bv t * u) * (bv t * v) := by
  cases t with
  | false =>
    show u * v + u * v + (0 * u) * (0 * u) + (0 * v) * (0 * v) <= u * u + v * v + (0 * u) * (0 * v) + (0 * u) * (0 * v)
    have e1 : u * v + u * v + (0 * u) * (0 * u) + (0 * v) * (0 * v) = u * v + u * v := by lib_nat
    have e2 : u * u + v * v + (0 * u) * (0 * v) + (0 * u) * (0 * v) = u * u + v * v := by lib_nat
    rw [e1, e2]
    exact Found.Owf23.amgm u v
  | true =>
    show u * v + u * v + (1 * u) * (1 * u) + (1 * v) * (1 * v) <= u * u + v * v + (1 * u) * (1 * v) + (1 * u) * (1 * v)
    exact Nat.le_of_eq (by lib_nat)

/-- Cauchy--Schwarz restricted to a test. -/
theorem cs_sub {α : Type} (T : α -> Bool) (a b : α -> Nat) (l : List α) :
    sG (fun x => bv (T x) * a x) l * sG (fun x => bv (T x) * a x) l +
        sG (fun x => bv (T x) * b x) l * sG (fun x => bv (T x) * b x) l +
        2 * l.length * sG (fun x => a x * b x) l <=
      l.length * sG (fun x => a x * a x) l + l.length * sG (fun x => b x * b x) l +
        2 * sG (fun x => bv (T x) * a x) l * sG (fun x => bv (T x) * b x) l := by
  have c := cs2 (fun x => bv (T x) * a x) (fun x => bv (T x) * b x) l
  have pw := sG_le_mem
    (fun x => a x * b x + a x * b x + (bv (T x) * a x) * (bv (T x) * a x) + (bv (T x) * b x) * (bv (T x) * b x))
    (fun x => a x * a x + b x * b x + (bv (T x) * a x) * (bv (T x) * b x) + (bv (T x) * a x) * (bv (T x) * b x)) l
    (fun x _ => pt (T x) (a x) (b x))
  rw [sG_add, sG_add, sG_add, sG_add, sG_add, sG_add] at pw
  generalize sG (fun x => bv (T x) * a x) l = XA at c pw ⊢
  generalize sG (fun x => bv (T x) * b x) l = XB at c pw ⊢
  generalize sG (fun x => a x * b x) l = P at c pw ⊢
  generalize sG (fun x => a x * a x) l = Qa at c pw ⊢
  generalize sG (fun x => b x * b x) l = Qb at c pw ⊢
  generalize sG (fun x => bv (T x) * a x * (bv (T x) * a x)) l = q1 at c pw ⊢
  generalize sG (fun x => bv (T x) * b x * (bv (T x) * b x)) l = q2 at c pw ⊢
  generalize sG (fun x => bv (T x) * a x * (bv (T x) * b x)) l = p at c pw ⊢
  generalize l.length = L at c pw ⊢
  have t := Nat.add_le_add c (Nat.mul_le_mul_left L pw)
  have e1 : XA * XA + XB * XB + 2 * L * p + L * (P + P + q1 + q2) =
      (XA * XA + XB * XB + 2 * L * P) + (L * q1 + L * q2 + 2 * L * p) := by lib_nat
  have e2 : L * q1 + L * q2 + 2 * XA * XB + L * (Qa + Qb + p + p) =
      (L * Qa + L * Qb + 2 * XA * XB) + (L * q1 + L * q2 + 2 * L * p) := by lib_nat
  rw [e1, e2] at t
  exact Found.Pnp215.add_cancel_r _ _ _ t

def row (s : List Bool) : List (List Bool) -> List (List Bool × List Bool)
  | [] => []
  | y :: B => (s, y) :: row s B

def prs (B : List (List Bool)) : List (List Bool) -> List (List Bool × List Bool)
  | [] => []
  | s :: A => row s B ++ prs B A

theorem sG_row (f : List Bool × List Bool -> Nat) (s : List Bool) : forall B : List (List Bool),
    sG f (row s B) = sumL (fun y => f (s, y)) B
  | [] => rfl
  | y :: B => by
    show f (s, y) + sG f (row s B) = sumL (fun y => f (s, y)) B + f (s, y)
    rw [sG_row f s B, Nat.add_comm]

theorem sG_prs (f : List Bool × List Bool -> Nat) (B : List (List Bool)) : forall A : List (List Bool),
    sG f (prs B A) = sumL (fun s => sumL (fun y => f (s, y)) B) A
  | [] => rfl
  | s :: A => by
    show sG f (row s B ++ prs B A) = sumL (fun s => sumL (fun y => f (s, y)) B) A + sumL (fun y => f (s, y)) B
    rw [sG_app, sG_row, sG_prs f B A, Nat.add_comm]

theorem sum_all (k c : Nat) : sumL (fun _ => c) (allBits k) = pow2 k * c := by
  rw [sumL_const_eq, Found.Owf6.count_const]
  show 1 * pow2 k * c = pow2 k * c
  rw [Nat.one_mul]

/-- The leftover hash lemma (linear hash family, sources with collision count C). -/
theorem lhl (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) +
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) *
        sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) *
          sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) +
        pow2 (m * n) * pow2 m *
          (sumL (fun x => count (fun x' => beqL x' x) S) S * pow2 (m * n) * pow2 m * pow2 m) := by
  have c0 := cs_sub (fun p => T p.1 p.2) (fun p => N m S p.1 p.2 * pow2 m) (fun _ => count (fun _ => true) S)
    (prs (allBits m) (allBits (m * n)))
  have eA : sG (fun x => bv (T x.1 x.2) * (N m S x.1 x.2 * pow2 m)) (prs (allBits m) (allBits (m * n))) =
      sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) :=
    sG_prs _ _ _
  have eB : sG (fun x => bv (T x.1 x.2) * count (fun _ => true) S) (prs (allBits m) (allBits (m * n))) =
      sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) :=
    sG_prs _ _ _
  have hL : (prs (allBits m) (allBits (m * n))).length = pow2 (m * n) * pow2 m := by
    have e := sG_const 1 (prs (allBits m) (allBits (m * n)))
    rw [Nat.mul_one, sG_prs] at e
    rw [← e]
    rw [sumL_congr _ (fun _ => pow2 m * 1) (fun s => sum_all m 1), sum_all, Nat.mul_one]
  have hP : sG (fun x => N m S x.1 x.2 * pow2 m * count (fun _ => true) S) (prs (allBits m) (allBits (m * n))) =
      pow2 (m * n) * (count (fun _ => true) S * pow2 m * count (fun _ => true) S) := by
    rw [sG_prs]
    rw [sumL_congr_mem _ (fun _ => count (fun _ => true) S * pow2 m * count (fun _ => true) S) _ (fun s hs => by
      show sumL (fun y => N m S s y * pow2 m * count (fun _ => true) S) (allBits m) = _
      rw [sumL_mulR, sumL_mulR, row_sum m n S hS s (allBits_len _ s hs)])]
    exact sum_all _ _
  have hQa : sG (fun x => N m S x.1 x.2 * pow2 m * (N m S x.1 x.2 * pow2 m)) (prs (allBits m) (allBits (m * n))) =
      sumL (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m)) (allBits (m * n)) * pow2 m * pow2 m := by
    rw [sG_prs]
    rw [sumL_congr _ (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m) * pow2 m * pow2 m) (fun s => by
      show sumL (fun y => N m S s y * pow2 m * (N m S s y * pow2 m)) (allBits m) = _
      rw [sumL_congr _ (fun y => N m S s y * N m S s y * pow2 m * pow2 m) (fun y => by
        generalize N m S s y = u
        generalize pow2 m = M
        lib_nat), sumL_mulR, sumL_mulR])]
    rw [sumL_mulR, sumL_mulR]
  have hQb : sG (fun _ => count (fun _ => true) S * count (fun _ => true) S) (prs (allBits m) (allBits (m * n))) =
      (prs (allBits m) (allBits (m * n))).length * (count (fun _ => true) S * count (fun _ => true) S) :=
    sG_const _ _
  rw [eA, eB, hP, hQa, hQb, hL] at c0
  have coll := coll_bound m n S hS
  generalize sumL (fun s => sumL (fun y => bv (T s y) * (N m S s y * pow2 m)) (allBits m)) (allBits (m * n)) = A at c0 ⊢
  generalize sumL (fun s => sumL (fun y => bv (T s y) * count (fun _ => true) S) (allBits m)) (allBits (m * n)) = B at c0 ⊢
  generalize sumL (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m)) (allBits (m * n)) = Z at c0 coll
  generalize sumL (fun x => count (fun x' => beqL x' x) S) S = C at coll ⊢
  generalize count (fun _ => true) S = K at c0 coll
  generalize pow2 (m * n) = H at c0 coll ⊢
  generalize pow2 m = M at c0 coll ⊢
  have t1 : H * M * (Z * M * M) <= H * M * M * (C * (H * M) + K * (K * H)) := by
    have e : H * M * (Z * M * M) = H * M * M * (Z * M) := by lib_nat
    rw [e]
    exact Nat.mul_le_mul_left _ coll
  have t2 := Nat.le_trans c0 (Nat.add_le_add_right (Nat.add_le_add_right t1 _) _)
  have e2 : H * M * M * (C * (H * M) + K * (K * H)) + H * M * (H * M * (K * K)) + 2 * A * B =
      (2 * A * B + H * M * (C * H * M * M)) + 2 * (H * M) * (H * (K * M * K)) := by lib_nat
  rw [e2] at t2
  exact Found.Pnp215.add_cancel_r _ _ _ t2

end Found.Owf34

#print axioms Found.Owf34.pt
#print axioms Found.Owf34.cs_sub
#print axioms Found.Owf34.sG_prs
#print axioms Found.Owf34.lhl
