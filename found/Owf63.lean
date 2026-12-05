/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 63. found/Owf63 -- functions with a hard-core bit and small collision count give
  generators (hashing form): the injective generator of piece 43 with the flat source replaced by
  a collision bound coll(F(U_n)) * 2 <= 3 * 2^n (the bound of piece 62 for regular f).

    * npow_mul, npow_le, npow2: powers;
    * H_ideal_c: the ideal hybrid count as a bucket sum (no injectivity needed);
    * src_coll: t+1 ideal blocks have collision count with coll * 2^(t+1) <= 3^(t+1) * K;
    * reg_gen: with E = e(n) + 2, K = 2^((2n+1)(t+1)), M = 2^m, Hs = 2^(m Ls) and
        2^m 2^(2 ee) 3^(t+1) <= 2^(t+1) K,
      the same inequality as Owf43.inj_gen:
        Pr[D(G)] <= Pr[D(U)] + 2^(-ee) + (t+1)/E.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf62

namespace Found.Owf63

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf33 (N)
open Found.Owf36 (img size_img len_img)
open Found.Owf37 (pad len_pad)
open Found.Owf39 (H sw len_sw sum_le)
open Found.Owf40 (realB idealB CopyLaw copy_dist)
open Found.Owf41 (H_congr ideal_eq len_sw_el)
open Found.Owf42 (bucket)
open Found.Owf43 (H_ext H_zero HashLaw final_ar)
open Found.Owf52 (coll coll_sw)
open Found.Owf61 (lhl_lin_c coll_pad)

theorem npow_mul (a b : Nat) : forall j, Nat.pow (a * b) j = Nat.pow a j * Nat.pow b j
  | 0 => rfl
  | j + 1 => by
    show Nat.pow (a * b) j * (a * b) = Nat.pow a j * a * (Nat.pow b j * b)
    rw [npow_mul a b j]
    generalize Nat.pow a j = A
    generalize Nat.pow b j = B
    lib_nat

theorem npow_le (a b : Nat) (h : a <= b) : forall j, Nat.pow a j <= Nat.pow b j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.mul_le_mul (npow_le a b h j) h

theorem npow2 : forall j, Nat.pow 2 j = pow2 j
  | 0 => rfl
  | j + 1 => by
    show Nat.pow 2 j * 2 = pow2 j + pow2 j
    rw [npow2 j]
    generalize pow2 j = P
    lib_nat

/-- The ideal hybrid count is a bucket sum of the ideal source. -/
theorem H_ideal_c (F : List Bool -> List Bool) (n L t m : Nat)
    (hlf : forall x, x.length = n -> (F x).length = L) (T : List Bool -> Bool) (s : List Bool)
    (hs : s.length = m * ((t + 1) * (L + (n + 1)))) :
    H (fun w => T (rT m w s)) (realB F n) (idealB F n) 0 (t + 1) =
      sumL (fun y => bv (T y) * N m (sw (img (pad F n) (allBits (n + (n + 1)))) (t + 1)) s y) (allBits m) := by
  rw [H_congr _ _ _ _ (fun h => ideal_eq F n h), H_zero]
  have hl := len_img (pad F n) (n + (n + 1)) (L + (n + 1)) (len_pad F n (n + 1) L hlf)
  exact bucket m _ _ (len_sw_el _ _ hl (t + 1)) s hs T

/-- The collision count of t+1 ideal blocks. -/
theorem src_coll (F : List Bool -> List Bool) (n L t : Nat)
    (hlf : forall x, x.length = n -> (F x).length = L) (hc : coll (img F (allBits n)) * 2 <= 3 * pow2 n) :
    coll (sw (img (pad F n) (allBits (n + (n + 1)))) (t + 1)) * pow2 (t + 1) <=
      Nat.pow 3 (t + 1) * Nat.pow (pow2 (n + (n + 1))) (t + 1) := by
  have hl := len_img (pad F n) (n + (n + 1)) (L + (n + 1)) (len_pad F n (n + 1) L hlf)
  rw [coll_sw _ _ hl, coll_pad F n (n + 1) L hlf, ← npow2 (t + 1), ← npow_mul, ← npow_mul]
  refine npow_le _ _ ?_ (t + 1)
  rw [Found.Owf5.pow2_add n (n + 1)]
  have h2 := Nat.mul_le_mul_right (pow2 (n + 1)) hc
  generalize coll (img F (allBits n)) = C at h2 ⊢
  generalize pow2 (n + 1) = Q at h2 ⊢
  generalize pow2 n = Z at h2 ⊢
  have e1 : C * Q * 2 = C * 2 * Q := by lib_nat
  have e2 : 3 * (Z * Q) = 3 * Z * Q := by lib_nat
  rw [e1, e2]
  exact h2

/-- Hard-core bit and small collision count give a hashing generator. -/
theorem reg_gen (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hcol : forall n, coll (img f (allBits n)) * 2 <= 3 * pow2 n)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m ee : Nat),
      pow2 m * pow2 (2 * ee) * Nat.pow 3 (t + 1) <= pow2 (t + 1) * Nat.pow (pow2 (n + (n + 1))) (t + 1) ->
      sumL (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) (t + 1) 0)
          (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 m * pow2 ee <=
        Nat.pow (pow2 (n + (n + 1))) (t + 1) *
            sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits m))
              (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 ee +
          pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * pow2 m * Nat.pow (pow2 (n + (n + 1))) (t + 1) * (pe e n + 2) +
          pow2 (m * ((t + 1) * (Lf n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n))) *
            pow2 m * pow2 ee := by
  cases hhl D b with
  | intro D2 h2 =>
    cases h2 with
    | intro b2 h2 =>
      cases copy_dist M encA f encPQ hc hl hcl D2 b2 e with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn a t m ee hK => ?_)
        let Ls := (t + 1) * (Lf n + (n + 1))
        let src := sw (img (pad f n) (allBits (n + (n + 1)))) (t + 1)
        let T : List Bool -> List Bool -> Bool := fun s y => acc M D (pe b n) (encA a (s ++ y))
        have hl1 := len_img (pad f n) (n + (n + 1)) (Lf n + (n + 1)) (len_pad f n (n + 1) (Lf n) (hlf n))
        have hlen := len_sw_el _ _ hl1 (t + 1)
        have hsz : count (fun _ => true) src = Nat.pow (pow2 (n + (n + 1))) (t + 1) := by
          show count (fun _ => true) (sw (img (pad f n) (allBits (n + (n + 1)))) (t + 1)) = _
          rw [len_sw, size_img]
        -- step 1: per seed, the copy hybrid
        have h1 := sum_le
          (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) (t + 1) 0)
          (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) 0 (t + 1))
          (pe e n + 2) (pe e n + 2)
          ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)))
          (fun s => by
            have c := hn0 n hn (encS m s a) t
            rw [H_ext _ (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (fun w => h2 n m s a w),
              H_ext _ (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (fun w => h2 n m s a w)] at c
            exact c)
          (allBits (m * Ls))
        have ec : count (fun _ => true) (allBits (m * Ls)) = pow2 (m * Ls) := by
          rw [Found.Owf6.count_const]
          exact Nat.one_mul _
        rw [ec] at h1
        -- step 2: the ideal side is a bucket sum
        have eI : sumL (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) 0 (t + 1))
              (allBits (m * Ls)) =
            sumL (fun s => sumL (fun y => bv (T s y) * N m src s y) (allBits m)) (allBits (m * Ls)) :=
          sumL_congr_mem _ _ _ (fun s hs => H_ideal_c f n (Lf n) t m (hlf n) (fun y => T s y) s (allBits_len _ s hs))
        rw [eI] at h1
        -- step 3: the leftover hash lemma in collision form
        have hC : pow2 m * pow2 (2 * ee) * coll src <= count (fun _ => true) src * count (fun _ => true) src := by
          rw [hsz]
          have hs := src_coll f n (Lf n) t (hlf n) (hcol n)
          apply Found.Owf10.mul_cancel_le (pow2 (t + 1)) _ _ (Found.Owf1.pow2_pos (t + 1))
          have t1 := Nat.mul_le_mul_left (pow2 m * pow2 (2 * ee)) hs
          have t2 := Nat.mul_le_mul_right (Nat.pow (pow2 (n + (n + 1))) (t + 1)) hK
          generalize coll src = C at t1 ⊢
          generalize Nat.pow (pow2 (n + (n + 1))) (t + 1) = K at t1 t2 ⊢
          generalize Nat.pow 3 (t + 1) = Th at t1 t2
          generalize pow2 (t + 1) = P at t1 t2 ⊢
          generalize pow2 m * pow2 (2 * ee) = Q at t1 t2 ⊢
          have e1 : Q * (C * P) = P * (Q * C) := by lib_nat
          have e2 : Q * (Th * K) = Q * Th * K := by lib_nat
          have e3 : P * K * K = P * (K * K) := by lib_nat
          rw [e1, e2] at t1
          rw [e3] at t2
          exact Nat.le_trans t1 t2
        have h3 := lhl_lin_c m Ls ee src hlen hC T
        rw [hsz] at h3
        have eA : sumL (fun s => sumL (fun y => bv (T s y) * (N m src s y * pow2 m)) (allBits m)) (allBits (m * Ls)) =
            sumL (fun s => sumL (fun y => bv (T s y) * N m src s y) (allBits m)) (allBits (m * Ls)) * pow2 m := by
          rw [← sumL_mulR]
          refine sumL_congr _ _ (fun s => ?_) _
          rw [← sumL_mulR]
          exact sumL_congr _ _ (fun y => (Found.Owf10.mul_assoc' _ _ _).symm) _
        have eB : sumL (fun s => sumL (fun y => bv (T s y) * Nat.pow (pow2 (n + (n + 1))) (t + 1)) (allBits m)) (allBits (m * Ls)) =
            sumL (fun s => sumL (fun y => bv (T s y)) (allBits m)) (allBits (m * Ls)) * Nat.pow (pow2 (n + (n + 1))) (t + 1) := by
          rw [← sumL_mulR]
          exact sumL_congr _ _ (fun s => (sumL_mulR _ _ _)) _
        rw [eA, eB] at h3
        exact final_ar _ _ _ _ _ _ _ _ _ _ h1 h3 rfl

end Found.Owf63

#print axioms Found.Owf63.npow_mul
#print axioms Found.Owf63.npow_le
#print axioms Found.Owf63.npow2
#print axioms Found.Owf63.H_ideal_c
#print axioms Found.Owf63.src_coll
#print axioms Found.Owf63.reg_gen
