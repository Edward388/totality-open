/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 365. found/Owf365 -- the hashed function is hard to invert on a layer (T332,
  Liu--Pass forward for general one-way functions, C2d 4).

  For F(s, x) = s ++ f x ++ h_s(x) with m(n) hash bits and the layer j(n) of f with
  m + 2e <= j (Owf364), an inverter A that is asked F(s, x) and must return some x' with
  f x' = f x succeeds on the pairs (s, x) with x in the layer at most a share
      2 (2^-e + 1/(e_A(n) + 2))
  of all pairs: replace the hash value by a uniform v (Owf364.layer_lhl), and then A with
  (s, v) in its advice is an inverter of f (Owf156.InvLawU).
    * okY, okY_inv: success = the answer is a preimage of y;
    * usum: the sum over x of the uniform-v counts of one test;
    * lay_fin: the arithmetic;
    * lay_strong.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf364
import found.Owf156

namespace Found.Owf365

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf156 (InvLawU)
open Found.Owf363 (Ux)
open Found.Owf364 (ql)

def okY (f : List Bool -> List Bool) (y : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some x' => beqL (f x') y

theorem okY_inv (f : List Bool -> List Bool) (x : List Bool) (o : Option (List Bool)) :
    okY f (f x) o = invOut f x o := by
  cases o <;> rfl

theorem bq_le (b : Bool) (u : Nat) : bv b * u <= u := by
  cases b with
  | false => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul u)) (Nat.zero_le u)
  | true => exact Nat.le_of_eq (Nat.one_mul u)

theorem usum (f : List Bool -> List Bool) (m n : Nat) (T : List Bool -> List Bool -> List Bool -> Bool) (P B : Nat)
    (h : forall s z, count (fun x => T s (f x) z) (allBits n) * P <= B) :
    sumL (fun x => Ux f m n T x) (allBits n) * P <= pow2 (m * n) * pow2 m * B := by
  have e1 : sumL (fun x => Ux f m n T x) (allBits n) =
      sumL (fun s => sumL (fun z => count (fun x => T s (f x) z) (allBits n)) (allBits m)) (allBits (m * n)) := by
    unfold Ux
    rw [sumL_swap (fun x s => sumL (fun z => bv (T s (f x) z)) (allBits m))]
    refine sumL_congr _ _ (fun s => ?_) _
    rw [sumL_swap (fun x z => bv (T s (f x) z))]
    exact sumL_congr _ _ (fun z => sumL_bv _ _) _
  rw [e1, <- sumL_mulR]
  refine Nat.le_trans (sumL_mono _ (fun _ => pow2 m * B) _ (fun s _ => ?_)) ?_
  · rw [<- sumL_mulR]
    refine Nat.le_trans (sumL_mono _ (fun _ => B) _ (fun z _ => h s z)) (Nat.le_of_eq ?_)
    rw [Found.Owf34.sum_all]
  · rw [Found.Owf34.sum_all, Found.Owf10.mul_assoc']
    exact Nat.le_refl _

theorem lay_fin (L M E H N2 SU SQ P : Nat) (hM : 1 <= M) (hSQ : SQ <= SU * E + N2 * (H * M))
    (hL : L * M * E <= 2 * SQ) (hU : SU * P <= H * M * N2) :
    L * (E * P) <= 2 * (H * N2) * (E + P) := by
  have t1 : L * M * E * P <= 2 * (SU * P * E + N2 * (H * M) * P) := by
    refine Nat.le_trans (Nat.mul_le_mul_right P (Nat.le_trans hL (Nat.mul_le_mul_left 2 hSQ))) (Nat.le_of_eq ?_)
    lib_nat
  have t2 : 2 * (SU * P * E + N2 * (H * M) * P) <= 2 * (H * M * N2 * E + N2 * (H * M) * P) :=
    Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right E hU) _)
  have t3 : M * (L * (E * P)) <= M * (2 * (H * N2) * (E + P)) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.le_trans t1 t2) (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  exact Nat.le_of_mul_le_mul_left t3 hM

theorem lay_strong (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c : PE) (hLc : forall n, Lf n <= pe c n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c)
    (m j e : Nat -> Nat) (hj : forall n, m n + 2 * e n <= j n) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
      sumL (fun x => sumL (fun s => bv (okY f (f x) (M.run A (pe eA n) (encA adv (s ++ (f x ++ rT (m n) x s))))))
          (allBits (m n * n)) * bv (ql f n (j n) (f x))) (allBits n) * (pow2 (e n) * (pe eA n + 2)) <=
        2 * (pow2 (m n * n) * pow2 n) * (pow2 (e n) + (pe eA n + 2)) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP eA
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn adv => ?_)
        let T : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y z => okY f y (M.run A (pe eA n) (encA adv (s ++ (y ++ z))))
        have hL := Found.Owf364.layer_lhl f (m n) n (e n) T (j n) (hj n)
        have hP : forall s z, count (fun x => T s (f x) z) (allBits n) * (pe eA n + 2) <= pow2 n := by
          intro s z
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_left (pe eA n) (pe eP n)))))
            (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_eq ?_)) (hn0 n hn (encSVn n s z adv)))
          refine Found.Owf3.count_ext_len n _ _ (fun x hx => ?_)
          show okY f (f x) (M.run A (pe eA n) (encA adv (s ++ (f x ++ z)))) = _
          rw [<- hA' e' hmono n s z adv (f x) (by rw [hlf n x hx]; exact hLc n), okY_inv]
        have hU := usum f (m n) n T (pe eA n + 2) (pow2 n) hP
        have hSQ : sumL (fun x => bv (ql f n (j n) (f x)) * (Ux f (m n) n T x * pow2 (e n) + pow2 (m n * n) * pow2 (m n)))
            (allBits n) <= sumL (fun x => Ux f (m n) n T x) (allBits n) * pow2 (e n) + pow2 n * (pow2 (m n * n) * pow2 (m n)) := by
          refine Nat.le_trans (sumL_mono _ (fun x => Ux f (m n) n T x * pow2 (e n) + pow2 (m n * n) * pow2 (m n)) _
            (fun x _ => bq_le _ _)) (Nat.le_of_eq ?_)
          rw [sumL_add, sumL_mulR, Found.Owf34.sum_all]
        exact lay_fin _ (pow2 (m n)) _ _ _ _ _ _ (Found.Owf1.pow2_pos _) hSQ hL hU

end Found.Owf365

#print axioms Found.Owf365.okY_inv
#print axioms Found.Owf365.bq_le
#print axioms Found.Owf365.usum
#print axioms Found.Owf365.lay_fin
#print axioms Found.Owf365.lay_strong
