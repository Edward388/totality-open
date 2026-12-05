/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 108. found/Owf108 -- the generator inequality: steps A (piece 105), C (piece 107) and
  B (piece 106) chained.  For the generator
      (s1, s2, W) |-> (s1 ++ rT m1 (Gt RBu W) s1) ++ (s2 ++ rT m2 W s2)
  on t + 1 real blocks, every advice distinguisher D satisfies, for all large n,
      Q0 * 2^(t+1) * 2^m1 * 2^m2 * E * 2^ee * 2^ee
        <= Q3 * 2^B1 * E * 2^ee * 2^ee + cB * E * 2^ee + g * 2^m1 * 2^ee * 2^ee
           + cA * 2^(t+1) * E * 2^m1 * 2^ee,
  where Q0 counts accepted generator seeds, Q3 counts accepted uniform strings
  (s1, y1, q), B1 = bl (n + (n + 1)) (t + 1) = B0 + (t + 1), cA and cB are the window and hash
  error terms of steps A and B and g the summed computational gap of step C.
    * comb: the arithmetic of the chain;
    * sum_lin0, regroup: summing step C and reordering the step A sums;
    * gen_bound: the inequality.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf107

namespace Found.Owf108

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL len_allBits)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf21 (sumL_split)
open Found.Owf28 (PredLaw)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf83 (bl)
open Found.Owf87 (HardOn)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu PBu)
open Found.Owf101 (pwin)
open Found.Owf102 (rwin)
open Found.Owf105 (stepA)
open Found.Owf106 (stepB)
open Found.Owf107 (stepC)

theorem comb2 (Q0 Q1 Q2 Q3 M2 E2 T E M1 cA g cB Bp : Nat)
    (hA : Q0 * M2 * E2 <= Q1 * E2 + cA)
    (hC : T * Q1 * E <= Q2 * E + g)
    (hB : Q2 * M1 * E2 <= Q3 * Bp * E2 + cB) :
    Q0 * T * M1 * M2 * E * E2 * E2 <= Q3 * Bp * E * E2 * E2 + cB * E * E2 + g * M1 * E2 * E2 + cA * T * E * M1 * E2 := by
  have a1 := Nat.mul_le_mul_right (T * E * M1 * E2) hA
  have a2 := Nat.mul_le_mul_right (M1 * E2 * E2) hC
  have a3 := Nat.mul_le_mul_right (E * E2) hB
  have e1 : Q0 * T * M1 * M2 * E * E2 * E2 = Q0 * M2 * E2 * (T * E * M1 * E2) := by lib_nat
  have e2 : (Q1 * E2 + cA) * (T * E * M1 * E2) = T * Q1 * E * (M1 * E2 * E2) + cA * T * E * M1 * E2 := by lib_nat
  have e3 : (Q2 * E + g) * (M1 * E2 * E2) = Q2 * M1 * E2 * (E * E2) + g * M1 * E2 * E2 := by lib_nat
  have e4 : (Q3 * Bp * E2 + cB) * (E * E2) = Q3 * Bp * E * E2 * E2 + cB * E * E2 := by lib_nat
  rw [e1]
  refine Nat.le_trans a1 ?_
  rw [e2]
  refine Nat.le_trans (Nat.add_le_add_right a2 _) ?_
  rw [e3]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right a3 _) _) ?_
  rw [e4]
  exact Nat.le_refl _

theorem comb (Q0 Q1 Q2 Q3 M2 E2 T E M1 cA1 cA2 g cB1 cB2 Bp : Nat)
    (hA : Q0 * M2 * E2 <= Q1 * E2 + cA1 + cA2)
    (hC : T * Q1 * E <= Q2 * E + g)
    (hB : Q2 * M1 * E2 <= Q3 * Bp * E2 + cB1 + cB2) :
    Q0 * T * M1 * M2 * E * E2 * E2 <=
      Q3 * Bp * E * E2 * E2 + (cB1 + cB2) * E * E2 + g * M1 * E2 * E2 + (cA1 + cA2) * T * E * M1 * E2 := by
  rw [Nat.add_assoc] at hA hB
  exact comb2 Q0 Q1 Q2 Q3 M2 E2 T E M1 (cA1 + cA2) g (cB1 + cB2) Bp hA hC hB

theorem sum_lin0 (a b : List Bool -> Nat) (P E g : Nat) (h : forall x, P * a x * E <= b x * E + g) :
    forall A : List (List Bool), P * sumL a A * E <= sumL b A * E + count (fun _ => true) A * g
  | [] => by
    show P * 0 * E <= 0 * E + 0 * g
    have e : P * 0 * E = 0 := by lib_nat
    rw [e]
    exact Nat.zero_le _
  | x :: A => by
    show P * (sumL a A + a x) * E <= (sumL b A + b x) * E + (count (fun _ => true) A + 1) * g
    have ih := sum_lin0 a b P E g h A
    have hx := h x
    revert ih hx
    generalize sumL a A = SA
    generalize sumL b A = SB
    generalize count (fun _ => true) A = cA
    generalize a x = ax
    generalize b x = bx
    intro ih hx
    have e1 : P * (SA + ax) * E = P * SA * E + P * ax * E := by lib_nat
    have e2 : (SB + bx) * E + (cA + 1) * g = (SB * E + cA * g) + (bx * E + g) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add ih hx

theorem regroup (phi : List Bool -> List Bool -> List Bool -> Bool) (A B : List (List Bool)) (a b : Nat) :
    sumL (fun s1 => sumL (fun W => sumL (fun s2 => sumL (fun z => bv (phi s1 W (s2 ++ z))) (allBits b))
        (allBits a)) B) A =
      sumL (fun q => sumL (fun s1 => sumL (fun W => bv (phi s1 W q)) B) A) (allBits (a + b)) := by
  have e1 : sumL (fun s1 => sumL (fun W => sumL (fun s2 => sumL (fun z => bv (phi s1 W (s2 ++ z))) (allBits b))
        (allBits a)) B) A =
      sumL (fun s1 => sumL (fun W => sumL (fun q => bv (phi s1 W q)) (allBits (a + b))) B) A :=
    sumL_congr _ _ (fun s1 => sumL_congr _ _ (fun W => (sumL_split b a (fun q => bv (phi s1 W q))).symm) B) A
  rw [e1]
  have e2 : sumL (fun s1 => sumL (fun W => sumL (fun q => bv (phi s1 W q)) (allBits (a + b))) B) A =
      sumL (fun s1 => sumL (fun q => sumL (fun W => bv (phi s1 W q)) B) (allBits (a + b))) A :=
    sumL_congr _ _ (fun s1 => sumL_swap (fun W q => bv (phi s1 W q)) (allBits (a + b)) B) A
  rw [e2]
  exact sumL_swap (fun s1 q => sumL (fun W => bv (phi s1 W q)) B) (allBits (a + b)) A

/-- The generator inequality. -/
theorem gen_bound (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (LF : Nat -> Nat) (hF : forall n w, w.length = n -> (F w).length = LF n)
    (sg : Nat -> List Bool -> Bool)
    (huniq : forall n w w', w.length = n -> w'.length = n -> sg n w = true -> F w' = F w -> w' = w)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardOn M encA F sg) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 ee R T S T' Lam : Nat),
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      pow2 m2 * pow2 (2 * ee) <= pow2 Lam ->
      sumL (fun s1 => sumL (fun W => sumL (fun s => bv (acc M D (pe b n) (encA a
          ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ (s ++ rT m2 W s)))))
          (allBits (m2 * bl (n + n) (t + 1)))) (allBits (bl (n + n) (t + 1))))
          (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) *
          pow2 (t + 1) * pow2 m1 * pow2 m2 * (pe e n + 2) * pow2 ee * pow2 ee <=
        sumL (fun q => sumL (fun s1 => sumL (fun y => bv (acc M D (pe b n) (encA a ((s1 ++ y) ++ q))))
            (allBits m1)) (allBits (m1 * ((t + 1) * (LF n + (n + 1)))))) (allBits (m2 * bl (n + n) (t + 1) + m2)) *
            pow2 (bl (n + (n + 1)) (t + 1)) * (pe e n + 2) * pow2 ee * pow2 ee +
          (pow2 (m2 * bl (n + n) (t + 1) + m2) *
              (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 (bl (n + (n + 1)) (t + 1))) +
            pow2 (m2 * bl (n + n) (t + 1) + m2) *
              (count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) *
                pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 * pow2 ee)) * (pe e n + 2) * pow2 ee +
          pow2 (m2 * bl (n + n) (t + 1) + m2) * (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)))) *
            pow2 m1 * pow2 ee * pow2 ee +
          (pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              (pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (bl (n + n) (t + 1))) +
            pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) *
              (count (fun W => !(rwin (RBu F n) (n + n) R Lam (t + 1) W)) (allBits (bl (n + n) (t + 1))) *
                pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 ee)) *
            pow2 (t + 1) * (pe e n + 2) * pow2 m1 * pow2 ee := by
  cases stepC M encA F sg encPQ encS hc hl hcl hhl D b e with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn a t m1 m2 ee R T S T' Lam hR hT hbig hm => ?_)
    have hG : forall u, u.length = n + n -> (RBu F n u).length = LF n + (n + 1) := by
      intro u hu
      unfold RBu Found.Owf93.RB
      rw [len_app, len_app, hF n _ (len_tk n n u hu), len_dp n n u hu]
      rfl
    -- step A
    have hA := stepA (RBu F n) (n + n) (LF n + (n + 1)) hG R Lam (t + 1) m2 ee hR hm
      (m1 * ((t + 1) * (LF n + (n + 1))))
      (fun s1 y s2 z => acc M D (pe b n) (encA a ((s1 ++ rT m1 y s1) ++ (s2 ++ z))))
    rw [regroup (fun s1 W q => acc M D (pe b n) (encA a ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ q)))
      (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) (allBits (bl (n + n) (t + 1))) (m2 * bl (n + n) (t + 1)) m2]
      at hA
    -- step C, summed over q and s1
    have hC1 : forall q : List Bool,
        pow2 (t + 1) * sumL (fun s1 => sumL (fun W => bv (acc M D (pe b n) (encA a
            ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ q)))) (allBits (bl (n + n) (t + 1))))
            (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) * (pe e n + 2) <=
          sumL (fun s1 => sumL (fun W => bv (acc M D (pe b n) (encA a
            ((s1 ++ rT m1 (Gt (PBu F (sg n) n) (n + (n + 1)) (t + 1) W) s1) ++ q)))) (allBits (bl (n + (n + 1)) (t + 1))))
            (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) * (pe e n + 2) +
          count (fun _ => true) (allBits (m1 * ((t + 1) * (LF n + (n + 1))))) *
            ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n))) := by
      intro q
      exact sum_lin0 _ _ _ _ _ (fun s1 => hn0 n hn a t m1 s1 q) _
    have hC := sum_lin0 _ _ _ _ _ hC1 (allBits (m2 * bl (n + n) (t + 1) + m2))
    rw [len_allBits, len_allBits] at hC
    -- step B
    have hB := stepB F n (LF n) (hF n) (sg n) (huniq n) m1 ee R T S T' (t + 1) hR hT hbig
      (allBits (m2 * bl (n + n) (t + 1) + m2)) (fun q s1 y => acc M D (pe b n) (encA a ((s1 ++ y) ++ q)))
    rw [Found.Owf9.sumL_mulR, len_allBits] at hB
    have hfin := comb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hC hB
    exact hfin

end Found.Owf108

#print axioms Found.Owf108.comb2
#print axioms Found.Owf108.comb
#print axioms Found.Owf108.sum_lin0
#print axioms Found.Owf108.regroup
#print axioms Found.Owf108.gen_bound
