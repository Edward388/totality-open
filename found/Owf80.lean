/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 80. found/Owf80 -- the known-layer seeded function of a strong one-way function is
  strong one-way, with no regularity assumption: for F(s, x) = s ++ f x ++ rT (kv x) x s
  (seeds of length (n+1) n, kv x = clog(pc x) + 1), every inverter A succeeds, eventually, on at
  most a 1/(e(n)+2) fraction of the pairs (s, x).

    * okV, okV_inv: the success test of an inverter of F (the output x' must have the same f value
      and the same hash on its own layer index) and its comparison with inverting f;
    * sumL_le_mul, sumN_const, sumN_le_mul: summing pointwise bounds;
    * var_fin: the arithmetic;
    * var_strong: StrongOWa f and InvLaw give the strong one-wayness of F.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf79

namespace Found.Owf80

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf27 (StrongOWa)
open Found.Owf57 (InvLaw sq_le)
open Found.Owf72 (sumN)
open Found.Owf77 (kv)
open Found.Owf79 (sumN_mono sumN_mulR var_inv)

/-- The success test of an inverter of the known-layer function. -/
def okV (f : List Bool -> List Bool) (n : Nat) (s y v : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some x' => beqL (f x') y && beqL (rT (kv f n x') x' s) v

theorem okV_inv (f : List Bool -> List Bool) (n : Nat) (s v x : List Bool) (o : Option (List Bool)) :
    bv (okV f n s (f x) v o) <= bv (invOut f x o) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some x' =>
    show bv (beqL (f x') (f x) && beqL (rT (kv f n x') x' s) v) <= bv (beqL (f x') (f x))
    cases beqL (f x') (f x) with
    | false => exact Nat.le_refl 0
    | true => cases beqL (rT (kv f n x') x' s) v with
      | false => exact Nat.zero_le _
      | true => exact Nat.le_refl 1

theorem sumL_le_mul (g : List Bool -> Nat) (E B : Nat) (A : List (List Bool)) (h : forall a, InL a A -> g a * E <= B) :
    sumL g A * E <= count (fun _ => true) A * B := by
  rw [← sumL_mulR, ← sumL_const_eq]
  exact sumL_mono _ _ _ h

theorem sumN_const (B : Nat) : forall M, sumN (fun _ => B) M = (M + 1) * B
  | 0 => (Nat.one_mul B).symm
  | M + 1 => by
    show sumN (fun _ => B) M + B = (M + 1 + 1) * B
    rw [sumN_const B M, Found.Owf3.add_mul' (M + 1) 1 B, Nat.one_mul]

theorem sumN_le_mul (F : Nat -> Nat) (E B M : Nat) (h : forall j, j <= M -> F j * E <= B) :
    sumN F M * E <= (M + 1) * B := by
  rw [← sumN_mulR, ← sumN_const]
  exact sumN_mono _ _ M h

theorem var_fin (R U P E Z H a m : Nat) (hP : 1 <= P) (h1 : R * R * P <= 6 * U * (Z * H))
    (h2 : U * E <= (m + 1) * (H * (P * Z))) (hE : 6 * (m + 1) * (a * a) <= E) : R * a <= Z * H := by
  apply sq_le
  have t1 := Nat.mul_le_mul_right E h1
  have e1 : 6 * U * (Z * H) * E = 6 * (Z * H) * (U * E) := by lib_nat
  rw [e1] at t1
  have t2 := Nat.le_trans t1 (Nat.mul_le_mul_left (6 * (Z * H)) h2)
  have e2 : 6 * (Z * H) * ((m + 1) * (H * (P * Z))) = P * (6 * (m + 1) * (Z * H * (Z * H))) := by lib_nat
  have e3 : R * R * P * E = P * (R * R * E) := by lib_nat
  rw [e2, e3] at t2
  have t3 := Found.Owf10.mul_cancel_le P _ _ hP t2
  have t4 := Nat.le_trans (Nat.mul_le_mul_left (R * R) hE) t3
  have e4 : R * R * (6 * (m + 1) * (a * a)) = 6 * (m + 1) * (R * a * (R * a)) := by lib_nat
  rw [e4] at t4
  exact Found.Owf10.mul_cancel_le (6 * (m + 1)) _ _
    (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 5)) (Nat.le_add_left 6 (6 * m))) t4

/-- The known-layer seeded function of a strong one-way function is strong one-way. -/
theorem var_strong (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
      sumL (fun s => sumL (fun x => bv (okV f n s (f x) (rT (kv f n x) x s)
          (M.run A (pe eA n) (encA adv (s ++ (f x ++ rT (kv f n x) x s)))))) (allBits n))
          (allBits ((n + 1) * n)) * (pe eA n + 2) <=
        pow2 n * pow2 ((n + 1) * n) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP (.mul (.c 6) (.mul (.add .x (.c 1)) (.mul (.add eA (.c 2)) (.add eA (.c 2)))))
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn adv => ?_)
        let ok : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y v => okV f n s y v (M.run A (pe eA n) (encA adv (s ++ (y ++ v))))
        have h1 := var_inv f n (Lf n) (hlf n) ok
        have hsv : forall s v, count (fun x => ok s (f x) v) (allBits n) * (pe e' n + 2) <= pow2 n := by
          intro s v
          refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn (encSV s v adv))
          rw [← sumL_bv, ← sumL_bv]
          refine sumL_mono _ _ _ (fun x _ => ?_)
          rw [hA' e' hmono n s v adv (f x)]
          exact okV_inv f n s v x _
        have hU : sumN (fun j => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (j + 1) v))
            (allBits (n + 1))) (allBits n)) (allBits ((n + 1) * n))) n * (pe e' n + 2) <=
            (n + 1) * (pow2 ((n + 1) * n) * (pow2 (n + 1) * pow2 n)) := by
          refine sumN_le_mul _ _ _ n (fun j _ => ?_)
          refine Nat.le_trans (sumL_le_mul _ _ (pow2 (n + 1) * pow2 n) _ (fun s _ => ?_)) ?_
          · rw [sumL_congr _ _ (fun x => (sumL_bv _ _).symm),
              sumL_swap (fun x v => bv (ok s (f x) (List.take (j + 1) v))) (allBits (n + 1)) (allBits n)]
            refine Nat.le_trans (sumL_le_mul _ _ (pow2 n) _ (fun v _ => ?_)) ?_
            · rw [sumL_bv]
              exact hsv s (List.take (j + 1) v)
            · rw [Found.Owf8.len_allBits]
              exact Nat.le_refl _
          · rw [Found.Owf8.len_allBits]
            exact Nat.le_refl _
        have hE : 6 * (n + 1) * ((pe eA n + 2) * (pe eA n + 2)) <= pe e' n + 2 := by
          show 6 * (n + 1) * ((pe eA n + 2) * (pe eA n + 2)) <=
            pe eP n + 6 * ((n + 1) * ((pe eA n + 2) * (pe eA n + 2))) + 2
          rw [Found.Owf10.mul_assoc' 6 (n + 1)]
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        exact var_fin _ _ (pow2 (n + 1)) (pe e' n + 2) (pow2 n) (pow2 ((n + 1) * n)) (pe eA n + 2) n
          (Found.Owf1.pow2_pos (n + 1)) h1 hU hE

end Found.Owf80

#print axioms Found.Owf80.okV_inv
#print axioms Found.Owf80.sumL_le_mul
#print axioms Found.Owf80.sumN_const
#print axioms Found.Owf80.sumN_le_mul
#print axioms Found.Owf80.var_fin
#print axioms Found.Owf80.var_strong
