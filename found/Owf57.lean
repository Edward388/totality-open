/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 57. found/Owf57 -- for a regular strong one-way f, the seeded function
  F(s, x) = (s, f x, h_s x) with kf(n) + 1 hash bits is strong one-way: every inverter A succeeds
  on at most a 1/(e(n) + 2) fraction of the pairs (s, x).

    * okO: the output x' of an inverter is a preimage of (y, v) under x |-> (f x, h_s x);
    * InvLaw: from A, an inverter A' for f that reads (s, v) from its advice and calls A on
      s ++ y ++ v (for every time bound above eP);
    * each (s, v) gives an inverter for f, so the uniform success U is
      bounded by StrongOWa f directly;
    * sq_le: (a b)^2 <= c^2 implies a b <= c;
    * reg_owf: StrongOWa f, regularity and InvLaw give, eventually,
        #{(s, x) : A inverts F on (s, x)} * (e(n) + 2) <= 2^n 2^((kf n + 1) n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf56

namespace Found.Owf57

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf39 (sum_le)
open Found.Owf52 (Reg)
open Found.Owf56 (reg_inv)

def okO (f : List Bool -> List Bool) (k : Nat) (s y v : List Bool) : Option (List Bool) -> Bool
  | none => false
  | some x' => beqL (f x') y && beqL (rT k x' s) v

def InvLaw (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun A' : M.Prog => Exists fun eP : PE =>
    forall e' : PE, (forall n, pe eP n <= pe e' n) -> forall (n : Nat) (s v adv y : List Bool),
      M.run A' (pe e' n) (encA (encSV s v adv) y) = M.run A (pe b n) (encA adv (s ++ (y ++ v)))

theorem ok_inv (f : List Bool -> List Bool) (k : Nat) (s v x : List Bool) (o : Option (List Bool)) :
    bv (okO f k s (f x) v o) <= bv (invOut f x o) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some x' =>
    show bv (beqL (f x') (f x) && beqL (rT k x' s) v) <= bv (beqL (f x') (f x))
    cases beqL (f x') (f x) with
    | false => exact Nat.le_refl 0
    | true => cases beqL (rT k x' s) v with
      | false => exact Nat.zero_le _
      | true => exact Nat.le_refl 1

theorem sq_le (a c : Nat) (h : a * a <= c * c) : a <= c := by
  cases Nat.lt_or_ge c a with
  | inr hge => exact hge
  | inl hlt =>
    have := Nat.le_trans (Found.Owf42.sq_lt c a hlt) h
    exact absurd this (Nat.not_succ_le_self _)

theorem fin_ar (R U T P E E' : Nat) (hP : 1 <= P)
    (h1 : R * R * P <= 3 * U * T) (h2 : U * E' <= P * T) (hE : 3 * (E * E) <= E') : R * E <= T := by
  apply sq_le
  have t1 := Nat.mul_le_mul_right E' h1
  have e1 : 3 * U * T * E' = 3 * T * (U * E') := by lib_nat
  rw [e1] at t1
  have t2 := Nat.le_trans t1 (Nat.mul_le_mul_left (3 * T) h2)
  have e2 : 3 * T * (P * T) = P * (3 * (T * T)) := by lib_nat
  rw [e2] at t2
  have t3 : P * (R * R * (3 * (E * E))) <= P * (3 * (T * T)) := by
    have e3 : P * (R * R * (3 * (E * E))) = R * R * P * (3 * (E * E)) := by lib_nat
    rw [e3]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hE) t2
  have t4 := Found.Owf10.mul_cancel_le P _ _ hP t3
  have e4 : R * R * (3 * (E * E)) = 3 * (R * E * (R * E)) := by lib_nat
  rw [e4] at t4
  exact Found.Owf10.mul_cancel_le 3 _ _ (Nat.le_add_left 1 2) t4

/-- A regular strong one-way function gives a strong one-way seeded function. -/
theorem reg_owf (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (kf Lf : Nat -> Nat) (hr : forall n, Reg f n (kf n)) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
      sumL (fun s => sumL (fun x => bv (okO f (kf n + 1) s (f x) (rT (kf n + 1) x s)
          (M.run A (pe eA n) (encA adv (s ++ (f x ++ rT (kf n + 1) x s)))))) (allBits n))
          (allBits ((kf n + 1) * n)) * (pe eA n + 2) <=
        pow2 n * pow2 ((kf n + 1) * n) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP (.mul (.c 3) (.mul (.add eA (.c 2)) (.add eA (.c 2))))
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn adv => ?_)
        let k := kf n + 1
        let ok : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y v => okO f k s y v (M.run A (pe eA n) (encA adv (s ++ (y ++ v))))
        have h1 := reg_inv f n (kf n) (Lf n) (hr n) (hlf n) ok
        -- the uniform success, bounded through StrongOWa f
        have hU : sumL (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k)) (allBits n)) (allBits (k * n)) *
            (pe e' n + 2) <= pow2 (k * n) * pow2 k * pow2 n := by
          have hsv : forall s v, count (fun x => ok s (f x) v) (allBits n) * (pe e' n + 2) <= pow2 n := by
            intro s v
            refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn (encSV s v adv))
            rw [← sumL_bv, ← sumL_bv]
            refine sumL_mono _ _ _ (fun x _ => ?_)
            rw [hA' e' hmono n s v adv (f x)]
            exact ok_inv f k s v x _
          have hs : forall s, sumL (fun x => count (fun v => ok s (f x) v) (allBits k)) (allBits n) * (pe e' n + 2) <=
              pow2 k * pow2 n := by
            intro s
            rw [sumL_congr _ _ (fun x => (sumL_bv _ _).symm),
              sumL_swap (fun x v => bv (ok s (f x) v)) (allBits k) (allBits n)]
            have t := sum_le (fun v => sumL (fun x => bv (ok s (f x) v)) (allBits n)) (fun _ => 0)
              (pe e' n + 2) 1 (pow2 n) (fun v => by
                show sumL (fun x => bv (ok s (f x) v)) (allBits n) * (pe e' n + 2) <= 0 * 1 + pow2 n
                rw [sumL_bv, Nat.zero_mul, Nat.zero_add]
                exact hsv s v)
              (allBits k)
            rw [Found.Owf6.count_const] at t
            refine Nat.le_trans t (Nat.le_of_eq ?_)
            show sumL (fun _ => 0) (allBits k) * 1 + 1 * pow2 k * pow2 n = pow2 k * pow2 n
            rw [Found.Owf20.sumL_const_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
          have t := sum_le (fun s => sumL (fun x => count (fun v => ok s (f x) v) (allBits k)) (allBits n)) (fun _ => 0)
            (pe e' n + 2) 1 (pow2 k * pow2 n) (fun s => by
              show _ <= 0 * 1 + pow2 k * pow2 n
              rw [Nat.zero_mul, Nat.zero_add]
              exact hs s)
            (allBits (k * n))
          rw [Found.Owf6.count_const] at t
          refine Nat.le_trans t (Nat.le_of_eq ?_)
          show sumL (fun _ => 0) (allBits (k * n)) * 1 + 1 * pow2 (k * n) * (pow2 k * pow2 n) = _
          rw [Found.Owf20.sumL_const_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
          generalize pow2 (k * n) = X
          generalize pow2 k = Y
          generalize pow2 n = Z
          lib_nat
        have hE : 3 * ((pe eA n + 2) * (pe eA n + 2)) <= pe e' n + 2 := by
          show 3 * ((pe eA n + 2) * (pe eA n + 2)) <= pe eP n + 3 * ((pe eA n + 2) * (pe eA n + 2)) + 2
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        exact fin_ar _ _ (pow2 n * pow2 (k * n)) (pow2 k) _ _ (Found.Owf1.pow2_pos k) h1
          (by
            refine Nat.le_trans hU (Nat.le_of_eq ?_)
            generalize pow2 (k * n) = X
            generalize pow2 k = Y
            generalize pow2 n = Z
            lib_nat) hE

end Found.Owf57

#print axioms Found.Owf57.ok_inv
#print axioms Found.Owf57.sq_le
#print axioms Found.Owf57.fin_ar
#print axioms Found.Owf57.reg_owf
