/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 369. found/Owf369 -- the strong hardness on a layer for any seed presentation and
  hash padding, and hash lengths above the layer (T332, Liu--Pass forward, C2e (c) 1).

  Owf367.lay_strong2 with three generalizations, all inside the same proof:
    * the inverter is asked sg s ++ (f x ++ pd (h_s x)) for any seed map sg and padding pd,
      chosen after n0 (InvLawU is used with the seed sg s and the value pd v);
    * the hash length m may exceed the layer index: 2^m <= D 2^j costs a factor D + 2;
    * the bound holds with any polynomial Q in place of the inverter's budget (the inverter of f
      built from A may be given the budget pe eP + pe Q):
        R * R * (Q(n) + 2) <= 2 (D + 2) (2^(mn) 2^n)^2.
    * str_finD: the arithmetic;
    * lay_strongG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf368

namespace Found.Owf369

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf55 (count_filt)
open Found.Owf156 (InvLawU)
open Found.Owf364 (lay_of)
open Found.Owf365 (okY okY_inv usum)
open Found.Owf367 (Sl lenS cntS uS)

theorem str_finD (R P U Co Sz H N2 M J D : Nat) (hJ : 1 <= J) (hM : 1 <= M)
    (h1 : (J * R) * (J * R) <= U * ((J + J) * Co)) (h2 : Co * M <= Sz * (H * M + (J + J) * H))
    (h3 : U * P <= H * M * N2) (h4 : Sz <= N2) (h5 : M <= D * J) :
    R * R * P <= 2 * (D + 2) * (H * N2) * (H * N2) := by
  have t1 : (J * R) * (J * R) * (P * M) <= U * ((J + J) * Co) * (P * M) := Nat.mul_le_mul_right _ h1
  have e1 : U * ((J + J) * Co) * (P * M) = (U * P) * ((J + J) * (Co * M)) := by lib_nat
  have t2 : (U * P) * ((J + J) * (Co * M)) <= (H * M * N2) * ((J + J) * (Co * M)) := Nat.mul_le_mul_right _ h3
  have h6 : Sz * (H * M + (J + J) * H) <= N2 * (H * ((D + 2) * J)) := by
    refine Nat.mul_le_mul h4 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left H h5) _) (Nat.le_of_eq ?_))
    lib_nat
  have t3 : (H * M * N2) * ((J + J) * (Co * M)) <= (H * M * N2) * ((J + J) * (N2 * (H * ((D + 2) * J)))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans h2 h6))
  have e2 : (J * R) * (J * R) * (P * M) = (J * J * M) * (R * R * P) := by lib_nat
  have e3 : (H * M * N2) * ((J + J) * (N2 * (H * ((D + 2) * J)))) = (J * J * M) * (2 * (D + 2) * (H * N2) * (H * N2)) := by
    lib_nat
  have t : (J * J * M) * (R * R * P) <= (J * J * M) * (2 * (D + 2) * (H * N2) * (H * N2)) := by
    rw [<- e2, <- e3]
    exact Nat.le_trans t1 (Nat.le_trans (Nat.le_of_eq e1) (Nat.le_trans t2 t3))
  exact Nat.le_of_mul_le_mul_left t (Nat.mul_le_mul (Nat.mul_le_mul hJ hJ) hM)

theorem lay_strongG (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c : PE) (hLc : forall n, Lf n <= pe c n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c) (A : M.Prog) (eA Q : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (m j D : Nat), pow2 m <= D * pow2 j ->
      forall (sg pd : List Bool -> List Bool) (adv : List Bool),
      sumL (fun s => sumL (fun x => bv (okY f (f x) (M.run A (pe eA n) (encA adv (sg s ++ (f x ++ pd (rT m x s)))))))
          (Sl f n j)) (allBits (m * n)) *
        sumL (fun s => sumL (fun x => bv (okY f (f x) (M.run A (pe eA n) (encA adv (sg s ++ (f x ++ pd (rT m x s)))))))
          (Sl f n j)) (allBits (m * n)) * (pe Q n + 2) <=
        2 * (D + 2) * (pow2 (m * n) * pow2 n) * (pow2 (m * n) * pow2 n) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP Q
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn m j D hD sg pd adv => ?_)
        let T : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y z => okY f y (M.run A (pe eA n) (encA adv (sg s ++ (y ++ pd z))))
        have hP : forall s z, count (fun x => T s (f x) z) (allBits n) * (pe Q n + 2) <= pow2 n := by
          intro s z
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_left (pe Q n) (pe eP n)))))
            (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_eq ?_)) (hn0 n hn (encSVn n (sg s) (pd z) adv)))
          refine Found.Owf3.count_ext_len n _ _ (fun x hx => ?_)
          show okY f (f x) (M.run A (pe eA n) (encA adv (sg s ++ (f x ++ pd z)))) = _
          rw [<- hA' e' hmono n (sg s) (pd z) adv (f x) (by rw [hlf n x hx]; exact hLc n), okY_inv]
        have hU := Nat.le_trans (Nat.mul_le_mul_right _ (uS f n j m T)) (usum f m n T (pe Q n + 2) (pow2 n) hP)
        have hlo : forall x, InL x (Sl f n j) -> pow2 j <= count (fun x' => beqL (f x') (f x)) (Sl f n j) := by
          intro x hx
          rw [cntS f n j x hx]
          exact Nat.le_of_lt (Found.Owf360.fib_low f n x j (lay_of f n j x (Found.Owf68.InL_filt_p _ x _ hx)))
        have hhi : forall x, InL x (Sl f n j) -> count (fun x' => beqL (f x') (f x)) (Sl f n j) <= pow2 (j + 1) := by
          intro x hx
          rw [cntS f n j x hx]
          have t := Found.Owf360.fib_up f n x
          rw [lay_of f n j x (Found.Owf68.InL_filt_p _ x _ hx)] at t
          exact t
        have h1 := Found.Owf366.red_low f n m (Lf n) (Sl f n j) (pow2 j) (pow2 (j + 1))
          (lenS f n j) hlo hhi (hlf n) T
        have h2 := Found.Owf68.layer_hash f m n (j + 1) (Lf n) (Sl f n j) (lenS f n j)
          (Found.Owf68.flat_filt _ n) hhi (hlf n)
        have h4 : count (fun _ => true) (Sl f n j) <= pow2 n := by
          unfold Sl
          rw [count_filt]
          exact Found.Owf5.count_le_pow _ n
        exact str_finD _ _ _ _ _ _ _ _ _ D (Found.Owf1.pow2_pos _) (Found.Owf1.pow2_pos _) h1 h2 hU h4 hD

end Found.Owf369

#print axioms Found.Owf369.str_finD
#print axioms Found.Owf369.lay_strongG
