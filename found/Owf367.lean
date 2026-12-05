/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 367. found/Owf367 -- the hashed function is strongly hard to invert on a layer
  (T332, Liu--Pass forward for general one-way functions, C2d'').

  On the layer S_j = {x : lay f n x = j + 1} (fibers between 2^j and 2^(j+1), Owf360) and a hash of
  m <= j bits, an inverter A that is asked s ++ f x ++ h_s x and must return a preimage of f x
  succeeds on R pairs (s, x in S_j) with
      R * R * (e_A(n) + 2) <= 6 (2^(mn) 2^n)^2,
  i.e. on a share at most sqrt(6 / (e_A(n) + 2)) of all pairs: Owf366.red_low with c = 2^j and
  C = 2^(j+1), the collision bound Owf68.layer_hash, and Owf156.InvLawU with Owf365.usum for the
  uniform-v count.  No additive term: F stays strongly one-way on the layer for every m <= j.
    * Sl, cntS, lenS: the layer as a list;
    * uS: the uniform count on the layer is at most the count on all inputs;
    * str_fin: the arithmetic;
    * lay_strong2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf366

namespace Found.Owf367

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf55 (filt sumL_filt count_filt InL_filt)
open Found.Owf156 (InvLawU)
open Found.Owf363 (Ux)
open Found.Owf364 (ql lay_of)
open Found.Owf365 (okY okY_inv bq_le usum)

section
variable (f : List Bool -> List Bool) (n j : Nat)

def Sl : List (List Bool) := filt (fun x => ql f n j (f x)) (allBits n)

theorem lenS (x : List Bool) (hx : InL x (Sl f n j)) : x.length = n :=
  allBits_len n x (InL_filt _ x _ hx)

theorem cntS (x : List Bool) (hx : InL x (Sl f n j)) :
    count (fun x' => beqL (f x') (f x)) (Sl f n j) = Found.Owf360.fib f n x := by
  have hq : ql f n j (f x) = true := Found.Owf68.InL_filt_p _ x _ hx
  unfold Sl
  rw [count_filt]
  refine Found.Owf3.count_ext _ _ (fun x' => ?_) _
  cases e : beqL (f x') (f x) with
  | false => cases ql f n j (f x') <;> rfl
  | true =>
    rw [Found.Owf2.beqL_eq _ _ e, hq]
    rfl

theorem uS (m : Nat) (T : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => count (fun v => T s (f x) v) (allBits m)) (Sl f n j)) (allBits (m * n)) <=
      sumL (fun x => Ux f m n T x) (allBits n) := by
  rw [sumL_swap (fun s x => count (fun v => T s (f x) v) (allBits m))]
  unfold Sl
  rw [sumL_filt]
  refine sumL_mono _ _ _ (fun x _ => Nat.le_trans (bq_le _ _) (Nat.le_of_eq ?_))
  unfold Ux
  exact sumL_congr _ _ (fun s => (sumL_bv _ _).symm) _

end

theorem str_fin (R P U Co Sz H N2 M J : Nat) (hJ : 1 <= J) (hM : 1 <= M)
    (h1 : (J * R) * (J * R) <= U * ((J + J) * Co)) (h2 : Co * M <= Sz * (H * M + (J + J) * H))
    (h3 : U * P <= H * M * N2) (h4 : Sz <= N2) (h5 : M <= J) :
    R * R * P <= 6 * (H * N2) * (H * N2) := by
  have t1 : (J * R) * (J * R) * (P * M) <= U * ((J + J) * Co) * (P * M) := Nat.mul_le_mul_right _ h1
  have e1 : U * ((J + J) * Co) * (P * M) = (U * P) * ((J + J) * (Co * M)) := by lib_nat
  have t2 : (U * P) * ((J + J) * (Co * M)) <= (H * M * N2) * ((J + J) * (Co * M)) := Nat.mul_le_mul_right _ h3
  have h6 : Sz * (H * M + (J + J) * H) <= N2 * (H * (J + J + J)) := by
    refine Nat.mul_le_mul h4 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left H h5) _) (Nat.le_of_eq ?_))
    lib_nat
  have t3 : (H * M * N2) * ((J + J) * (Co * M)) <= (H * M * N2) * ((J + J) * (N2 * (H * (J + J + J)))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans h2 h6))
  have e2 : (J * R) * (J * R) * (P * M) = (J * J * M) * (R * R * P) := by lib_nat
  have e3 : (H * M * N2) * ((J + J) * (N2 * (H * (J + J + J)))) = (J * J * M) * (6 * (H * N2) * (H * N2)) := by lib_nat
  have t : (J * J * M) * (R * R * P) <= (J * J * M) * (6 * (H * N2) * (H * N2)) := by
    rw [<- e2, <- e3]
    exact Nat.le_trans t1 (Nat.le_trans (Nat.le_of_eq e1) (Nat.le_trans t2 t3))
  exact Nat.le_of_mul_le_mul_left t (Nat.mul_le_mul (Nat.mul_le_mul hJ hJ) hM)

theorem lay_strong2 (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c : PE) (hLc : forall n, Lf n <= pe c n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c)
    (m j : Nat -> Nat) (hm : forall n, m n <= j n) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
      sumL (fun s => sumL (fun x => bv (okY f (f x) (M.run A (pe eA n) (encA adv (s ++ (f x ++ rT (m n) x s))))))
          (Sl f n (j n))) (allBits (m n * n)) *
        sumL (fun s => sumL (fun x => bv (okY f (f x) (M.run A (pe eA n) (encA adv (s ++ (f x ++ rT (m n) x s))))))
          (Sl f n (j n))) (allBits (m n * n)) * (pe eA n + 2) <=
        6 * (pow2 (m n * n) * pow2 n) * (pow2 (m n * n) * pow2 n) := by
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
        have hP : forall s z, count (fun x => T s (f x) z) (allBits n) * (pe eA n + 2) <= pow2 n := by
          intro s z
          refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_left (pe eA n) (pe eP n)))))
            (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_eq ?_)) (hn0 n hn (encSVn n s z adv)))
          refine Found.Owf3.count_ext_len n _ _ (fun x hx => ?_)
          show okY f (f x) (M.run A (pe eA n) (encA adv (s ++ (f x ++ z)))) = _
          rw [<- hA' e' hmono n s z adv (f x) (by rw [hlf n x hx]; exact hLc n), okY_inv]
        have hU := Nat.le_trans (Nat.mul_le_mul_right _ (uS f n (j n) (m n) T)) (usum f (m n) n T (pe eA n + 2) (pow2 n) hP)
        have hlo : forall x, InL x (Sl f n (j n)) -> pow2 (j n) <= count (fun x' => beqL (f x') (f x)) (Sl f n (j n)) := by
          intro x hx
          rw [cntS f n (j n) x hx]
          exact Nat.le_of_lt (Found.Owf360.fib_low f n x (j n) (lay_of f n (j n) x (Found.Owf68.InL_filt_p _ x _ hx)))
        have hhi : forall x, InL x (Sl f n (j n)) -> count (fun x' => beqL (f x') (f x)) (Sl f n (j n)) <= pow2 (j n + 1) := by
          intro x hx
          rw [cntS f n (j n) x hx]
          have t := Found.Owf360.fib_up f n x
          rw [lay_of f n (j n) x (Found.Owf68.InL_filt_p _ x _ hx)] at t
          exact t
        have h1 := Found.Owf366.red_low f n (m n) (Lf n) (Sl f n (j n)) (pow2 (j n)) (pow2 (j n + 1))
          (lenS f n (j n)) hlo hhi (hlf n) T
        have h2 := Found.Owf68.layer_hash f (m n) n (j n + 1) (Lf n) (Sl f n (j n)) (lenS f n (j n))
          (Found.Owf68.flat_filt _ n) hhi (hlf n)
        have h4 : count (fun _ => true) (Sl f n (j n)) <= pow2 n := by
          unfold Sl
          rw [count_filt]
          exact Found.Owf5.count_le_pow _ n
        exact str_fin _ _ _ _ _ _ _ _ _ (Found.Owf1.pow2_pos _) (Found.Owf1.pow2_pos _) h1 h2 hU h4
          (Found.Owf5.pow2_mono _ _ (hm n))

end Found.Owf367

#print axioms Found.Owf367.lenS
#print axioms Found.Owf367.cntS
#print axioms Found.Owf367.uS
#print axioms Found.Owf367.str_fin
#print axioms Found.Owf367.lay_strong2
