/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 359. found/Owf359 -- a layer holding a 1/(n+1) share (T332, Liu--Pass forward for
  general one-way functions, C2a; Liu--Pass 2020 Lemma 5.2, counting part).

  A map g from n-bit strings to {0, ..., n} (later: the logarithm of the fiber size of f) has a
  value r taken by at least 2^n / (n + 1) strings: the n + 1 layer counts add up to 2^n and the
  largest is at least their average.
    * sR: sums over 0..k; sR_cons, sR_le;
    * pt, sR_pt: the layer indicators of one value add up to [v <= k];
    * sR_count: the layer counts add up to the count of [g <= k];
    * layer_pigeon: Exists r <= n, 2^n <= (n + 1) #{x : g x = r}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf358

namespace Found.Owf359

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_all)
open Found.Owf2 (bv)

def sR (F : Nat -> Nat) : Nat -> Nat
  | 0 => F 0
  | k + 1 => sR F k + F (k + 1)

theorem sR_add (F G : Nat -> Nat) : forall k, sR (fun r => F r + G r) k = sR F k + sR G k
  | 0 => rfl
  | k + 1 => by
    show sR (fun r => F r + G r) k + (F (k + 1) + G (k + 1)) = (sR F k + F (k + 1)) + (sR G k + G (k + 1))
    rw [sR_add F G k]
    generalize sR F k = a
    generalize sR G k = b
    generalize F (k + 1) = c
    generalize G (k + 1) = d
    lib_nat

theorem sR_le (F : Nat -> Nat) (M : Nat) : forall k, (forall j, j <= k -> F j <= M) -> sR F k <= (k + 1) * M
  | 0, h => Nat.le_trans (h 0 (Nat.le_refl 0)) (Nat.le_of_eq (Nat.one_mul M).symm)
  | k + 1, h => by
    have ih := sR_le F M k (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k)))
    refine Nat.le_trans (Nat.add_le_add ih (h (k + 1) (Nat.le_refl _))) (Nat.le_of_eq ?_)
    generalize k + 1 = K
    lib_nat

theorem pt : forall v k : Nat, bv (Nat.ble v k) + bv (Nat.beq v (k + 1)) = bv (Nat.ble v (k + 1))
  | 0, _ => rfl
  | 0 + 1, 0 => rfl
  | _ + 1 + 1, 0 => rfl
  | v + 1, k + 1 => pt v k

theorem sR_pt (v : Nat) : forall k, sR (fun r => bv (Nat.beq v r)) k = bv (Nat.ble v k)
  | 0 => by cases v <;> rfl
  | k + 1 => by
    show sR (fun r => bv (Nat.beq v r)) k + bv (Nat.beq v (k + 1)) = _
    rw [sR_pt v k, pt]

theorem count_bv (p : List Bool -> Bool) (x : List Bool) (A : List (List Bool)) :
    count p (x :: A) = count p A + bv (p x) := by
  show count p A + (match p x with | true => 1 | false => 0) = count p A + bv (p x)
  cases p x <;> rfl

theorem sR_count (g : List Bool -> Nat) (k : Nat) : forall A : List (List Bool),
    sR (fun r => count (fun x => Nat.beq (g x) r) A) k = count (fun x => Nat.ble (g x) k) A
  | [] => by
    have e : forall j, sR (fun _ => 0) j = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => show sR (fun _ => 0) j + 0 = 0; rw [ih]
    exact e k
  | x :: A => by
    have e1 : sR (fun r => count (fun x' => Nat.beq (g x') r) (x :: A)) k =
        sR (fun r => count (fun x' => Nat.beq (g x') r) A + bv (Nat.beq (g x) r)) k := by
      have : forall j, sR (fun r => count (fun x' => Nat.beq (g x') r) (x :: A)) j =
          sR (fun r => count (fun x' => Nat.beq (g x') r) A + bv (Nat.beq (g x) r)) j := by
        intro j
        induction j with
        | zero => exact count_bv _ x A
        | succ j ih =>
          show sR (fun r => count (fun x' => Nat.beq (g x') r) (x :: A)) j + count (fun x' => Nat.beq (g x') (j + 1)) (x :: A) =
            sR (fun r => count (fun x' => Nat.beq (g x') r) A + bv (Nat.beq (g x) r)) j +
              (count (fun x' => Nat.beq (g x') (j + 1)) A + bv (Nat.beq (g x) (j + 1)))
          rw [ih, count_bv]
      exact this k
    rw [e1, sR_add, sR_count g k A, sR_pt, count_bv]

theorem layer_pigeon (g : List Bool -> Nat) (n : Nat) (hg : forall x, x.length = n -> g x <= n) :
    Exists fun r => r <= n /\ pow2 n <= (n + 1) * count (fun x => Nat.beq (g x) r) (allBits n) := by
  have ⟨i, hi, hmax⟩ := Found.Owf8.argmaxI (fun r => count (fun x => Nat.beq (g x) r) (allBits n)) n
  refine Exists.intro i (And.intro hi ?_)
  have hall : count (fun x => Nat.ble (g x) n) (allBits n) = pow2 n :=
    count_all n _ (fun x hx => Found.Owf126.ble_of_le _ _ (hg x hx))
  rw [<- hall, <- sR_count g n (allBits n)]
  exact sR_le _ _ n hmax

end Found.Owf359

#print axioms Found.Owf359.sR_add
#print axioms Found.Owf359.sR_le
#print axioms Found.Owf359.pt
#print axioms Found.Owf359.sR_pt
#print axioms Found.Owf359.count_bv
#print axioms Found.Owf359.sR_count
#print axioms Found.Owf359.layer_pigeon
