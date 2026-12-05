/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 364. found/Owf364 -- hashing inside the fibers on a layer (T332, Liu--Pass forward
  for general one-way functions, C2d 3).

  On the layer lay f n x = j + 1 (Owf360: 2^j < fib <= 2^(j+1)) with m + 2e <= j, the weights of
  Owf363.fiber_lhl cancel up to a factor 2:
      sum_{x in layer} Rx x * 2^m 2^e <= 2 sum_{x in layer} (Ux x * 2^e + 2^(mn) 2^m),
  i.e. Pr[T accepts (s, f x, h_s x)] <= 2 Pr[T accepts (s, f x, z)] + 2^(1-e) on the layer.
    * ql: the layer event on images;
    * low_w, up_w: the weight bounds;
    * layer_lhl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf363

namespace Found.Owf364

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf360 (fib lay lgS)
open Found.Owf363 (Rx Ux)

section
variable (f : List Bool -> List Bool) (m n e : Nat) (T : List Bool -> List Bool -> List Bool -> Bool)

def ql (j : Nat) (y : List Bool) : Bool :=
  Nat.beq (lgS (count (fun x' => beqL (f x') y) (allBits n)) 0 n) (j + 1)

theorem lay_of (j : Nat) (x : List Bool) (h : ql f n j (f x) = true) : lay f n x = j + 1 :=
  Found.Owf71.beq_true _ _ h

theorem low_w (j : Nat) (x : List Bool) :
    bv (ql f n j (f x)) * pow2 j <= bv (ql f n j (f x)) * fib f n x := by
  cases h : ql f n j (f x) with
  | false =>
    show 0 * pow2 j <= 0 * fib f n x
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Found.Owf360.fib_low f n x j (lay_of f n j x h)))

theorem up_w (j : Nat) (x : List Bool) (U H : Nat) :
    bv (ql f n j (f x)) * (U * fib f n x * pow2 e + H * fib f n x) <=
      bv (ql f n j (f x)) * (U * pow2 e + H) * pow2 (j + 1) := by
  cases h : ql f n j (f x) with
  | false =>
    show 0 * _ <= 0 * _ * _
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    have hf : fib f n x <= pow2 (j + 1) := by
      have := Found.Owf360.fib_up f n x
      rw [lay_of f n j x h] at this
      exact this
    have e1 : bv true * (U * fib f n x * pow2 e + H * fib f n x) = (U * pow2 e + H) * fib f n x := by
      show 1 * _ = _
      generalize fib f n x = F
      generalize pow2 e = E
      lib_nat
    have e2 : bv true * (U * pow2 e + H) * pow2 (j + 1) = (U * pow2 e + H) * pow2 (j + 1) := by
      show 1 * _ * _ = _
      rw [Nat.one_mul]
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ hf

theorem layer_lhl (j : Nat) (hj : m + 2 * e <= j) :
    sumL (fun x => Rx f m n T x * bv (ql f n j (f x))) (allBits n) * pow2 m * pow2 e <=
      2 * sumL (fun x => bv (ql f n j (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)) (allBits n) := by
  have hK : forall x0, x0.length = n -> ql f n j (f x0) = true -> pow2 m * pow2 (2 * e) <= fib f n x0 := by
    intro x0 _ hq
    refine Nat.le_trans (Nat.le_of_eq (Found.Owf5.pow2_add m (2 * e)).symm) ?_
    exact Nat.le_trans (Found.Owf5.pow2_mono _ _ hj)
      (Nat.le_of_lt (Found.Owf360.fib_low f n x0 j (lay_of f n j x0 hq)))
  have hF := Found.Owf363.fiber_lhl f m n e T (ql f n j) hK
  have hA : sumL (fun x => Rx f m n T x * bv (ql f n j (f x))) (allBits n) * pow2 j <=
      sumL (fun x => Rx f m n T x * (bv (ql f n j (f x)) * fib f n x)) (allBits n) := by
    rw [<- sumL_mulR]
    refine sumL_mono _ _ _ (fun x _ => ?_)
    rw [Found.Owf10.mul_assoc']
    exact Nat.mul_le_mul_left _ (low_w f n j x)
  have hB : sumL (fun x => bv (ql f n j (f x)) * (Ux f m n T x * fib f n x * pow2 e +
        pow2 (m * n) * pow2 m * fib f n x)) (allBits n) <=
      sumL (fun x => bv (ql f n j (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)) (allBits n) * pow2 (j + 1) := by
    rw [<- sumL_mulR]
    exact sumL_mono _ _ _ (fun x _ => up_w f n e j x _ _)
  have hC := Nat.le_trans (Nat.mul_le_mul_right (pow2 e) (Nat.mul_le_mul_right (pow2 m) hA)) (Nat.le_trans hF hB)
  generalize sumL (fun x => Rx f m n T x * bv (ql f n j (f x))) (allBits n) = L at hC ⊢
  generalize sumL (fun x => bv (ql f n j (f x)) * (Ux f m n T x * pow2 e + pow2 (m * n) * pow2 m)) (allBits n) = X at hC ⊢
  have hp : pow2 (j + 1) = pow2 j + pow2 j := rfl
  rw [hp] at hC
  have hpos := Found.Owf1.pow2_pos j
  generalize pow2 j = P at hC hpos
  generalize pow2 m = M at hC ⊢
  generalize pow2 e = E at hC ⊢
  have hC' : P * (L * M * E) <= P * (2 * X) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hC (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  exact Nat.le_of_mul_le_mul_left hC' hpos

end

end Found.Owf364

#print axioms Found.Owf364.lay_of
#print axioms Found.Owf364.low_w
#print axioms Found.Owf364.up_w
#print axioms Found.Owf364.layer_lhl
