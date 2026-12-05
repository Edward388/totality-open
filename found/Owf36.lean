/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 36. found/Owf36 -- the image of an injective function is a flat source, so the
  linear hash extracts almost uniform bits from f(x) (the statistical step of the
  injective-OWF generator).

    * img, count_img, InL_img: the list of images f x for x in A;
    * InjOn, beqL_inj, flat_img: if f is injective on n-bit strings then the image of all
      n-bit strings has no repetitions and has 2^n elements;
    * lhl_inj: for injective f with outputs of length L and 2^m * 2^(2e) <= 2^n, every test T
      on (seed, output) satisfies the extractor inequality of Owf35 for the source f(U_n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf35

namespace Found.Owf36

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf33 (N)
open Found.Owf35 (Flat)

def img (f : List Bool -> List Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: A => f x :: img f A

theorem count_img (g : List Bool -> Bool) (f : List Bool -> List Bool) : forall A : List (List Bool),
    count g (img f A) = count (fun x => g (f x)) A
  | [] => rfl
  | x :: A => by
    show count g (img f A) + bv (g (f x)) = count (fun x => g (f x)) A + bv (g (f x))
    rw [count_img g f A]

theorem InL_img (f : List Bool -> List Bool) (z : List Bool) : forall A : List (List Bool),
    InL z (img f A) -> Exists fun x => InL x A /\ z = f x
  | [], h => False.elim h
  | x :: A, h => by
    cases h with
    | inl e => exact ⟨x, Or.inl rfl, e⟩
    | inr h' =>
      have ⟨x', hx', e⟩ := InL_img f z A h'
      exact ⟨x', Or.inr hx', e⟩

def InjOn (f : List Bool -> List Bool) (n : Nat) : Prop :=
  forall x y : List Bool, x.length = n -> y.length = n -> f x = f y -> x = y

theorem beqL_inj (f : List Bool -> List Bool) (n : Nat) (hi : InjOn f n) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) : beqL (f x) (f y) = beqL x y := by
  cases e : beqL x y with
  | true =>
    rw [Found.Owf2.beqL_eq x y e]
    exact Found.Owf2.beqL_refl _
  | false =>
    cases e2 : beqL (f x) (f y) with
    | false => rfl
    | true =>
      have xy := hi x y hx hy (Found.Owf2.beqL_eq _ _ e2)
      rw [xy, Found.Owf2.beqL_refl] at e
      exact Bool.noConfusion e

theorem flat_img (f : List Bool -> List Bool) (n : Nat) (hi : InjOn f n) :
    Flat (img f (allBits n)) := by
  intro z hz
  have ⟨x, hx, e⟩ := InL_img f z (allBits n) hz
  rw [e, count_img]
  have hxn := allBits_len n x hx
  rw [Found.Owf3.count_ext_len n _ (fun x' => beqL x' x) (fun x' hx' => beqL_inj f n hi x' x hx' hxn)]
  exact Found.Owf2.count_one n x hxn

theorem size_img (f : List Bool -> List Bool) (n : Nat) :
    count (fun _ => true) (img f (allBits n)) = pow2 n := by
  rw [count_img, Found.Owf6.count_const]
  exact Nat.one_mul _

theorem len_img (f : List Bool -> List Bool) (n L : Nat) (hl : forall x, x.length = n -> (f x).length = L) :
    forall z, InL z (img f (allBits n)) -> z.length = L := by
  intro z hz
  have ⟨x, hx, e⟩ := InL_img f z (allBits n) hz
  rw [e]
  exact hl x (allBits_len n x hx)

/-- Extractor inequality for the source f(U_n), f injective on n-bit strings. -/
theorem lhl_inj (f : List Bool -> List Bool) (n L m e : Nat) (hi : InjOn f n)
    (hl : forall x, x.length = n -> (f x).length = L) (hK : pow2 m * pow2 (2 * e) <= pow2 n)
    (T : List Bool -> List Bool -> Bool) :
    (sumL (fun s => sumL (fun y => bv (T s y) * (N m (img f (allBits n)) s y * pow2 m)) (allBits m)) (allBits (m * L)) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m (img f (allBits n)) s y * pow2 m)) (allBits m)) (allBits (m * L)) +
      sumL (fun s => sumL (fun y => bv (T s y) * pow2 n) (allBits m)) (allBits (m * L)) *
        sumL (fun s => sumL (fun y => bv (T s y) * pow2 n) (allBits m)) (allBits (m * L))) *
        pow2 (2 * e) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m (img f (allBits n)) s y * pow2 m)) (allBits m)) (allBits (m * L)) *
          sumL (fun s => sumL (fun y => bv (T s y) * pow2 n) (allBits m)) (allBits (m * L)) *
          pow2 (2 * e) +
        (pow2 (m * L) * pow2 m * pow2 n) * (pow2 (m * L) * pow2 m * pow2 n) := by
  have h := Found.Owf35.lhl_ext m L e (img f (allBits n)) (len_img f n L hl) (flat_img f n hi)
    (by rw [size_img]; exact hK) T
  rw [size_img] at h
  exact h

end Found.Owf36

#print axioms Found.Owf36.count_img
#print axioms Found.Owf36.InL_img
#print axioms Found.Owf36.beqL_inj
#print axioms Found.Owf36.flat_img
#print axioms Found.Owf36.size_img
#print axioms Found.Owf36.len_img
#print axioms Found.Owf36.lhl_inj
