/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 41. found/Owf41 -- the ideal source of the injective-OWF generator is flat.

    * tk_app, dp_app, sumL_img: splitting and sums over images;
    * ideal_eq: sums over the ideal blocks (f x, r, u) equal sums over the image of the padded
      function pad f n (Owf37) on strings of length n + (n + 1);
    * sw_congr, H_congr: the hybrid H(i, j) only depends on the sums over the ideal blocks;
    * beqL_app, count_and, count_cat, InL_cat, flat_cat: concatenations z ++ q with z from a flat
      list of strings of one length and q from a flat list form a flat list;
    * flat_sw, len_sw_el: the j-fold concatenation of a flat list of strings of length Lb is flat
      and its elements have length j * Lb;
    * ideal_flat: for f injective on n bits with outputs of length L, the source
      sw (img (pad f n) (allBits (n + (n+1)))) j is flat, has 2^((n+(n+1)) j) elements, all of
      length j (L + (n+1)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf40
import found.Owf37

namespace Found.Owf41

open Found.Pnp8 (allBits InL allBits_len InL_app_inv)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf21 (sumL_split)
open Found.Owf35 (Flat)
open Found.Owf36 (img InjOn count_img flat_img size_img len_img)
open Found.Owf37 (tk dp pad inj_pad len_pad len_app)
open Found.Owf39 (cat pre sw pw H sumL_cat len_sw)
open Found.Owf40 (idealB sumL_genI)

theorem tk_app : forall (u s : List Bool), tk u.length (u ++ s) = u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | b :: u, s => by
    show b :: tk u.length (u ++ s) = b :: u
    rw [tk_app u s]

theorem dp_app : forall (u s : List Bool), dp u.length (u ++ s) = s
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: u, s => dp_app u s

theorem sumL_img (h : List Bool -> Nat) (g : List Bool -> List Bool) : forall A : List (List Bool),
    sumL h (img g A) = sumL (fun x => h (g x)) A
  | [] => rfl
  | x :: A => by
    show sumL h (img g A) + h (g x) = sumL (fun x => h (g x)) A + h (g x)
    rw [sumL_img h g A]

theorem ideal_eq (f : List Bool -> List Bool) (n : Nat) (h : List Bool -> Nat) :
    sumL h (idealB f n) = sumL h (img (pad f n) (allBits (n + (n + 1)))) := by
  rw [sumL_img, sumL_split (n + 1) n, idealB, sumL_genI]
  refine sumL_congr_mem _ _ (allBits n) (fun x hx => ?_)
  have hl := allBits_len n x hx
  rw [sumL_split 1 n]
  refine sumL_congr _ _ (fun r => ?_) (allBits n)
  show h (f x ++ (r ++ [false])) + h (f x ++ (r ++ [true])) =
    0 + h (pad f n (x ++ (r ++ [true]))) + h (pad f n (x ++ (r ++ [false])))
  have e : forall v, pad f n (x ++ v) = f x ++ v := by
    intro v
    show f (tk n (x ++ v)) ++ dp n (x ++ v) = f x ++ v
    rw [← hl, tk_app, dp_app]
  rw [e, e, Nat.zero_add, Nat.add_comm]

theorem sw_congr (I I' : List (List Bool)) (hI : forall h : List Bool -> Nat, sumL h I = sumL h I') :
    forall (j : Nat) (h : List Bool -> Nat), sumL h (sw I j) = sumL h (sw I' j)
  | 0, _ => rfl
  | j + 1, h => by
    show sumL h (cat (sw I j) I) = sumL h (cat (sw I' j) I')
    rw [sumL_cat, sumL_cat, sumL_congr _ _ (fun z => sw_congr I I' hI j (fun q => h (z ++ q))) I]
    exact hI _

theorem H_congr (d : List Bool -> Bool) (S I I' : List (List Bool)) (hI : forall h : List Bool -> Nat, sumL h I = sumL h I')
    (i j : Nat) : H d S I i j = H d S I' i j := by
  show pow2 i * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (sw I j)) (pw S i) =
    pow2 i * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (sw I' j)) (pw S i)
  rw [sumL_congr _ _ (fun p => sw_congr I I' hI j (fun q => bv (d (p ++ q))))]

theorem beqL_app : forall (z' z q' q : List Bool), z'.length = z.length ->
    beqL (z' ++ q') (z ++ q) = (beqL z' z && beqL q' q)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => Nat.noConfusion hl
  | _ :: _, [], _, _, hl => Nat.noConfusion hl
  | a :: z', b :: z, q', q, hl => by
    show ((a == b) && beqL (z' ++ q') (z ++ q)) = (((a == b) && beqL z' z) && beqL q' q)
    rw [beqL_app z' z q' q (Nat.succ.inj hl)]
    cases (a == b) with
    | false => rfl
    | true => rfl

theorem count_and (c : Bool) (g : List Bool -> Bool) (Q : List (List Bool)) :
    count (fun q => c && g q) Q = bv c * count g Q := by
  cases c with
  | false =>
    rw [Found.Owf2.count_zero (fun q => false && g q) (fun _ => rfl) Q]
    exact (Nat.zero_mul _).symm
  | true =>
    show count (fun q => g q) Q = 1 * count g Q
    rw [Nat.one_mul]

theorem count_cat (g : List Bool -> Bool) (Q Z : List (List Bool)) :
    count g (cat Q Z) = sumL (fun z => count (fun q => g (z ++ q)) Q) Z := by
  rw [← sumL_bv, sumL_cat]
  exact sumL_congr _ _ (fun z => sumL_bv (fun q => g (z ++ q)) Q) Z

theorem InL_pre (w z : List Bool) : forall Q : List (List Bool), InL w (pre z Q) ->
    Exists fun q => InL q Q /\ w = z ++ q
  | [], h => False.elim h
  | q :: Q, h => by
    cases h with
    | inl e => exact ⟨q, Or.inl rfl, e⟩
    | inr h' =>
      have ⟨q', hq, e⟩ := InL_pre w z Q h'
      exact ⟨q', Or.inr hq, e⟩

theorem InL_cat (w : List Bool) (Q : List (List Bool)) : forall Z : List (List Bool), InL w (cat Q Z) ->
    Exists fun z => Exists fun q => InL z Z /\ InL q Q /\ w = z ++ q
  | [], h => False.elim h
  | z :: Z, h => by
    cases InL_app_inv w (cat Q Z) (pre z Q) h with
    | inl h1 =>
      have ⟨q, hq, e⟩ := InL_pre w z Q h1
      exact ⟨z, q, Or.inl rfl, hq, e⟩
    | inr h2 =>
      have ⟨z', q, hz, hq, e⟩ := InL_cat w Q Z h2
      exact ⟨z', q, Or.inr hz, hq, e⟩

theorem flat_cat (Q Z : List (List Bool)) (Lz : Nat) (hQ : Flat Q) (hZ : Flat Z)
    (hl : forall z, InL z Z -> z.length = Lz) : Flat (cat Q Z) := by
  intro w hw
  have ⟨z, q, hz, hq, e⟩ := InL_cat w Q Z hw
  rw [e, count_cat]
  have hzl := hl z hz
  rw [sumL_congr_mem _ (fun z' => bv (beqL z' z) * 1) Z (fun z' hz' => by
    show count (fun q' => beqL (z' ++ q') (z ++ q)) Q = bv (beqL z' z) * 1
    rw [Found.Owf3.count_ext _ (fun q' => beqL z' z && beqL q' q)
      (fun q' => beqL_app z' z q' q (by rw [hl z' hz', hzl])) Q, count_and, hQ q hq])]
  rw [sumL_congr _ (fun z' => bv (beqL z' z)) (fun z' => Nat.mul_one _) Z, sumL_bv]
  exact hZ z hz

theorem flat_sw (I : List (List Bool)) (Lb : Nat) (hI : Flat I) (hl : forall z, InL z I -> z.length = Lb) :
    forall j, Flat (sw I j)
  | 0 => by
    intro w hw
    cases hw with
    | inl e =>
      rw [e]
      rfl
    | inr f => exact False.elim f
  | j + 1 => flat_cat (sw I j) I Lb (flat_sw I Lb hI hl j) hI hl

theorem len_sw_el (I : List (List Bool)) (Lb : Nat) (hl : forall z, InL z I -> z.length = Lb) :
    forall j w, InL w (sw I j) -> w.length = j * Lb
  | 0, w, hw => by
    cases hw with
    | inl e =>
      rw [e, Nat.zero_mul]
      rfl
    | inr f => exact False.elim f
  | j + 1, w, hw => by
    have ⟨z, q, hz, hq, e⟩ := InL_cat w (sw I j) I hw
    rw [e, len_app, hl z hz, len_sw_el I Lb hl j q hq, Nat.succ_mul, Nat.add_comm]

theorem ideal_flat (f : List Bool -> List Bool) (n L : Nat) (hi : InjOn f n)
    (hlf : forall x, x.length = n -> (f x).length = L) (j : Nat) :
    Flat (sw (img (pad f n) (allBits (n + (n + 1)))) j) /\
      count (fun _ => true) (sw (img (pad f n) (allBits (n + (n + 1)))) j) = Nat.pow (pow2 (n + (n + 1))) j /\
      (forall w, InL w (sw (img (pad f n) (allBits (n + (n + 1)))) j) -> w.length = j * (L + (n + 1))) := by
  have hI := flat_img (pad f n) (n + (n + 1)) (inj_pad f n (n + 1) L hi hlf)
  have hl := len_img (pad f n) (n + (n + 1)) (L + (n + 1)) (len_pad f n (n + 1) L hlf)
  refine ⟨flat_sw _ _ hI hl j, ?_, len_sw_el _ _ hl j⟩
  rw [len_sw, size_img]

end Found.Owf41

#print axioms Found.Owf41.tk_app
#print axioms Found.Owf41.dp_app
#print axioms Found.Owf41.sumL_img
#print axioms Found.Owf41.ideal_eq
#print axioms Found.Owf41.sw_congr
#print axioms Found.Owf41.H_congr
#print axioms Found.Owf41.beqL_app
#print axioms Found.Owf41.count_and
#print axioms Found.Owf41.count_cat
#print axioms Found.Owf41.InL_pre
#print axioms Found.Owf41.InL_cat
#print axioms Found.Owf41.flat_cat
#print axioms Found.Owf41.flat_sw
#print axioms Found.Owf41.len_sw_el
#print axioms Found.Owf41.ideal_flat
