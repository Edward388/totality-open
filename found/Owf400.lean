/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 400. found/Owf400 -- the hash of f x over a layer is close to uniform, with a
  seed longer than the hash needs (T332, Liu--Pass forward for general one-way functions,
  C2e (b5) 5).

  For f with |f x| = L on n-bit inputs, an event lay on inputs whose f-fibres inside lay have
  at most 2^r elements, K = #lay >= 2^d 2^r 2^(2e), and any test T on (seed, value) with seeds
  of length d L + q:
      sum_{s2} sum_x [lay x] [T s2 (rT d (f x) s2)] 2^d 2^e
        <= sum_{s2} sum_z [T s2 z] K 2^e + 2^q 2^(dL) 2^d K,
  by Owf399.lhl_clin on the source map f (filt lay (allBits n)) and Owf77.rT_app for the
  unused seed tail:
    * sumL_map, count_map, InL_map: sums and membership over a mapped list;
    * src_count, src_len, src_coll: the source has K strings of length L and collision count
      at most K 2^r;
    * hash_layer: the bound for seeds of length d L;
    * hash_layerQ: the bound for seeds of length d L + q.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf399

namespace Found.Owf400

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf55 (filt sumL_filt InL_filt count_filt)

theorem sumL_map (f : List Bool -> List Bool) (g : List Bool -> Nat) : forall P : List (List Bool),
    sumL g (List.map f P) = sumL (fun x => g (f x)) P
  | [] => rfl
  | x :: P => congrArg (fun t => t + g (f x)) (sumL_map f g P)

theorem count_map (f : List Bool -> List Bool) (g : List Bool -> Bool) (P : List (List Bool)) :
    count g (List.map f P) = count (fun x => g (f x)) P := by
  rw [<- sumL_bv, sumL_map, sumL_bv]

theorem InL_map (f : List Bool -> List Bool) (y : List Bool) : forall P : List (List Bool),
    InL y (List.map f P) -> Exists fun x => InL x P /\ y = f x
  | [], h => False.elim h
  | x :: P, h => by
    cases h with
    | inl e => exact Exists.intro x (And.intro (Or.inl rfl) e)
    | inr h' =>
      have ⟨x', hx', e⟩ := InL_map f y P h'
      exact Exists.intro x' (And.intro (Or.inr hx') e)

section
variable (f : List Bool -> List Bool) (n L : Nat) (lay : List Bool -> Bool)

def src : List (List Bool) := List.map f (filt lay (allBits n))

theorem src_count : count (fun _ => true) (src f n lay) = count lay (allBits n) := by
  unfold src
  rw [count_map]
  exact Found.Owf97.count_filt_true lay (allBits n)

theorem src_len (hlf : forall x, x.length = n -> (f x).length = L) :
    forall y, InL y (src f n lay) -> y.length = L := by
  intro y hy
  have ⟨x, hx, e⟩ := InL_map f y _ hy
  rw [e]
  exact hlf x (allBits_len n x (InL_filt lay x _ hx))

theorem src_coll (r : Nat)
    (hfib : forall x, x.length = n -> lay x = true -> count (fun x' => lay x' && beqL (f x') (f x)) (allBits n) <= pow2 r) :
    sumL (fun y => count (fun y' => beqL y' y) (src f n lay)) (src f n lay) <=
      count (fun _ => true) (src f n lay) * pow2 r := by
  rw [src_count]
  unfold src
  rw [sumL_map, sumL_filt, <- sumL_bv, <- sumL_mulR]
  refine sumL_mono _ _ _ (fun x hx => ?_)
  rw [count_map, count_filt]
  cases h : lay x with
  | false =>
    show 0 * _ <= 0 * pow2 r
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    show 1 * _ <= 1 * pow2 r
    rw [Nat.one_mul, Nat.one_mul]
    exact hfib x (allBits_len n x hx) h

theorem hash_layer (d e r : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hfib : forall x, x.length = n -> lay x = true -> count (fun x' => lay x' && beqL (f x') (f x)) (allBits n) <= pow2 r)
    (hK : pow2 d * pow2 r * pow2 (2 * e) <= count lay (allBits n)) (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (lay x) * bv (T s (rT d (f x) s))) (allBits n) * pow2 d) (allBits (d * L)) * pow2 e <=
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits d) * count lay (allBits n)) (allBits (d * L)) * pow2 e +
        pow2 (d * L) * pow2 d * count lay (allBits n) := by
  have h := (Found.Owf399.lhl_clin d L e r (src f n lay) (src_len f n L lay hlf) (src_coll f n lay r hfib)
    (by rw [src_count]; exact hK) T).1
  rw [src_count] at h
  have e1 : forall s, sumL (fun y => bv (T s (rT d y s))) (src f n lay) =
      sumL (fun x => bv (lay x) * bv (T s (rT d (f x) s))) (allBits n) := by
    intro s
    unfold src
    rw [sumL_map, sumL_filt]
  rw [sumL_congr _ _ (fun s => congrArg (fun t => t * pow2 d) (e1 s))] at h
  exact h

theorem split_swap (G : List Bool -> Nat) (a b : Nat) :
    sumL G (allBits (a + b)) = sumL (fun t => sumL (fun s => G (s ++ t)) (allBits a)) (allBits b) := by
  rw [Found.Owf21.sumL_split b a]
  exact sumL_swap (fun s t => G (s ++ t)) _ _

theorem hash_layerQ (d e r q : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (hfib : forall x, x.length = n -> lay x = true -> count (fun x' => lay x' && beqL (f x') (f x)) (allBits n) <= pow2 r)
    (hK : pow2 d * pow2 r * pow2 (2 * e) <= count lay (allBits n)) (T : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun x => bv (lay x) * bv (T s (rT d (f x) s))) (allBits n) * pow2 d) (allBits (d * L + q)) *
        pow2 e <=
      sumL (fun s => sumL (fun z => bv (T s z)) (allBits d) * count lay (allBits n)) (allBits (d * L + q)) * pow2 e +
        pow2 q * (pow2 (d * L) * pow2 d * count lay (allBits n)) := by
  have hb : forall t, InL t (allBits q) ->
      sumL (fun s => sumL (fun x => bv (lay x) * bv (T (s ++ t) (rT d (f x) (s ++ t)))) (allBits n) * pow2 d)
          (allBits (d * L)) * pow2 e <=
        sumL (fun s => sumL (fun z => bv (T (s ++ t) z)) (allBits d) * count lay (allBits n)) (allBits (d * L)) * pow2 e +
          pow2 (d * L) * pow2 d * count lay (allBits n) := by
    intro t _
    have h := hash_layer f n L lay d e r hlf hfib hK (fun s z => T (s ++ t) z)
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    refine congrArg (fun u => u * pow2 e) (sumL_congr_mem _ _ _ (fun s hs => ?_))
    refine congrArg (fun u => u * pow2 d) (sumL_congr_mem _ _ _ (fun x hx => ?_))
    have hl : s.length = d * (f x).length := by
      rw [allBits_len _ s hs, hlf x (allBits_len n x hx)]
    rw [Found.Owf77.rT_app d (f x) s t hl]
  have eL := split_swap (fun s => sumL (fun x => bv (lay x) * bv (T s (rT d (f x) s))) (allBits n) * pow2 d) (d * L) q
  have eR := split_swap (fun s => sumL (fun z => bv (T s z)) (allBits d) * count lay (allBits n)) (d * L) q
  calc sumL (fun s => sumL (fun x => bv (lay x) * bv (T s (rT d (f x) s))) (allBits n) * pow2 d) (allBits (d * L + q)) *
        pow2 e
      = sumL (fun t => sumL (fun s => sumL (fun x => bv (lay x) * bv (T (s ++ t) (rT d (f x) (s ++ t)))) (allBits n) *
          pow2 d) (allBits (d * L)) * pow2 e) (allBits q) := by
        rw [eL]; exact (sumL_mulR _ _ _).symm
    _ <= sumL (fun t => sumL (fun s => sumL (fun z => bv (T (s ++ t) z)) (allBits d) * count lay (allBits n))
          (allBits (d * L)) * pow2 e + pow2 (d * L) * pow2 d * count lay (allBits n)) (allBits q) :=
        sumL_mono _ _ _ hb
    _ = _ := by
        rw [Found.Owf9.sumL_add, Found.Owf20.sumL_const_eq, Found.Owf8.len_allBits, sumL_mulR, eR]

end

end Found.Owf400

#print axioms Found.Owf400.sumL_map
#print axioms Found.Owf400.count_map
#print axioms Found.Owf400.InL_map
#print axioms Found.Owf400.src_count
#print axioms Found.Owf400.src_len
#print axioms Found.Owf400.src_coll
#print axioms Found.Owf400.hash_layer
#print axioms Found.Owf400.split_swap
#print axioms Found.Owf400.hash_layerQ
