/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 346. found/Owf346 -- the counting core of the forward direction of Liu--Pass in
  average form, for a decoder that answers only on descriptions of length N (T332, 6).

  Let R be a decoder whose hits by descriptions of length at most N are exactly the outputs
  G d of a map G on N-bit strings, with G injective of output length N + 1.  Then at most 2^N
  strings of length N + 1 have a description of length at most N, and every G s has one.  If a
  program's answers out have err wrong answers on (N + 1)-bit strings, the test "the answer
  has length at most N" accepts at least 2^N - err seeds through G and at most err + 2^N
  uniform strings; a generator fooling the test at budget 2 forces 2^N <= 6 err.
    * img_count: #(kOf R N <= N) on (N + 1)-bit strings is at most 2^N;
    * kOf_G: kOf R N (G s) <= N;
    * fwd_arith: P <= cG + e, cU <= e + P, 8 cG <= 4 cU + 2 P give P <= 6 e;
    * fwd_core: the same with the counts of Owf342.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf345

namespace Found.Owf346

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf36 (InjOn)
open Found.Owf292 (hit kOf)
open Found.Owf342 (tB errB)

section
variable (R : List Bool -> Option (List Bool)) (N : Nat) (G : List Bool -> List Bool)

theorem img_count (hR : forall x d, d.length <= N -> hit R x d = true -> d.length = N /\ G d = x) :
    count (fun x => Nat.ble (kOf R N x) N) (allBits (N + 1)) <= pow2 N := by
  have hpre : forall u, Nat.ble (kOf R N u) N = true -> Exists fun s => s.length = N /\ G s = u :=
    fun u hu => by
      have ⟨d, hd, hh⟩ := Found.Owf339.kOf_desc R N u (Found.Owf48.ble_t _ _ hu)
      exact Exists.intro d (hR u d hd hh)
  exact Nat.le_trans (Found.Owf2.image_count G _ N (allBits (N + 1))
    (Found.Owf2.count_le_one (N + 1)) hpre) (Found.Owf5.count_le_pow _ N)

theorem kOf_G (hG : forall s, s.length = N -> hit R (G s) s = true) (s : List Bool) (hs : s.length = N) :
    kOf R N (G s) <= N := by
  have h := Found.Owf339.kOf_le R N (G s) s (hG s hs) (Nat.le_of_eq hs)
  rw [hs] at h
  exact h

end

theorem fwd_arith (P e cG cU : Nat) (hG : P <= cG + e) (hU : cU <= e + P)
    (hf : cG * 2 * (2 + 2) <= cU * (2 + 2) + 2 * P) : P <= 6 * e := by
  have h1 : 8 * P <= 8 * cG + 8 * e := by
    refine Nat.le_trans (Nat.mul_le_mul_left 8 hG) (Nat.le_of_eq ?_)
    lib_nat
  have h2 : 8 * cG <= 4 * cU + 2 * P := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hf (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  have h3 : 4 * cU <= 4 * e + 4 * P := by
    refine Nat.le_trans (Nat.mul_le_mul_left 4 hU) (Nat.le_of_eq ?_)
    lib_nat
  have h5 : 8 * P <= (4 * e + 4 * P + 2 * P) + 8 * e :=
    Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_trans h2 (Nat.add_le_add_right h3 _)) _)
  have h6 : 6 * P + 2 * P <= 6 * P + 2 * (6 * e) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h5 (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  exact Nat.le_of_mul_le_mul_left (Found.Owf3.add_cancel_le _ _ _ h6) (Nat.succ_pos 1)

section
variable (R : List Bool -> Option (List Bool)) (N : Nat) (G : List Bool -> List Bool)
  (out : List Bool -> Option (List Bool))

theorem fwd_core (hR : forall x d, d.length <= N -> hit R x d = true -> d.length = N /\ G d = x)
    (hG : forall s, s.length = N -> hit R (G s) s = true)
    (hl : forall s, s.length = N -> (G s).length = N + 1) (hi : InjOn G N)
    (hf : count (fun s => tB N out (G s)) (allBits N) * 2 * (2 + 2) <=
      count (tB N out) (allBits (N + 1)) * (2 + 2) + pow2 (N + 1)) :
    pow2 N <= 6 * count (errB (kOf R N) out) (allBits (N + 1)) := by
  have hcG := Found.Owf342.cnt_G N (kOf R N) out (N + 1) G hl hi (kOf_G R N G hG)
  have hcU := Nat.le_trans (Found.Owf342.cnt_U N (kOf R N) out (N + 1))
    (Nat.add_le_add_left (img_count R N G hR) _)
  have hp : pow2 (N + 1) = 2 * pow2 N := (Nat.two_mul _).symm
  rw [hp] at hf
  exact fwd_arith _ _ _ _ hcG hcU hf

end

end Found.Owf346

#print axioms Found.Owf346.img_count
#print axioms Found.Owf346.kOf_G
#print axioms Found.Owf346.fwd_arith
#print axioms Found.Owf346.fwd_core
