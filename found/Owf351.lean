/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 351. found/Owf351 -- the counting core for any test that is right where the
  answers are right, and for decoders that hit (N + 1)-bit strings only through G (T332,
  Liu--Pass forward in average form, 11).

  Owf342 and Owf346 used the test tB (answer present and of length at most N).  A program built
  from D computes "the answer, or [] when D does not halt, has length at most N"; it agrees with
  "kv x <= N" wherever the answer is right, which is all the counts use.  The decoder may also
  decode descriptions of other lengths, as long as the (N + 1)-bit strings it hits from
  descriptions of length at most N are hit by G d with |d| = N.
    * cnt_UT, cnt_GT: Owf342.cnt_U, cnt_G for such a test;
    * img_countL: Owf346.img_count with the hypothesis on (N + 1)-bit strings only;
    * fwd_coreT: 2^N <= 6 err from the fooling inequality for the test.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf350

namespace Found.Owf351

open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_all)
open Found.Owf2 (count_mono)
open Found.Owf36 (InjOn)
open Found.Owf292 (hit kOf count_or)
open Found.Owf342 (okB errB)

section
variable (N : Nat) (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool)) (T : List Bool -> Bool)
  (hT : forall x, okB kv out x = true -> T x = Nat.ble (kv x) N)
include hT

theorem t_orT (x : List Bool) : T x = true -> (errB kv out x || Nat.ble (kv x) N) = true := by
  intro h
  unfold errB
  cases e : okB kv out x with
  | false => rfl
  | true =>
    rw [hT x e] at h
    show Nat.ble (kv x) N = true
    exact h

theorem cnt_UT (n : Nat) :
    count T (allBits n) <= count (errB kv out) (allBits n) + count (fun x => Nat.ble (kv x) N) (allBits n) :=
  Nat.le_trans (count_mono _ _ (t_orT N kv out T hT) (allBits n)) (count_or _ _ (allBits n))

theorem cnt_GT (n : Nat) (G : List Bool -> List Bool) (hl : forall s, s.length = N -> (G s).length = n)
    (hi : InjOn G N) (hk : forall s, s.length = N -> kv (G s) <= N) :
    pow2 N <= count (fun s => T (G s)) (allBits N) + count (errB kv out) (allBits n) := by
  have hall : count (fun s => T (G s) || errB kv out (G s)) (allBits N) = pow2 N :=
    count_all N _ (fun s hs => by
      unfold errB
      cases e : okB kv out (G s) with
      | false => cases T (G s) <;> rfl
      | true =>
        rw [hT (G s) e, Found.Owf126.ble_of_le _ _ (hk s hs)]
        rfl)
  rw [<- hall]
  exact Nat.le_trans (count_or _ _ (allBits N))
    (Nat.add_le_add_left (Found.Owf340.inj_count G N n hl hi (errB kv out)) _)

end

section
variable (R : List Bool -> Option (List Bool)) (N : Nat) (G : List Bool -> List Bool)

theorem img_countL (hR : forall x d, x.length = N + 1 -> d.length <= N -> hit R x d = true -> d.length = N /\ G d = x) :
    count (fun x => Nat.ble (kOf R N x) N) (allBits (N + 1)) <= pow2 N := by
  let g : List Bool -> Bool := fun x => Nat.ble (kOf R N x) N && Nat.beq x.length (N + 1)
  have he : count (fun x => Nat.ble (kOf R N x) N) (allBits (N + 1)) = count g (allBits (N + 1)) := by
    rw [<- Found.Owf10.sumL_bv, <- Found.Owf10.sumL_bv]
    refine Found.Owf18.sumL_congr_mem _ _ _ (fun x hx => ?_)
    show Found.Owf2.bv (Nat.ble (kOf R N x) N) = Found.Owf2.bv (Nat.ble (kOf R N x) N && Nat.beq x.length (N + 1))
    rw [allBits_len (N + 1) x hx, Found.Owf316.beq_refl']
    cases Nat.ble (kOf R N x) N <;> rfl
  have hpre : forall u, g u = true -> Exists fun s => s.length = N /\ G s = u := fun u hu => by
    have hu1 : Nat.ble (kOf R N u) N = true := by
      cases e : Nat.ble (kOf R N u) N with
      | true => rfl
      | false =>
        have : g u = false := by
          show (Nat.ble (kOf R N u) N && Nat.beq u.length (N + 1)) = false
          rw [e]
          rfl
        rw [this] at hu
        cases hu
    have hu2 : Nat.beq u.length (N + 1) = true := by
      cases e : Nat.beq u.length (N + 1) with
      | true => rfl
      | false =>
        have : g u = false := by
          show (Nat.ble (kOf R N u) N && Nat.beq u.length (N + 1)) = false
          rw [e]
          cases Nat.ble (kOf R N u) N <;> rfl
        rw [this] at hu
        cases hu
    have ⟨d, hd, hh⟩ := Found.Owf339.kOf_desc R N u (Found.Owf48.ble_t _ _ hu1)
    exact Exists.intro d (hR u d (Found.Pnp2.beq_eq _ _ hu2) hd hh)
  rw [he]
  exact Nat.le_trans (Found.Owf2.image_count G g N (allBits (N + 1))
    (Found.Owf2.count_le_one (N + 1)) hpre) (Found.Owf5.count_le_pow _ N)

theorem fwd_coreT (out : List Bool -> Option (List Bool)) (T : List Bool -> Bool)
    (hT : forall x, okB (kOf R N) out x = true -> T x = Nat.ble (kOf R N x) N)
    (hR : forall x d, x.length = N + 1 -> d.length <= N -> hit R x d = true -> d.length = N /\ G d = x)
    (hG : forall s, s.length = N -> hit R (G s) s = true)
    (hl : forall s, s.length = N -> (G s).length = N + 1) (hi : InjOn G N)
    (hf : count (fun s => T (G s)) (allBits N) * 2 * (2 + 2) <= count T (allBits (N + 1)) * (2 + 2) + pow2 (N + 1)) :
    pow2 N <= 6 * count (errB (kOf R N) out) (allBits (N + 1)) := by
  have hcG := cnt_GT N (kOf R N) out T hT (N + 1) G hl hi (Found.Owf346.kOf_G R N G hG)
  have hcU := Nat.le_trans (cnt_UT N (kOf R N) out T hT (N + 1))
    (Nat.add_le_add_left (img_countL R N G hR) _)
  have hp : pow2 (N + 1) = 2 * pow2 N := (Nat.two_mul _).symm
  rw [hp] at hf
  exact Found.Owf346.fwd_arith _ _ _ _ hcG hcU hf

end

end Found.Owf351

#print axioms Found.Owf351.t_orT
#print axioms Found.Owf351.cnt_UT
#print axioms Found.Owf351.cnt_GT
#print axioms Found.Owf351.img_countL
#print axioms Found.Owf351.fwd_coreT
