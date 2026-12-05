/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 358. found/Owf358 -- the counting core with a seed event of bounded weight
  (T332, Liu--Pass forward for general one-way functions, C1b).

  The generator need not be injective: on an event Q of the N-bit seeds (c of them) every
  (N + 1)-bit output has at most K preimages.  If G restricted to Q fools the test T at budget 2
  (2 #(Q, T o G) 2^(N+1) 4 <= ... in counting form), the decider errs on at least
  c / (2 (1 + 2K)) strings.
    * fwd_arithW: c <= g + K e, u <= e + P, 8 P g <= 4 u c + 2 P c, c <= P, 1 <= P give
      c <= 2 (1 + 2K) e;
    * cnt_GW: c <= #(Q, T o G) + K #err;
    * fwd_coreW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf357

namespace Found.Owf358

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf292 (hit kOf count_or)
open Found.Owf342 (okB errB)

theorem fwd_arithW (c g u e P K : Nat) (hG : c <= g + K * e) (hU : u <= e + P)
    (hf : 8 * P * g <= 4 * u * c + 2 * P * c) (hc : c <= P) (hP : 1 <= P) : c <= 2 * (1 + 2 * K) * e := by
  have h1 : 8 * P * c <= 8 * P * g + 8 * P * (K * e) := by
    refine Nat.le_trans (Nat.mul_le_mul_left (8 * P) hG) (Nat.le_of_eq ?_)
    lib_nat
  have h2 : 4 * u * c <= 4 * (e + P) * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 4 hU)
  have h3 : 4 * e * c <= 4 * e * P := Nat.mul_le_mul_left _ hc
  have h4 : 6 * P * c + 2 * P * c <= 6 * P * c + (4 * e * P + 8 * P * (K * e)) := by
    have := Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_trans hf (Nat.add_le_add_right h2 _)) _)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this ?_)
    · lib_nat
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_left (Nat.add_le_add_right h3 _) (6 * P * c))
      lib_nat
  have h5 : P * (2 * c) <= P * (2 * (2 * (1 + 2 * K) * e)) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Found.Owf3.add_cancel_le _ _ _ h4) (Nat.le_of_eq ?_))
    · lib_nat
    · lib_nat
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h5 hP) (Nat.succ_pos 1)

section
variable (N : Nat) (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool)) (T : List Bool -> Bool)
  (hT : forall x, okB kv out x = true -> T x = Nat.ble (kv x) N)
include hT

theorem cnt_GW (n K : Nat) (G : List Bool -> List Bool) (Q : List Bool -> Bool)
    (hl : forall s, s.length = N -> (G s).length = n)
    (hK : forall y, count (fun s => Q s && beqL (G s) y) (allBits N) <= K)
    (hk : forall s, s.length = N -> kv (G s) <= N) :
    count Q (allBits N) <= count (fun s => Q s && T (G s)) (allBits N) + K * count (errB kv out) (allBits n) := by
  have hsplit : count Q (allBits N) =
      count (fun s => (Q s && T (G s)) || (Q s && errB kv out (G s))) (allBits N) :=
    Found.Owf3.count_ext_len _ _ _ (fun s hs => by
      unfold errB
      cases eQ : Q s with
      | false => rfl
      | true =>
        cases e : okB kv out (G s) with
        | false => cases T (G s) <;> rfl
        | true =>
          rw [hT (G s) e, Found.Owf126.ble_of_le _ _ (hk s hs)]
          rfl)
  rw [hsplit]
  exact Nat.le_trans (count_or _ _ (allBits N))
    (Nat.add_le_add_left (Found.Owf357.wt_count G N n K Q (errB kv out) hl hK) _)

end

theorem fwd_coreW (R : List Bool -> Option (List Bool)) (N K : Nat) (G : List Bool -> List Bool)
    (Q : List Bool -> Bool) (out : List Bool -> Option (List Bool)) (T : List Bool -> Bool)
    (hT : forall x, okB (kOf R N) out x = true -> T x = Nat.ble (kOf R N x) N)
    (hR : forall x d, x.length = N + 1 -> d.length <= N -> hit R x d = true -> d.length = N /\ G d = x)
    (hG : forall s, s.length = N -> hit R (G s) s = true)
    (hl : forall s, s.length = N -> (G s).length = N + 1)
    (hK : forall y, count (fun s => Q s && beqL (G s) y) (allBits N) <= K)
    (hf : 8 * pow2 N * count (fun s => Q s && T (G s)) (allBits N) <=
      4 * count T (allBits (N + 1)) * count Q (allBits N) + 2 * pow2 N * count Q (allBits N)) :
    count Q (allBits N) <= 2 * (1 + 2 * K) * count (errB (kOf R N) out) (allBits (N + 1)) := by
  have hcG := cnt_GW N (kOf R N) out T hT (N + 1) K G Q hl hK (Found.Owf346.kOf_G R N G hG)
  have hcU := Nat.le_trans (Found.Owf351.cnt_UT N (kOf R N) out T hT (N + 1))
    (Nat.add_le_add_left (Found.Owf351.img_countL R N G hR) _)
  exact fwd_arithW _ _ _ _ _ _ hcG hcU hf (Found.Owf5.count_le_pow _ N) (Found.Owf1.pow2_pos N)

end Found.Owf358

#print axioms Found.Owf358.fwd_arithW
#print axioms Found.Owf358.cnt_GW
#print axioms Found.Owf358.fwd_coreW
