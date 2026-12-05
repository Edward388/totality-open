/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 407. found/Owf407 -- the counting core on a slice of outputs (T332, Liu--Pass
  forward for general one-way functions, B6 1).

  The generator output carries the guess word, so on the event (guess = K) the outputs lie in
  the slice O of (N + 1)-bit strings with that guess field, and the seeds in the slice Sd.  If
  G maps Sd into O and every seed with output in O lies in Sd, the counting core Owf358 holds
  with the uniform count of T taken on O and the seed count P = #Sd:
    * img_countS: #{x in O : kOf x <= N} <= #Sd;
    * cnt_UTS: #(O and T) <= #err + #{x in O : kv x <= N};
    * fwd_coreS: if 8 P #(Q, T o G) <= 4 #(O, T) #Q + 2 P #Q then #Q <= 2 (1 + 2K) #err.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf406

namespace Found.Owf407

open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (count_mono)
open Found.Owf292 (hit kOf count_or)
open Found.Owf342 (okB errB)
open Found.Owf394 (and_l and_r)

theorem cnt_UTS (N : Nat) (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool)) (T : List Bool -> Bool)
    (hT : forall x, okB kv out x = true -> T x = Nat.ble (kv x) N) (O : List Bool -> Bool) (n : Nat) :
    count (fun x => O x && T x) (allBits n) <=
      count (errB kv out) (allBits n) + count (fun x => O x && Nat.ble (kv x) N) (allBits n) := by
  refine Nat.le_trans (count_mono _ (fun x => errB kv out x || (O x && Nat.ble (kv x) N)) (fun x hx => ?_) _)
    (count_or _ _ _)
  have hO := and_l _ _ hx
  have h1 := Found.Owf351.t_orT N kv out T hT x (and_r _ _ hx)
  rw [hO]
  exact h1

section
variable (R : List Bool -> Option (List Bool)) (N : Nat) (G : List Bool -> List Bool)

theorem img_countS (O Sd : List Bool -> Bool)
    (hR : forall x d, x.length = N + 1 -> d.length <= N -> hit R x d = true -> d.length = N /\ G d = x)
    (hSO : forall s, s.length = N -> O (G s) = true -> Sd s = true) :
    count (fun x => O x && Nat.ble (kOf R N x) N) (allBits (N + 1)) <= count Sd (allBits N) := by
  let g : List Bool -> Bool := fun x => O x && (Nat.ble (kOf R N x) N && Nat.beq x.length (N + 1))
  have he : count (fun x => O x && Nat.ble (kOf R N x) N) (allBits (N + 1)) = count g (allBits (N + 1)) := by
    refine Found.Owf3.count_ext_len _ _ _ (fun x hx => ?_)
    show (O x && Nat.ble (kOf R N x) N) = (O x && (Nat.ble (kOf R N x) N && Nat.beq x.length (N + 1)))
    rw [hx, Found.Owf316.beq_refl']
    cases O x <;> cases Nat.ble (kOf R N x) N <;> rfl
  have hpre : forall u, g u = true -> Exists fun s => s.length = N /\ G s = u := fun u hu => by
    have hu1 : Nat.ble (kOf R N u) N = true := and_l _ _ (and_r _ _ hu)
    have hu2 : Nat.beq u.length (N + 1) = true := and_r _ _ (and_r _ _ hu)
    have ⟨d, hd, hh⟩ := Found.Owf339.kOf_desc R N u (Found.Owf48.ble_t _ _ hu1)
    exact Exists.intro d (hR u d (Found.Pnp2.beq_eq _ _ hu2) hd hh)
  rw [he]
  refine Nat.le_trans (Found.Owf2.image_count G g N (allBits (N + 1)) (Found.Owf2.count_le_one (N + 1)) hpre) ?_
  exact Found.Owf18.count_mono_len N _ _ (fun s hs h => hSO s hs (and_l _ _ h))

theorem fwd_coreS (out : List Bool -> Option (List Bool)) (K : Nat) (Q O Sd T : List Bool -> Bool)
    (hT : forall x, okB (kOf R N) out x = true -> T x = Nat.ble (kOf R N x) N)
    (hR : forall x d, x.length = N + 1 -> d.length <= N -> hit R x d = true -> d.length = N /\ G d = x)
    (hG : forall s, s.length = N -> hit R (G s) s = true)
    (hl : forall s, s.length = N -> (G s).length = N + 1)
    (hK : forall y, count (fun s => Q s && beqL (G s) y) (allBits N) <= K)
    (hSO : forall s, s.length = N -> O (G s) = true -> Sd s = true)
    (hQS : forall s, Q s = true -> Sd s = true) (hP : 1 <= count Sd (allBits N))
    (hf : 8 * count Sd (allBits N) * count (fun s => Q s && T (G s)) (allBits N) <=
      4 * count (fun x => O x && T x) (allBits (N + 1)) * count Q (allBits N) +
        2 * count Sd (allBits N) * count Q (allBits N)) :
    count Q (allBits N) <= 2 * (1 + 2 * K) * count (errB (kOf R N) out) (allBits (N + 1)) := by
  have hcG := Found.Owf358.cnt_GW N (kOf R N) out T hT (N + 1) K G Q hl hK (Found.Owf346.kOf_G R N G hG)
  have hcU := Nat.le_trans (cnt_UTS N (kOf R N) out T hT O (N + 1))
    (Nat.add_le_add_left (img_countS R N G O Sd hR hSO) _)
  exact Found.Owf358.fwd_arithW _ _ _ _ _ _ hcG hcU hf (count_mono Q Sd hQS (allBits N)) hP

end

end Found.Owf407

#print axioms Found.Owf407.cnt_UTS
#print axioms Found.Owf407.img_countS
#print axioms Found.Owf407.fwd_coreS
