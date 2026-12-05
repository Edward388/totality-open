/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 342. found/Owf342 -- the two counts behind the forward direction of Liu--Pass in
  average form (T332, 4).

  A program's answers out x on n-bit strings are compared with a value kv x (the shortest
  description length); err x says the answer is not 1^(kv x).  The test T x accepts when the
  answer has length at most N.  Where the answer is right, T x is "kv x <= N".  So
    * cnt_U: #T <= #err + #(kv <= N) on n-bit strings;
    * cnt_G: for G injective on N-bit seeds with kv (G s) <= N, 2^N <= #(T o G) + #err
      (Owf340.inj_count);
    * cnt_U_kOf: with kv = kOf R N, #T <= #err + 2^(N+1) (Owf341.short_count).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf341

namespace Found.Owf342

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL count_all)
open Found.Owf2 (beqL_eq count_mono)
open Found.Owf36 (InjOn)
open Found.Owf147 (tr_len)
open Found.Owf292 (kOf count_or)

section
variable (N : Nat) (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool))

def okB (x : List Bool) : Bool :=
  match out x with
  | some y => beqL y (tr (kv x))
  | none => false

def errB (x : List Bool) : Bool := !(okB kv out x)

def tB (x : List Bool) : Bool :=
  match out x with
  | some y => Nat.ble y.length N
  | none => false

theorem t_ok (x : List Bool) (h : okB kv out x = true) : tB N out x = Nat.ble (kv x) N := by
  unfold okB at h
  unfold tB
  cases e : out x with
  | none =>
    rw [e] at h
    cases h
  | some y =>
    rw [e] at h
    rw [beqL_eq y _ h]
    show Nat.ble (tr (kv x)).length N = Nat.ble (kv x) N
    rw [tr_len]

theorem t_or (x : List Bool) : tB N out x = true -> (errB kv out x || Nat.ble (kv x) N) = true := by
  intro h
  unfold errB
  cases e : okB kv out x with
  | false => rfl
  | true =>
    rw [t_ok N kv out x e] at h
    show Nat.ble (kv x) N = true
    exact h

theorem cnt_U (n : Nat) :
    count (tB N out) (allBits n) <= count (errB kv out) (allBits n) + count (fun x => Nat.ble (kv x) N) (allBits n) :=
  Nat.le_trans (count_mono _ _ (t_or N kv out) (allBits n)) (count_or _ _ (allBits n))

theorem cnt_G (n : Nat) (G : List Bool -> List Bool) (hl : forall s, s.length = N -> (G s).length = n)
    (hi : InjOn G N) (hk : forall s, s.length = N -> kv (G s) <= N) :
    pow2 N <= count (fun s => tB N out (G s)) (allBits N) + count (errB kv out) (allBits n) := by
  have hall : count (fun s => tB N out (G s) || errB kv out (G s)) (allBits N) = pow2 N :=
    count_all N _ (fun s hs => by
      unfold errB
      cases e : okB kv out (G s) with
      | false => cases tB N out (G s) <;> rfl
      | true =>
        rw [t_ok N kv out (G s) e, Found.Owf126.ble_of_le _ _ (hk s hs)]
        rfl)
  rw [<- hall]
  exact Nat.le_trans (count_or _ _ (allBits N))
    (Nat.add_le_add_left (Found.Owf340.inj_count G N n hl hi (errB kv out)) _)

end

theorem cnt_U_kOf (R : List Bool -> Option (List Bool)) (N n : Nat) (out : List Bool -> Option (List Bool)) :
    count (tB N out) (allBits n) <= count (errB (kOf R N) out) (allBits n) + pow2 (N + 1) :=
  Nat.le_trans (cnt_U N (kOf R N) out n) (Nat.add_le_add_left (Found.Owf341.short_count R N n) _)

end Found.Owf342

#print axioms Found.Owf342.t_ok
#print axioms Found.Owf342.t_or
#print axioms Found.Owf342.cnt_U
#print axioms Found.Owf342.cnt_G
#print axioms Found.Owf342.cnt_U_kOf
