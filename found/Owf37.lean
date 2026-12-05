/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 37. found/Owf37 -- padding an injective function with fresh bits keeps it
  injective, so the hash of (f(x), u) for uniform u is close to uniform (the hybrid source of
  the injective-OWF generator, after the hard-core bits are replaced by uniform bits).

    * tk, dp, tk_dp, len_tk, len_dp: splitting a string after n bits;
    * app_cancel: equal-length prefixes of equal concatenations agree, and so do the suffixes;
    * pad f n w = f (tk n w) ++ dp n w, inj_pad: f injective on n bits gives pad injective on
      n + k bits;
    * lhl_pad: if 2^m * 2^(2e) <= 2^(n+k) then the extractor inequality of Owf36 holds for the
      source pad f n (U_(n+k)) = (f(U_n), U_k).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf36

namespace Found.Owf37

open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf33 (N)
open Found.Owf36 (img InjOn)

def tk : Nat -> List Bool -> List Bool
  | 0, [] => []
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | n + 1, b :: l => b :: tk n l

def dp : Nat -> List Bool -> List Bool
  | 0, [] => []
  | 0, b :: l => b :: l
  | _ + 1, [] => []
  | n + 1, _ :: l => dp n l

theorem tk_dp : forall (n : Nat) (w : List Bool), tk n w ++ dp n w = w
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, b :: l => by
    show b :: (tk n l ++ dp n l) = b :: l
    rw [tk_dp n l]

theorem len_tk : forall (n k : Nat) (w : List Bool), w.length = n + k -> (tk n w).length = n
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | n + 1, k, [], h => by
    have h' : 0 = (n + k) + 1 := by
      rw [Nat.succ_add] at h
      exact h
    exact Nat.noConfusion h'
  | n + 1, k, b :: l, h => by
    have h' : l.length + 1 = (n + k) + 1 := by
      rw [Nat.succ_add] at h
      exact h
    show (tk n l).length + 1 = n + 1
    rw [len_tk n k l (Nat.succ.inj h')]

theorem len_dp : forall (n k : Nat) (w : List Bool), w.length = n + k -> (dp n w).length = k
  | 0, k, [], h => by
    have h2 : 0 = 0 + k := h
    rw [Nat.zero_add] at h2
    exact h2
  | 0, k, b :: l, h => by
    show (b :: l).length = k
    rw [h, Nat.zero_add]
  | n + 1, k, [], h => by
    have h' : 0 = (n + k) + 1 := by
      rw [Nat.succ_add] at h
      exact h
    exact Nat.noConfusion h'
  | n + 1, k, b :: l, h => by
    have h' : l.length + 1 = (n + k) + 1 := by
      rw [Nat.succ_add] at h
      exact h
    exact len_dp n k l (Nat.succ.inj h')

theorem app_cancel : forall (a b c d : List Bool), a.length = b.length -> a ++ c = b ++ d -> a = b /\ c = d
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], _, _, hl, _ => Nat.noConfusion hl
  | x :: a, y :: b, c, d, hl, h => by
    have hxy : x = y := congrArg (fun l => List.headD l false) h
    have ht : a ++ c = b ++ d := congrArg List.tail h
    have ⟨e1, e2⟩ := app_cancel a b c d (Nat.succ.inj hl) ht
    rw [hxy, e1]
    exact ⟨rfl, e2⟩

theorem len_app : forall (a b : List Bool), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app a b, Nat.succ_add]

def pad (f : List Bool -> List Bool) (n : Nat) (w : List Bool) : List Bool := f (tk n w) ++ dp n w

theorem inj_pad (f : List Bool -> List Bool) (n k L : Nat) (hi : InjOn f n)
    (hl : forall x, x.length = n -> (f x).length = L) : InjOn (pad f n) (n + k) := by
  intro w w' hw hw' e
  have ht := len_tk n k w hw
  have ht' := len_tk n k w' hw'
  have hfl : (f (tk n w)).length = (f (tk n w')).length := by
    rw [hl _ ht, hl _ ht']
  have ⟨e1, e2⟩ := app_cancel _ _ _ _ hfl e
  have e3 := hi _ _ ht ht' e1
  rw [← tk_dp n w, ← tk_dp n w', e3, e2]

theorem len_pad (f : List Bool -> List Bool) (n k L : Nat)
    (hl : forall x, x.length = n -> (f x).length = L) :
    forall w, w.length = n + k -> (pad f n w).length = L + k := by
  intro w hw
  show (f (tk n w) ++ dp n w).length = L + k
  rw [len_app, hl _ (len_tk n k w hw), len_dp n k w hw]

/-- Extractor inequality for the source (f(U_n), U_k), f injective on n-bit strings. -/
theorem lhl_pad (f : List Bool -> List Bool) (n k L m e : Nat) (hi : InjOn f n)
    (hl : forall x, x.length = n -> (f x).length = L) (hK : pow2 m * pow2 (2 * e) <= pow2 (n + k))
    (T : List Bool -> List Bool -> Bool) :
    (sumL (fun s => sumL (fun y => bv (T s y) * (N m (img (pad f n) (allBits (n + k))) s y * pow2 m)) (allBits m)) (allBits (m * (L + k))) *
        sumL (fun s => sumL (fun y => bv (T s y) * (N m (img (pad f n) (allBits (n + k))) s y * pow2 m)) (allBits m)) (allBits (m * (L + k))) +
      sumL (fun s => sumL (fun y => bv (T s y) * pow2 (n + k)) (allBits m)) (allBits (m * (L + k))) *
        sumL (fun s => sumL (fun y => bv (T s y) * pow2 (n + k)) (allBits m)) (allBits (m * (L + k)))) *
        pow2 (2 * e) <=
      2 * sumL (fun s => sumL (fun y => bv (T s y) * (N m (img (pad f n) (allBits (n + k))) s y * pow2 m)) (allBits m)) (allBits (m * (L + k))) *
          sumL (fun s => sumL (fun y => bv (T s y) * pow2 (n + k)) (allBits m)) (allBits (m * (L + k))) *
          pow2 (2 * e) +
        (pow2 (m * (L + k)) * pow2 m * pow2 (n + k)) * (pow2 (m * (L + k)) * pow2 m * pow2 (n + k)) :=
  Found.Owf36.lhl_inj (pad f n) (n + k) (L + k) m e (inj_pad f n k L hi hl) (len_pad f n k L hl) hK T

end Found.Owf37

#print axioms Found.Owf37.tk_dp
#print axioms Found.Owf37.len_tk
#print axioms Found.Owf37.len_dp
#print axioms Found.Owf37.app_cancel
#print axioms Found.Owf37.len_app
#print axioms Found.Owf37.inj_pad
#print axioms Found.Owf37.len_pad
#print axioms Found.Owf37.lhl_pad
