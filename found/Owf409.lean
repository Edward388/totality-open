/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 409. found/Owf409 -- the light-output event and the output slice (T332, Liu--Pass
  forward for general one-way functions, B6 3).

  The event Q of the counting core is Ev (layer and guess word g0, Owf408) with at most K0 seeds
  per output; the seed slice Sd and the output slice O fix the guess field to g0:
    * tk_app_le, dp_app_le: taking and dropping inside a longer first part;
    * Sd, Oc, Qv;
    * O_Gf: the guess field of Gf f s is the guess field of s (so O (Gf s) = Sd s);
    * qK: every output has at most K0 seeds in Q;
    * q_sd: Q lies in Sd;
    * ev_le: #Ev <= #Q + #{Ev and pre >= K0 + 1}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf408

namespace Found.Owf409

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv count_mono)
open Found.Owf37 (tk dp len_dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf123 (lgC)
open Found.Owf292 (count_or)
open Found.Owf379 (Gf)
open Found.Owf394 (and_l and_r)
open Found.Owf404 (pre)
open Found.Owf408 (Ev)

theorem tk_app_le : forall (k : Nat) (a b : List Bool), k <= a.length -> tk k (a ++ b) = tk k a
  | 0, [], b, _ => by cases b <;> rfl
  | 0, _ :: _, _, _ => rfl
  | _ + 1, [], _, h => Nat.noConfusion (Nat.le_zero.mp h)
  | k + 1, c :: a, b, h => congrArg (c :: ·) (tk_app_le k a b (Nat.le_of_succ_le_succ h))

theorem dp_app_le : forall (k : Nat) (a b : List Bool), k <= a.length -> dp k (a ++ b) = dp k a ++ b
  | 0, [], b, _ => by cases b <;> rfl
  | 0, _ :: _, _, _ => rfl
  | _ + 1, [], _, h => Nat.noConfusion (Nat.le_zero.mp h)
  | k + 1, _ :: a, b, h => dp_app_le k a b (Nat.le_of_succ_le_succ h)

def Sd (n L : Nat) (g0 w : List Bool) : Bool := beqL (tk L (dp ((n + 1) * n) (dp n w))) g0

def Oc (n L : Nat) (g0 o : List Bool) : Bool := beqL (tk L (dp ((n + 1) * n) o)) g0

def Qv (f : List Bool -> List Bool) (lay : List Bool -> Bool) (n L N K0 : Nat) (g0 w : List Bool) : Bool :=
  Ev lay n L g0 w && Nat.ble (pre f N w) K0

section
variable (f : List Bool -> List Bool) (n r1 : Nat) (g0 : List Bool)

theorem O_Gf (s : List Bool) (hs : s.length = n + ((n + 1) * n + (lgC n + r1)))
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Oc n (lgC n) g0 (Gf f s) = Sd n (lgC n) g0 s := by
  have hl : s.length = Nl kI n + (lgC n + r1) := by rw [hs]; exact (Nat.add_assoc _ _ _).symm
  have key : forall a b : List Bool, Gf f s = a ++ b -> Exists fun E => Gf f s = a ++ E :=
    fun a b h => Exists.intro b h
  have ⟨E, hE⟩ := key (dp (nOf (Nl kI) s.length) s) _ rfl
  rw [hl, hn] at hE
  have hd : (dp n s).length = (n + 1) * n + (lgC n + r1) := len_dp n _ s hs
  have hd2 : (dp ((n + 1) * n) (dp n s)).length = lgC n + r1 := len_dp _ _ _ hd
  unfold Oc Sd
  rw [hE, dp_app_le _ _ _ (by rw [hd]; exact Nat.le_add_right _ _),
    tk_app_le _ _ _ (by rw [hd2]; exact Nat.le_add_right _ _)]

theorem qK (lay : List Bool -> Bool) (N K0 : Nat) (y : List Bool) :
    count (fun s => Qv f lay n (lgC n) N K0 g0 s && beqL (Gf f s) y) (allBits N) <= K0 := by
  have h1 : count (fun s => Qv f lay n (lgC n) N K0 g0 s && beqL (Gf f s) y) (allBits N) <=
      count (fun s => Nat.ble (count (fun w' => beqL (Gf f w') y) (allBits N)) K0 && beqL (Gf f s) y) (allBits N) := by
    refine count_mono _ _ (fun s hs => ?_) _
    have hq := and_r _ _ (and_l _ _ hs)
    have hy := and_r _ _ hs
    have e : Gf f s = y := Found.Owf2.beqL_eq _ _ hy
    unfold pre at hq
    rw [e] at hq
    rw [hq, hy]
    rfl
  refine Nat.le_trans h1 ?_
  cases e : Nat.ble (count (fun w' => beqL (Gf f w') y) (allBits N)) K0 with
  | false =>
    exact Nat.le_trans (Nat.le_of_eq (Found.Owf292.count_false (fun s => false && beqL (Gf f s) y) (fun _ => rfl)
      (allBits N))) (Nat.zero_le _)
  | true =>
    exact Nat.le_trans (Nat.le_of_eq (Found.Owf3.count_ext (fun s => true && beqL (Gf f s) y) (fun s => beqL (Gf f s) y)
      (fun _ => rfl) (allBits N))) (Found.Owf48.ble_t _ _ e)

theorem q_sd (lay : List Bool -> Bool) (N K0 : Nat) (w : List Bool) (h : Qv f lay n (lgC n) N K0 g0 w = true) :
    Sd n (lgC n) g0 w = true :=
  and_r _ _ (and_l _ _ h)

theorem ev_le (lay : List Bool -> Bool) (N K0 : Nat) :
    count (Ev lay n (lgC n) g0) (allBits N) <=
      count (Qv f lay n (lgC n) N K0 g0) (allBits N) +
        count (fun w => Ev lay n (lgC n) g0 w && Nat.ble (K0 + 1) (pre f N w)) (allBits N) := by
  refine Nat.le_trans (count_mono _ (fun w => Qv f lay n (lgC n) N K0 g0 w ||
    (Ev lay n (lgC n) g0 w && Nat.ble (K0 + 1) (pre f N w))) (fun w hw => ?_) _) (count_or _ _ _)
  unfold Qv
  rw [hw]
  cases e : Nat.ble (pre f N w) K0 with
  | true => rfl
  | false =>
    rw [Found.Owf126.ble_of_le _ _ (Found.Owf48.ble_f _ _ e)]
    rfl

end

end Found.Owf409

#print axioms Found.Owf409.tk_app_le
#print axioms Found.Owf409.dp_app_le
#print axioms Found.Owf409.O_Gf
#print axioms Found.Owf409.qK
#print axioms Found.Owf409.q_sd
#print axioms Found.Owf409.ev_le
