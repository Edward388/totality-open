/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 58. found/Owf58 -- the seeded function of a regular f on every input length, with a
  self-delimiting output.

    * rT_app: the hash only reads the first k |t| seed bits;
    * ones, ones_cancel: a unary length marker 1^n 0 is read back uniquely;
    * Nl kf n = n + (kf n + 1) n: the shortest input for index n;
    * Freg f kf w = 1^n 0 ++ s ++ f x ++ h_s(x) with n = nOf (Nl kf) |w|, x the first n bits of w
      and s the rest (at least (kf n + 1) n bits);
    * Freg_dec: Freg w' = Freg w gives the same index n, the same seed s and, for x and x' of
      length n, f x' = f x and h_s x' = h_s x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf57

namespace Found.Owf58

open Found.Owf20 (rT len_rT)
open Found.Owf37 (tk dp len_tk len_dp app_cancel len_app)
open Found.Owf48 (nOf)

theorem rT_app (k : Nat) : forall (t s0 s1 : List Bool), s0.length = k * t.length -> rT k t (s0 ++ s1) = rT k t s0
  | [], _, _, _ => rfl
  | true :: t, s0, s1, h => by
    have hk : k <= s0.length := by rw [h]; exact Nat.le_add_left k (k * t.length)
    have hd : (List.drop k s0).length = k * t.length := Found.Owf13.len_drop k s0 _ (Eq.trans h (Nat.add_comm _ _))
    show Found.Owf19.xorL (List.take k (s0 ++ s1)) (rT k t (List.drop k (s0 ++ s1))) =
      Found.Owf19.xorL (List.take k s0) (rT k t (List.drop k s0))
    rw [Found.Owf13.take_app_le k s0 s1 hk, Found.Owf13.drop_app_le k s0 s1 hk, rT_app k t _ s1 hd]
  | false :: t, s0, s1, h => by
    have hk : k <= s0.length := by rw [h]; exact Nat.le_add_left k (k * t.length)
    have hd : (List.drop k s0).length = k * t.length := Found.Owf13.len_drop k s0 _ (Eq.trans h (Nat.add_comm _ _))
    show rT k t (List.drop k (s0 ++ s1)) = rT k t (List.drop k s0)
    rw [Found.Owf13.drop_app_le k s0 s1 hk, rT_app k t _ s1 hd]

def ones : Nat -> List Bool
  | 0 => []
  | n + 1 => true :: ones n

theorem ones_cancel : forall (a b : Nat) (u v : List Bool), ones a ++ false :: u = ones b ++ false :: v -> a = b /\ u = v
  | 0, 0, u, v, h => ⟨rfl, congrArg List.tail h⟩
  | 0, _ + 1, _, _, h => Bool.noConfusion (congrArg (fun l => List.headD l false) h)
  | _ + 1, 0, _, _, h => Bool.noConfusion (congrArg (fun l => List.headD l false) h)
  | a + 1, b + 1, u, v, h => by
    have ⟨e1, e2⟩ := ones_cancel a b u v (congrArg List.tail h)
    exact ⟨congrArg Nat.succ e1, e2⟩

def Nl (kf : Nat -> Nat) (n : Nat) : Nat := n + (kf n + 1) * n

def Freg (f : List Bool -> List Bool) (kf : Nat -> Nat) (w : List Bool) : List Bool :=
  ones (nOf (Nl kf) w.length) ++ false ::
    (dp (nOf (Nl kf) w.length) w ++
      (f (tk (nOf (Nl kf) w.length) w) ++
        rT (kf (nOf (Nl kf) w.length) + 1) (tk (nOf (Nl kf) w.length) w) (dp (nOf (Nl kf) w.length) w)))

theorem len_rT_ge (k : Nat) : forall (t s : List Bool), k * t.length <= s.length -> (rT k t s).length = k
  | [], _, _ => Found.Owf20.len_zs k
  | true :: t, s, h => by
    have hk : k <= s.length := Nat.le_trans (Nat.le_add_left k (k * t.length)) h
    have ⟨m, hm⟩ := Found.Owf10.exists_add k s.length hk
    have hd : (List.drop k s).length = m := Found.Owf13.len_drop k s m hm.symm
    have hd' : k * t.length <= (List.drop k s).length := by
      rw [hd]
      have h2 : k + k * t.length <= k + m := by
        rw [hm]
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) h
      exact Found.Owf3.add_cancel_le k _ _ h2
    show (Found.Owf19.xorL (List.take k s) (rT k t (List.drop k s))).length = k
    rw [Found.Owf19.len_xorL _ _ (Eq.trans (Found.Owf15.len_take_le k s hk) (len_rT_ge k t _ hd').symm)]
    exact len_rT_ge k t _ hd'
  | false :: t, s, h => by
    have hk : k <= s.length := Nat.le_trans (Nat.le_add_left k (k * t.length)) h
    have ⟨m, hm⟩ := Found.Owf10.exists_add k s.length hk
    have hd : (List.drop k s).length = m := Found.Owf13.len_drop k s m hm.symm
    have hd' : k * t.length <= (List.drop k s).length := by
      rw [hd]
      have h2 : k + k * t.length <= k + m := by
        rw [hm]
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) h
      exact Found.Owf3.add_cancel_le k _ _ h2
    exact len_rT_ge k t _ hd'

theorem add_rcancel (a b c : Nat) (h : a + c = b + c) : a = b :=
  Nat.le_antisymm
    (Found.Owf3.add_cancel_le c a b (by rw [Nat.add_comm c a, Nat.add_comm c b]; exact Nat.le_of_eq h))
    (Found.Owf3.add_cancel_le c b a (by rw [Nat.add_comm c a, Nat.add_comm c b]; exact Nat.le_of_eq h.symm))

/-- Decoding: equal outputs give the same seed, equal images and equal hashes. -/
theorem Freg_dec (f : List Bool -> List Bool) (kf Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (w w' : List Bool) (n r r' : Nat)
    (hw : w.length = n + r) (hw' : w'.length = n + r')
    (hn : nOf (Nl kf) w.length = n) (hn' : nOf (Nl kf) w'.length = n)
    (hr : (kf n + 1) * n <= r) (hr' : (kf n + 1) * n <= r')
    (he : Freg f kf w' = Freg f kf w) :
    dp n w' = dp n w /\ f (tk n w') = f (tk n w) /\
      rT (kf n + 1) (tk n w') (dp n w') = rT (kf n + 1) (tk n w) (dp n w) := by
  unfold Freg at he
  rw [hn, hn'] at he
  have ⟨_, e2⟩ := ones_cancel n n _ _ he
  have hx := len_tk n r w hw
  have hx' := len_tk n r' w' hw'
  have hs := len_dp n r w hw
  have hs' := len_dp n r' w' hw'
  have hh : (rT (kf n + 1) (tk n w) (dp n w)).length = kf n + 1 := len_rT_ge _ _ _ (by rw [hs, hx]; exact hr)
  have hh' : (rT (kf n + 1) (tk n w') (dp n w')).length = kf n + 1 := len_rT_ge _ _ _ (by rw [hs', hx']; exact hr')
  have hlen : (f (tk n w') ++ rT (kf n + 1) (tk n w') (dp n w')).length =
      (f (tk n w) ++ rT (kf n + 1) (tk n w) (dp n w)).length := by
    rw [len_app, len_app, hlf n _ hx', hlf n _ hx, hh, hh']
  have htot := congrArg List.length e2
  rw [len_app, len_app (dp n w), hlen] at htot
  have ⟨es, er⟩ := app_cancel _ _ _ _ (add_rcancel _ _ _ htot) e2
  have hfl : (f (tk n w')).length = (f (tk n w)).length := by rw [hlf n _ hx', hlf n _ hx]
  have ⟨ef, eh⟩ := app_cancel _ _ _ _ hfl er
  exact ⟨es, ef, eh⟩

end Found.Owf58

#print axioms Found.Owf58.rT_app
#print axioms Found.Owf58.ones_cancel
#print axioms Found.Owf58.len_rT_ge
#print axioms Found.Owf58.add_rcancel
#print axioms Found.Owf58.Freg_dec
