/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 368. found/Owf368 -- the linear hash grows by one inner product (T332, Liu--Pass
  forward for general one-way functions, C2e (a)).

  The hash rT (m+1) x s reads one chunk of m + 1 seed bits per bit of x.  Splitting every chunk
  into its first m bits (sA) and its last bit (sB),
      rT (m+1) x s = rT m x (sA m x s) ++ [ip x (sB m x s)],
  so the last hash bit is the Goldreich--Levin bit <x, r> with r = sB m x s, and (sA, sB) runs
  over all pairs of seeds exactly once:
      sum_{s in allBits((m+1)|x|)} F (sA m x s) (sB m x s) = sum_{s'} sum_{r} F s' r.
  So a longer hash is a shorter hash followed by Goldreich--Levin bits.
    * hdB, sA, sB, len_sA, len_sB;
    * app_assoc, app_nil, take_len, drop_len, take_succ, len_take, len_drop_add, xorL_snoc, zs_succ, xb_f;
    * rT_succ: the decomposition;
    * sum_sAB: the change of seeds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf367

namespace Found.Owf368

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL ip)
open Found.Owf20 (zs rT len_rT)
open Found.Owf37 (len_app)

def hdB : List Bool -> Bool
  | [] => false
  | b :: _ => b

def sA (m : Nat) : List Bool -> List Bool -> List Bool
  | [], _ => []
  | _ :: t, s => List.take m s ++ sA m t (List.drop (m + 1) s)

def sB (m : Nat) : List Bool -> List Bool -> List Bool
  | [], _ => []
  | _ :: t, s => hdB (List.drop m s) :: sB m t (List.drop (m + 1) s)

theorem app_assoc : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc a b c)

theorem app_nil : forall (a : List Bool), a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (x :: ·) (app_nil a)

theorem take_len : forall (u v : List Bool), List.take u.length (u ++ v) = u
  | [], _ => rfl
  | a :: u, v => congrArg (a :: ·) (take_len u v)

theorem drop_len : forall (u v : List Bool), List.drop u.length (u ++ v) = v
  | [], _ => rfl
  | _ :: u, v => drop_len u v

theorem take_succ : forall (m : Nat) (s : List Bool), m + 1 <= s.length ->
    List.take (m + 1) s = List.take m s ++ [hdB (List.drop m s)]
  | 0, [], h => absurd h (Nat.not_succ_le_zero 0)
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, b :: s, h => congrArg (b :: ·) (take_succ m s (Nat.le_of_succ_le_succ h))

theorem len_take : forall (m : Nat) (s : List Bool), m <= s.length -> (List.take m s).length = m
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, _ :: s, h => congrArg Nat.succ (len_take m s (Nat.le_of_succ_le_succ h))

theorem len_drop_add : forall (k : Nat) (s : List Bool) (L : Nat), s.length = k + L -> (List.drop k s).length = L
  | 0, s, L, h => h.trans (Nat.zero_add L)
  | k + 1, [], L, h => by
    have : 0 = (k + L) + 1 := h.trans (by generalize k = K; generalize L = M; lib_nat)
    exact Nat.noConfusion this
  | k + 1, _ :: s, L, h => by
    have h' : s.length + 1 = (k + L) + 1 := h.trans (by generalize k = K; generalize L = M; lib_nat)
    exact len_drop_add k s L (Nat.succ.inj h')

theorem xorL_snoc : forall (u v : List Bool) (a b : Bool), u.length = v.length ->
    xorL (u ++ [a]) (v ++ [b]) = xorL u v ++ [xb a b]
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | c :: u, d :: v, a, b, h => congrArg (xb c d :: ·) (xorL_snoc u v a b (Nat.succ.inj h))

theorem zs_succ : forall m, zs (m + 1) = zs m ++ [false]
  | 0 => rfl
  | m + 1 => congrArg (false :: ·) (zs_succ m)

theorem xb_f (b : Bool) : xb false b = b := by
  cases b <;> rfl

theorem mul_succ' (m k : Nat) : (m + 1) * (k + 1) = (m + 1) + (m + 1) * k := by
  generalize m + 1 = M
  lib_nat

theorem len_sA (m : Nat) : forall (x s : List Bool), s.length = (m + 1) * x.length -> (sA m x s).length = m * x.length
  | [], _, _ => (Nat.mul_zero m).symm
  | _ :: t, s, h => by
    have hs : s.length = (m + 1) + (m + 1) * t.length := h.trans (mul_succ' m t.length)
    have h1 : m <= s.length := Nat.le_trans (Nat.le_succ m) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hs.symm))
    show (List.take m s ++ sA m t (List.drop (m + 1) s)).length = m * (t.length + 1)
    rw [len_app, len_take m s h1, len_sA m t _ (len_drop_add (m + 1) s _ hs), Nat.mul_succ, Nat.add_comm]

theorem len_sB (m : Nat) : forall (x s : List Bool), s.length = (m + 1) * x.length -> (sB m x s).length = x.length
  | [], _, _ => rfl
  | _ :: t, s, h => by
    have hs : s.length = (m + 1) + (m + 1) * t.length := h.trans (mul_succ' m t.length)
    show (hdB (List.drop m s) :: sB m t (List.drop (m + 1) s)).length = t.length + 1
    exact congrArg Nat.succ (len_sB m t _ (len_drop_add (m + 1) s _ hs))

theorem rT_succ (m : Nat) : forall (x s : List Bool), s.length = (m + 1) * x.length ->
    rT (m + 1) x s = rT m x (sA m x s) ++ [ip x (sB m x s)]
  | [], _, _ => zs_succ m
  | b :: t, s, h => by
    have hs : s.length = (m + 1) + (m + 1) * t.length := h.trans (mul_succ' m t.length)
    have h1 : m + 1 <= s.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hs.symm)
    have hm : m <= s.length := Nat.le_trans (Nat.le_succ m) h1
    have hd := len_drop_add (m + 1) s _ hs
    have ih := rT_succ m t (List.drop (m + 1) s) hd
    have hA := len_sA m t (List.drop (m + 1) s) hd
    have ht : (List.take m s).length = m := len_take m s hm
    have e1 : List.take m (List.take m s ++ sA m t (List.drop (m + 1) s)) = List.take m s := by
      have := take_len (List.take m s) (sA m t (List.drop (m + 1) s))
      rw [ht] at this
      exact this
    have e2 : List.drop m (List.take m s ++ sA m t (List.drop (m + 1) s)) = sA m t (List.drop (m + 1) s) := by
      have := drop_len (List.take m s) (sA m t (List.drop (m + 1) s))
      rw [ht] at this
      exact this
    have hr : (rT m t (sA m t (List.drop (m + 1) s))).length = m := len_rT m t _ hA
    cases b with
    | true =>
      show xorL (List.take (m + 1) s) (rT (m + 1) t (List.drop (m + 1) s)) =
        xorL (List.take m (List.take m s ++ sA m t (List.drop (m + 1) s)))
          (rT m t (List.drop m (List.take m s ++ sA m t (List.drop (m + 1) s)))) ++
        [xb (true && hdB (List.drop m s)) (ip t (sB m t (List.drop (m + 1) s)))]
      rw [take_succ m s h1, ih, e1, e2, xorL_snoc _ _ _ _ (ht.trans hr.symm)]
      rfl
    | false =>
      show rT (m + 1) t (List.drop (m + 1) s) =
        rT m t (List.drop m (List.take m s ++ sA m t (List.drop (m + 1) s))) ++
        [xb (false && hdB (List.drop m s)) (ip t (sB m t (List.drop (m + 1) s)))]
      rw [ih, e2]
      show _ = _ ++ [xb false _]
      rw [xb_f]

theorem one_bit (c : List Bool) (hc : InL c (allBits 1)) : c = [hdB c] := by
  cases c with
  | nil =>
    have := allBits_len 1 [] hc
    exact Nat.noConfusion this
  | cons b r =>
    cases r with
    | nil => rfl
    | cons b' r' =>
      have := allBits_len 1 _ hc
      exact Nat.noConfusion (Nat.succ.inj this)

theorem sum_sAB (m : Nat) (F : List Bool -> List Bool -> Nat) : forall x : List Bool,
    sumL (fun s => F (sA m x s) (sB m x s)) (allBits ((m + 1) * x.length)) =
      sumL (fun s' => sumL (fun r => F s' r) (allBits x.length)) (allBits (m * x.length))
  | [] => by
    show 0 + F [] [] = 0 + (0 + F [] [])
    rw [Nat.zero_add (F [] [])]
    exact (Nat.zero_add _).symm
  | b :: t => by
    have ih := fun G => sum_sAB m G t
    show sumL (fun s => F (List.take m s ++ sA m t (List.drop (m + 1) s)) (hdB (List.drop m s) :: sB m t (List.drop (m + 1) s)))
        (allBits ((m + 1) * (t.length + 1))) =
      sumL (fun s' => sumL (fun r => F s' r) (allBits (t.length + 1))) (allBits (m * (t.length + 1)))
    rw [mul_succ' m t.length, Found.Owf21.sumL_split]
    have eu : forall u, InL u (allBits (m + 1)) -> forall v,
        F (List.take m (u ++ v) ++ sA m t (List.drop (m + 1) (u ++ v)))
          (hdB (List.drop m (u ++ v)) :: sB m t (List.drop (m + 1) (u ++ v))) =
        F (List.take m u ++ sA m t v) (hdB (List.drop m u) :: sB m t v) := by
      intro u hu v
      have hl : u.length = m + 1 := allBits_len _ u hu
      have d1 : List.drop (m + 1) (u ++ v) = v := by
        have := drop_len u v
        rw [hl] at this
        exact this
      have hu' : u = List.take m u ++ [hdB (List.drop m u)] := by
        have t1 := take_succ m u (Nat.le_of_eq hl.symm)
        have t2 : List.take (m + 1) u = u := by
          have := take_len u []
          rw [hl, app_nil] at this
          exact this
        exact t2.symm.trans t1
      have htk : (List.take m u).length = m := len_take m u (Nat.le_trans (Nat.le_succ m) (Nat.le_of_eq hl.symm))
      have huv : u ++ v = List.take m u ++ ([hdB (List.drop m u)] ++ v) :=
        (congrArg (· ++ v) hu').trans (app_assoc _ _ _)
      have t3 : List.take m (u ++ v) = List.take m u := by
        rw [huv]
        have := take_len (List.take m u) ([hdB (List.drop m u)] ++ v)
        rw [htk] at this
        exact this
      have t4 : List.drop m (u ++ v) = hdB (List.drop m u) :: v := by
        rw [huv]
        have := drop_len (List.take m u) ([hdB (List.drop m u)] ++ v)
        rw [htk] at this
        exact this
      rw [d1, t3, t4]
      rfl
    rw [sumL_congr_mem _ _ _ (fun u hu => sumL_congr _ _ (eu u hu) _)]
    have e3 : forall u, sumL (fun v => F (List.take m u ++ sA m t v) (hdB (List.drop m u) :: sB m t v))
        (allBits ((m + 1) * t.length)) =
        sumL (fun s' => sumL (fun r => F (List.take m u ++ s') (hdB (List.drop m u) :: r)) (allBits t.length))
          (allBits (m * t.length)) :=
      fun u => ih (fun a c => F (List.take m u ++ a) (hdB (List.drop m u) :: c))
    rw [sumL_congr _ _ e3, Found.Owf21.sumL_split 1 m]
    have e4 : forall u1, InL u1 (allBits m) -> forall c, InL c (allBits 1) ->
        sumL (fun s' => sumL (fun r => F (List.take m (u1 ++ c) ++ s') (hdB (List.drop m (u1 ++ c)) :: r))
          (allBits t.length)) (allBits (m * t.length)) =
        sumL (fun s' => sumL (fun r => F (u1 ++ s') (c ++ r)) (allBits t.length)) (allBits (m * t.length)) := by
      intro u1 hu1 c hc
      have hl : u1.length = m := allBits_len _ u1 hu1
      have t5 : List.take m (u1 ++ c) = u1 := by
        have := take_len u1 c
        rw [hl] at this
        exact this
      have t6 : List.drop m (u1 ++ c) = c := by
        have := drop_len u1 c
        rw [hl] at this
        exact this
      rw [t5, t6]
      refine sumL_congr _ _ (fun s' => sumL_congr _ _ (fun r => ?_) _) _
      rw [one_bit c hc]
      rfl
    rw [sumL_congr_mem _ _ _ (fun u1 hu1 => sumL_congr_mem _ _ _ (fun c hc => e4 u1 hu1 c hc))]
    have hidx : m * (t.length + 1) = m + m * t.length := by
      generalize t.length = K
      lib_nat
    rw [hidx, Found.Owf21.sumL_split (m * t.length) m]
    refine sumL_congr _ _ (fun u1 => ?_) _
    rw [sumL_swap (fun c s' => sumL (fun r => F (u1 ++ s') (c ++ r)) (allBits t.length))]
    refine sumL_congr _ _ (fun s' => ?_) _
    have hidx2 : t.length + 1 = 1 + t.length := Nat.add_comm _ _
    rw [hidx2, Found.Owf21.sumL_split t.length 1]

end Found.Owf368

#print axioms Found.Owf368.app_assoc
#print axioms Found.Owf368.app_nil
#print axioms Found.Owf368.take_len
#print axioms Found.Owf368.drop_len
#print axioms Found.Owf368.take_succ
#print axioms Found.Owf368.len_take
#print axioms Found.Owf368.len_drop_add
#print axioms Found.Owf368.xorL_snoc
#print axioms Found.Owf368.zs_succ
#print axioms Found.Owf368.xb_f
#print axioms Found.Owf368.mul_succ'
#print axioms Found.Owf368.len_sA
#print axioms Found.Owf368.len_sB
#print axioms Found.Owf368.rT_succ
#print axioms Found.Owf368.one_bit
#print axioms Found.Owf368.sum_sAB
