/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 373. found/Owf373 -- the seed of the longer hash, rebuilt from the shorter seed and
  the Goldreich--Levin vector (T332, Liu--Pass forward for general one-way functions, C2e (b2) 1).

  The generator shows its hash seed, so the change of seeds of Owf368.sum_sAB must also rebuild
  the seed itself.  jn m x a r interleaves the chunks of a (m bits each) with the bits of r; it
  inverts (sA, sB):
    * td: take k s ++ drop k s = s (by hand);
    * jn, jn_sAB: jn m x (sA m x s) (sB m x s) = s for |s| = (m + 1)|x|;
    * sum_hs: for every F,
        sum_{s in allBits((m+1)|x|)} F s (rT (m+1) x s)
          = sum_{a in allBits(m|x|)} sum_{r in allBits |x|} F (jn m x a r) (rT m x a ++ [<x, r>]).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf372

namespace Found.Owf373

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf8 (sumL)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf368 (hdB sA sB take_succ take_len drop_len len_take len_drop_add mul_succ' rT_succ sum_sAB)

theorem td : forall (k : Nat) (s : List Bool), List.take k s ++ List.drop k s = s
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: t => congrArg (b :: ·) (td k t)

def jn (m : Nat) : List Bool -> List Bool -> List Bool -> List Bool
  | [], _, _ => []
  | _ :: t, a, r => List.take m a ++ (hdB r :: jn m t (List.drop m a) (List.drop 1 r))

theorem cons_app (b : Bool) (u v : List Bool) : (b :: u) ++ v = b :: (u ++ v) := rfl

theorem split_succ (m : Nat) (s : List Bool) (h : m + 1 <= s.length) :
    List.take m s ++ (hdB (List.drop m s) :: List.drop (m + 1) s) = s := by
  have e := td (m + 1) s
  rw [take_succ m s h] at e
  refine Eq.trans ?_ e
  exact (Found.Owf368.app_assoc (List.take m s) [hdB (List.drop m s)] (List.drop (m + 1) s)).symm

theorem jn_sAB (m : Nat) : forall (x s : List Bool), s.length = (m + 1) * x.length ->
    jn m x (sA m x s) (sB m x s) = s
  | [], s, h => by
    have h0 : s.length = 0 := h.trans (Nat.mul_zero _)
    cases s with
    | nil => rfl
    | cons b t => exact Nat.noConfusion h0
  | _ :: t, s, h => by
    have hs : s.length = (m + 1) + (m + 1) * t.length := h.trans (mul_succ' m t.length)
    have h1 : m + 1 <= s.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hs.symm)
    have hm : m <= s.length := Nat.le_trans (Nat.le_succ m) h1
    have hd := len_drop_add (m + 1) s _ hs
    have ih := jn_sAB m t (List.drop (m + 1) s) hd
    have ht : (List.take m s).length = m := len_take m s hm
    have e1 : List.take m (List.take m s ++ sA m t (List.drop (m + 1) s)) = List.take m s := by
      have := take_len (List.take m s) (sA m t (List.drop (m + 1) s))
      rw [ht] at this
      exact this
    have e2 : List.drop m (List.take m s ++ sA m t (List.drop (m + 1) s)) = sA m t (List.drop (m + 1) s) := by
      have := drop_len (List.take m s) (sA m t (List.drop (m + 1) s))
      rw [ht] at this
      exact this
    show List.take m (List.take m s ++ sA m t (List.drop (m + 1) s)) ++
        (hdB (hdB (List.drop m s) :: sB m t (List.drop (m + 1) s)) ::
          jn m t (List.drop m (List.take m s ++ sA m t (List.drop (m + 1) s)))
            (List.drop 1 (hdB (List.drop m s) :: sB m t (List.drop (m + 1) s)))) = s
    rw [e1, e2]
    show List.take m s ++ (hdB (List.drop m s) :: jn m t (sA m t (List.drop (m + 1) s)) (sB m t (List.drop (m + 1) s))) = s
    rw [ih]
    exact split_succ m s h1

theorem sum_hs (m : Nat) (F : List Bool -> List Bool -> Nat) (x : List Bool) :
    sumL (fun s => F s (rT (m + 1) x s)) (allBits ((m + 1) * x.length)) =
      sumL (fun a => sumL (fun r => F (jn m x a r) (rT m x a ++ [ip x r])) (allBits x.length))
        (allBits (m * x.length)) := by
  refine Eq.trans ?_ (sum_sAB m (fun a r => F (jn m x a r) (rT m x a ++ [ip x r])) x)
  refine sumL_congr_mem _ _ _ (fun s hs => ?_)
  have hl : s.length = (m + 1) * x.length := allBits_len _ s hs
  show F s (rT (m + 1) x s) = F (jn m x (sA m x s) (sB m x s)) (rT m x (sA m x s) ++ [ip x (sB m x s)])
  rw [jn_sAB m x s hl, rT_succ m x s hl]

end Found.Owf373

#print axioms Found.Owf373.td
#print axioms Found.Owf373.cons_app
#print axioms Found.Owf373.split_succ
#print axioms Found.Owf373.jn_sAB
#print axioms Found.Owf373.sum_hs
