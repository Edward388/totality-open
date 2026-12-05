/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 374. found/Owf374 -- the iterated seed split for the next-bit hybrids
  (T332, Liu--Pass forward for general one-way functions, C2e (b2) 2).

  The generator's hash seed h has (m + i)|x| bits in chunks of m + i.  The hybrid with m real
  hash bits reads the projection PA m i h (drop the last bit of every chunk i times); JA rebuilds
  h from the projection and i vectors of |x| bits, and the sum over h is the sum over these:
    * dl1, sA_jn: sA (jn a r) = a and sB (jn a r) = r;
    * len_jn, sum_jn: sum_s G s = sum_a sum_r G (jn a r);
    * PA, JA, len_JA, PA_JA: PA m i (JA m i a R) = a;
    * PB_JA: the (m+1)-st bit vector, sB m x (PA (m+1) i (JA m (i+1) a R)) = take |x| R;
    * sum_JA: sum_{h in allBits((m+i)|x|)} G h = sum_a sum_{R in allBits(i|x|)} G (JA m i a R).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf373

namespace Found.Owf374

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf8 (sumL)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf37 (len_app)
open Found.Owf368 (hdB sA sB take_len drop_len len_take len_drop_add mul_succ' sum_sAB)
open Found.Owf373 (td jn jn_sAB)

theorem dl1 : forall (u : List Bool) (c : Bool) (v : List Bool), List.drop (u.length + 1) (u ++ c :: v) = v
  | [], _, _ => rfl
  | _ :: u, c, v => dl1 u c v

theorem sA_jn (m : Nat) : forall (x a r : List Bool), a.length = m * x.length -> r.length = x.length ->
    sA m x (jn m x a r) = a /\ sB m x (jn m x a r) = r
  | [], a, r, ha, hr => by
    have h0 : a.length = 0 := ha.trans (Nat.mul_zero m)
    cases a with
    | cons _ _ => exact Nat.noConfusion h0
    | nil =>
      cases r with
      | cons _ _ => exact Nat.noConfusion hr
      | nil => exact And.intro rfl rfl
  | _ :: t, a, r, ha, hr => by
    cases r with
    | nil => exact Nat.noConfusion hr
    | cons c r' =>
      have hr' : r'.length = t.length := Nat.succ.inj hr
      have ha' : a.length = m + m * t.length := ha.trans (Nat.mul_succ m t.length |>.trans (Nat.add_comm _ _))
      have hm : m <= a.length := Nat.le_trans (Nat.le_add_right m _) (Nat.le_of_eq ha'.symm)
      have ht : (List.take m a).length = m := len_take m a hm
      have hd : (List.drop m a).length = m * t.length := len_drop_add m a _ ha'
      have ih := sA_jn m t (List.drop m a) r' hd hr'
      have e1 : List.take m (List.take m a ++ (c :: jn m t (List.drop m a) r')) = List.take m a := by
        have := take_len (List.take m a) (c :: jn m t (List.drop m a) r')
        rw [ht] at this
        exact this
      have e2 : List.drop m (List.take m a ++ (c :: jn m t (List.drop m a) r')) = c :: jn m t (List.drop m a) r' := by
        have := drop_len (List.take m a) (c :: jn m t (List.drop m a) r')
        rw [ht] at this
        exact this
      have e3 : List.drop (m + 1) (List.take m a ++ (c :: jn m t (List.drop m a) r')) = jn m t (List.drop m a) r' := by
        have := dl1 (List.take m a) c (jn m t (List.drop m a) r')
        rw [ht] at this
        exact this
      have hj : jn m (true :: t) a (c :: r') = List.take m a ++ (c :: jn m t (List.drop m a) r') := rfl
      refine And.intro ?_ ?_
      · show List.take m (jn m (true :: t) a (c :: r')) ++ sA m t (List.drop (m + 1) (jn m (true :: t) a (c :: r'))) = a
        rw [hj, e1, e3, ih.1]
        exact td m a
      · show hdB (List.drop m (jn m (true :: t) a (c :: r'))) :: sB m t (List.drop (m + 1) (jn m (true :: t) a (c :: r'))) = c :: r'
        rw [hj, e2, e3, ih.2]
        rfl

theorem len_jn (m : Nat) : forall (x a r : List Bool), a.length = m * x.length -> r.length = x.length ->
    (jn m x a r).length = (m + 1) * x.length
  | [], _, _, _, _ => rfl
  | _ :: t, a, r, ha, hr => by
    cases r with
    | nil => exact Nat.noConfusion hr
    | cons c r' =>
      have hr' : r'.length = t.length := Nat.succ.inj hr
      have ha' : a.length = m + m * t.length := ha.trans (Nat.mul_succ m t.length |>.trans (Nat.add_comm _ _))
      have hm : m <= a.length := Nat.le_trans (Nat.le_add_right m _) (Nat.le_of_eq ha'.symm)
      have ht : (List.take m a).length = m := len_take m a hm
      have hd : (List.drop m a).length = m * t.length := len_drop_add m a _ ha'
      show (List.take m a ++ (c :: jn m t (List.drop m a) r')).length = (m + 1) * (t.length + 1)
      rw [len_app, ht]
      show m + ((jn m t (List.drop m a) r').length + 1) = (m + 1) * (t.length + 1)
      rw [len_jn m t _ _ hd hr', mul_succ' m t.length]
      exact (Nat.succ_add m _).symm

theorem sum_jn (m : Nat) (G : List Bool -> Nat) (x : List Bool) :
    sumL G (allBits ((m + 1) * x.length)) =
      sumL (fun a => sumL (fun r => G (jn m x a r)) (allBits x.length)) (allBits (m * x.length)) := by
  refine Eq.trans ?_ (sum_sAB m (fun a r => G (jn m x a r)) x)
  refine sumL_congr_mem _ _ _ (fun s hs => ?_)
  show G s = G (jn m x (sA m x s) (sB m x s))
  rw [jn_sAB m x s (allBits_len _ s hs)]

def PA (m : Nat) : Nat -> List Bool -> List Bool -> List Bool
  | 0, _, h => h
  | i + 1, x, h => sA m x (PA (m + 1) i x h)

def JA (m : Nat) : Nat -> List Bool -> List Bool -> List Bool -> List Bool
  | 0, _, a, _ => a
  | i + 1, x, a, R => JA (m + 1) i x (jn m x a (List.take x.length R)) (List.drop x.length R)

theorem len_tk (R : List Bool) (n i : Nat) (h : R.length = (i + 1) * n) : (List.take n R).length = n :=
  len_take n R (Nat.le_trans (Nat.le_add_left n (i * n)) (Nat.le_of_eq (h.trans (Nat.succ_mul i n)).symm))

theorem len_dk (R : List Bool) (n i : Nat) (h : R.length = (i + 1) * n) : (List.drop n R).length = i * n :=
  len_drop_add n R _ (h.trans ((Nat.succ_mul i n).trans (Nat.add_comm _ _)))

theorem add_sh (m i : Nat) : m + (i + 1) = m + 1 + i := (Nat.succ_add m i).symm

theorem len_JA (m : Nat) : forall (i : Nat) (x a R : List Bool), a.length = m * x.length -> R.length = i * x.length ->
    (JA m i x a R).length = (m + i) * x.length
  | 0, _, _, _, ha, _ => ha
  | i + 1, x, a, R, ha, hR => by
    show (JA (m + 1) i x (jn m x a (List.take x.length R)) (List.drop x.length R)).length = (m + (i + 1)) * x.length
    rw [len_JA (m + 1) i x _ _ (len_jn m x a _ ha (len_tk R x.length i hR)) (len_dk R x.length i hR),
      add_sh m i]

theorem PA_JA (m : Nat) : forall (i : Nat) (x a R : List Bool), a.length = m * x.length -> R.length = i * x.length ->
    PA m i x (JA m i x a R) = a
  | 0, _, _, _, _, _ => rfl
  | i + 1, x, a, R, ha, hR => by
    show sA m x (PA (m + 1) i x (JA (m + 1) i x (jn m x a (List.take x.length R)) (List.drop x.length R))) = a
    rw [PA_JA (m + 1) i x _ _ (len_jn m x a _ ha (len_tk R x.length i hR)) (len_dk R x.length i hR)]
    exact (sA_jn m x a _ ha (len_tk R x.length i hR)).1

theorem PB_JA (m i : Nat) (x a R : List Bool) (ha : a.length = m * x.length) (hR : R.length = (i + 1) * x.length) :
    sB m x (PA (m + 1) i x (JA m (i + 1) x a R)) = List.take x.length R := by
  show sB m x (PA (m + 1) i x (JA (m + 1) i x (jn m x a (List.take x.length R)) (List.drop x.length R))) = _
  rw [PA_JA (m + 1) i x _ _ (len_jn m x a _ ha (len_tk R x.length i hR)) (len_dk R x.length i hR)]
  exact (sA_jn m x a _ ha (len_tk R x.length i hR)).2

theorem sum_JA (x : List Bool) (G : List Bool -> Nat) : forall (i m : Nat),
    sumL G (allBits ((m + i) * x.length)) =
      sumL (fun a => sumL (fun R => G (JA m i x a R)) (allBits (i * x.length))) (allBits (m * x.length))
  | 0, m => by
    show sumL G (allBits (m * x.length)) = sumL (fun a => sumL (fun R => G (JA m 0 x a R)) (allBits (0 * x.length))) _
    rw [Nat.zero_mul]
    refine sumL_congr_mem _ _ _ (fun a _ => ?_)
    show G a = 0 + G a
    exact (Nat.zero_add _).symm
  | i + 1, m => by
    rw [add_sh m i, sum_JA x G i (m + 1), sum_jn m _ x]
    refine sumL_congr_mem _ _ _ (fun a _ => ?_)
    rw [(Nat.succ_mul i x.length).trans (Nat.add_comm _ _), Found.Owf21.sumL_split]
    refine sumL_congr_mem _ _ _ (fun r hr => ?_)
    have hrl : r.length = x.length := allBits_len _ r hr
    refine sumL_congr_mem _ _ _ (fun R' _ => ?_)
    have e1 : List.take x.length (r ++ R') = r := by
      have := take_len r R'
      rw [hrl] at this
      exact this
    have e2 : List.drop x.length (r ++ R') = R' := by
      have := drop_len r R'
      rw [hrl] at this
      exact this
    show G (JA (m + 1) i x (jn m x a r) R') = G (JA (m + 1) i x (jn m x a (List.take x.length (r ++ R'))) (List.drop x.length (r ++ R')))
    rw [e1, e2]

end Found.Owf374

#print axioms Found.Owf374.dl1
#print axioms Found.Owf374.sA_jn
#print axioms Found.Owf374.len_jn
#print axioms Found.Owf374.sum_jn
#print axioms Found.Owf374.len_tk
#print axioms Found.Owf374.len_dk
#print axioms Found.Owf374.add_sh
#print axioms Found.Owf374.len_JA
#print axioms Found.Owf374.PA_JA
#print axioms Found.Owf374.PB_JA
#print axioms Found.Owf374.sum_JA
