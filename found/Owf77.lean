/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 77. found/Owf77 -- the known-layer seeded function: hashing x to clog(pc x) + 1 bits
  (the layer index of x) keeps the averaged collision count within 1.5 times the input count,
  with no regularity assumption on f.

    * clog_le: c <= 2^n gives clog c <= n;
    * take_app, drop_app, len_drop, rT_app: the hash rT k t s only reads the first k |t| seed bits;
    * pair_ext: the pair bound of rT on a longer seed;
    * kv, gV: kv x = clog(pc x) + 1 and gV s x = f x ++ rT (kv x) x s;
    * pair_var: the pair count of gV on seeds of length kv x * n + r;
    * var_hash: sum over seeds of length (n+1) n of coll(gV s (U_n)), times 2, is at most
      3 * 2^n * 2^((n+1) n).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf76

namespace Found.Owf77

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf36 (img)
open Found.Owf41 (beqL_app)
open Found.Owf48 (ble_f)
open Found.Owf52 (coll)
open Found.Owf71 (pc)
open Found.Owf73 (up clog clog_up)

theorem up_le (c n : Nat) (hc : c <= pow2 n) : forall fuel k, k <= n -> up c k fuel <= n
  | 0, _, h => h
  | fuel + 1, k, h => by
    show (match Nat.ble c (pow2 k) with | true => k | false => up c (k + 1) fuel) <= n
    cases e : Nat.ble c (pow2 k) with
    | true => exact h
    | false =>
      have hlt : pow2 k < c := ble_f _ _ e
      refine up_le c n hc fuel (k + 1) ?_
      cases Nat.lt_or_ge k n with
      | inl hl => exact hl
      | inr hg =>
        exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc (Found.Owf5.pow2_mono n k hg))) (Nat.lt_irrefl _)

theorem clog_le (c n : Nat) (hc : c <= pow2 n) : clog c <= n := up_le c n hc c 0 (Nat.zero_le n)

theorem take_app : forall (k : Nat) (a b : List Bool), k <= a.length -> List.take k (a ++ b) = List.take k a
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, x :: a, b, h => congrArg (List.cons x) (take_app k a b (Nat.le_of_succ_le_succ h))

theorem drop_app : forall (k : Nat) (a b : List Bool), k <= a.length -> List.drop k (a ++ b) = List.drop k a ++ b
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: a, b, h => drop_app k a b (Nat.le_of_succ_le_succ h)

theorem len_drop : forall (k : Nat) (a : List Bool) (m : Nat), a.length = k + m -> (List.drop k a).length = m
  | 0, _, m, h => h.trans (Nat.zero_add m)
  | k + 1, [], m, h => Nat.noConfusion (h.trans (Nat.succ_add k m))
  | k + 1, _ :: a, m, h => len_drop k a m (Nat.succ.inj (h.trans (Nat.succ_add k m)))

theorem rT_app (k : Nat) : forall (t a b : List Bool), a.length = k * t.length -> rT k t (a ++ b) = rT k t a
  | [], _, _, _ => rfl
  | true :: t, a, b, h => by
    have h' : a.length = k * t.length + k := h
    have hk : k <= a.length := by rw [h']; exact Nat.le_add_left k (k * t.length)
    have hd : (List.drop k a).length = k * t.length := len_drop k a _ (h'.trans (Nat.add_comm _ _))
    show Found.Owf19.xorL (List.take k (a ++ b)) (rT k t (List.drop k (a ++ b))) =
      Found.Owf19.xorL (List.take k a) (rT k t (List.drop k a))
    rw [take_app k a b hk, drop_app k a b hk, rT_app k t (List.drop k a) b hd]
  | false :: t, a, b, h => by
    have h' : a.length = k * t.length + k := h
    have hk : k <= a.length := by rw [h']; exact Nat.le_add_left k (k * t.length)
    have hd : (List.drop k a).length = k * t.length := len_drop k a _ (h'.trans (Nat.add_comm _ _))
    show rT k t (List.drop k (a ++ b)) = rT k t (List.drop k a)
    rw [drop_app k a b hk, rT_app k t (List.drop k a) b hd]

/-- The pair bound of the hash on a seed with r unused trailing bits. -/
theorem pair_ext (m n r : Nat) (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n + r)) * pow2 m <=
      pow2 r * (bv (beqL x' x) * (pow2 (m * n) * pow2 m) + pow2 (m * n)) := by
  rw [count_split r (m * n)]
  have e : forall u, InL u (allBits (m * n)) ->
      count (fun v => beqL (rT m x (u ++ v)) (rT m x' (u ++ v))) (allBits r) =
        bv (beqL (rT m x u) (rT m x' u)) * pow2 r := by
    intro u hu
    have hul : u.length = m * x.length := by rw [allBits_len _ u hu, hx]
    have hul' : u.length = m * x'.length := by rw [allBits_len _ u hu, hx']
    rw [Found.Owf3.count_ext_len r _ (fun _ => beqL (rT m x u) (rT m x' u))
      (fun v _ => by rw [rT_app m x u v hul, rT_app m x' u v hul'])]
    exact Found.Owf6.count_const _ r
  rw [sumL_congr_mem _ _ _ e, sumL_mulR, sumL_bv]
  have hp := Found.Owf33.pair_bound m n x x' hx hx'
  generalize count (fun s => beqL (rT m x s) (rT m x' s)) (allBits (m * n)) = C at hp ⊢
  generalize bv (beqL x' x) * (pow2 (m * n) * pow2 m) + pow2 (m * n) = B at hp ⊢
  have e2 : C * pow2 r * pow2 m = pow2 r * (C * pow2 m) := by
    generalize pow2 r = R
    generalize pow2 m = Q
    lib_nat
  rw [e2]
  exact Nat.mul_le_mul_left _ hp

def kv (f : List Bool -> List Bool) (n : Nat) (x : List Bool) : Nat := clog (pc f n x) + 1

def gV (f : List Bool -> List Bool) (n : Nat) (s x : List Bool) : List Bool := f x ++ rT (kv f n x) x s

theorem kv_le (f : List Bool -> List Bool) (n : Nat) (x : List Bool) : kv f n x <= n + 1 :=
  Nat.succ_le_succ (clog_le _ n (Found.Owf72.pc_le f n x))

theorem pair_var (f : List Bool -> List Bool) (n L r : Nat) (hlf : forall x, x.length = n -> (f x).length = L)
    (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    sumL (fun s => bv (beqL (gV f n s x') (gV f n s x))) (allBits (kv f n x * n + r)) * pow2 (kv f n x) <=
      bv (beqL (f x') (f x)) * (pow2 r * (bv (beqL x x') * (pow2 (kv f n x * n) * pow2 (kv f n x)) +
        pow2 (kv f n x * n))) := by
  rw [sumL_bv]
  show count (fun s => beqL (f x' ++ rT (kv f n x') x' s) (f x ++ rT (kv f n x) x s)) _ * _ <= _
  rw [Found.Owf3.count_ext_len _ _
    (fun s => beqL (f x') (f x) && beqL (rT (kv f n x') x' s) (rT (kv f n x) x s))
    (fun s _ => beqL_app _ _ _ _ (by rw [hlf x' hx', hlf x hx]))]
  cases e : beqL (f x') (f x) with
  | false =>
    show count (fun _ => false) (allBits (kv f n x * n + r)) * _ <= 0 * _
    rw [Found.Owf6.count_const]
    show 0 * pow2 (kv f n x * n + r) * _ <= 0 * _
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    have hf : f x' = f x := Found.Owf2.beqL_eq _ _ e
    have hk : kv f n x' = kv f n x := by
      show clog (count (fun y => beqL (f y) (f x')) (allBits n)) + 1 =
        clog (count (fun y => beqL (f y) (f x)) (allBits n)) + 1
      rw [hf]
    rw [hk]
    show count (fun s => beqL (rT (kv f n x) x' s) (rT (kv f n x) x s)) (allBits (kv f n x * n + r)) *
        pow2 (kv f n x) <= 1 * _
    rw [Nat.one_mul]
    exact pair_ext (kv f n x) n r x' x hx' hx

/-- The known-layer seeded function has averaged collision count at most 1.5 times 2^n. -/
theorem var_hash (f : List Bool -> List Bool) (n L : Nat) (hlf : forall x, x.length = n -> (f x).length = L) :
    sumL (fun s => coll (img (gV f n s) (allBits n))) (allBits ((n + 1) * n)) * 2 <=
      3 * (pow2 n * pow2 ((n + 1) * n)) := by
  rw [sumL_congr _ _ (fun s => Found.Owf62.coll_img_eq (gV f n s) (allBits n)),
    sumL_swap _ (allBits n) (allBits ((n + 1) * n)),
    sumL_congr _ _ (fun x => sumL_swap _ (allBits n) (allBits ((n + 1) * n))) (allBits n), ← sumL_mulR]
  have hx : forall x, InL x (allBits n) ->
      sumL (fun x' => sumL (fun s => bv (beqL (gV f n s x') (gV f n s x))) (allBits ((n + 1) * n)))
        (allBits n) * 2 <= 3 * pow2 ((n + 1) * n) := by
    intro x hxm
    have hxl := allBits_len n x hxm
    have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ (kv_le f n x)
    have hN : (n + 1) * n = kv f n x * n + d * n := by
      rw [← hd]
      generalize kv f n x = m
      lib_nat
    rw [hN]
    have h1 : sumL (fun x' => sumL (fun s => bv (beqL (gV f n s x') (gV f n s x))) (allBits (kv f n x * n + d * n)))
          (allBits n) * pow2 (kv f n x) <=
        pow2 (d * n) * (pow2 (kv f n x * n) * pow2 (kv f n x)) + pc f n x * (pow2 (d * n) * pow2 (kv f n x * n)) := by
      rw [← sumL_mulR]
      refine Nat.le_trans (sumL_mono _ _ _ (fun x' hx' => pair_var f n L (d * n) hlf x x' hxl (allBits_len n x' hx'))) ?_
      have hle : forall x', bv (beqL (f x') (f x)) * (pow2 (d * n) * (bv (beqL x x') *
            (pow2 (kv f n x * n) * pow2 (kv f n x)) + pow2 (kv f n x * n))) <=
          bv (beqL x' x) * (pow2 (d * n) * (pow2 (kv f n x * n) * pow2 (kv f n x))) +
            bv (beqL (f x') (f x)) * (pow2 (d * n) * pow2 (kv f n x * n)) := by
        intro x'
        rw [Found.Pnp211.beqL_symm x x']
        generalize pow2 (d * n) = R
        generalize pow2 (kv f n x * n) = A
        generalize pow2 (kv f n x) = Q
        generalize bv (beqL x' x) = B
        cases beqL (f x') (f x) with
        | false =>
          show 0 * _ <= _
          rw [Nat.zero_mul]
          exact Nat.zero_le _
        | true =>
          show 1 * (R * (B * (A * Q) + A)) <= B * (R * (A * Q)) + 1 * (R * A)
          exact Nat.le_of_eq (by lib_nat)
      refine Nat.le_trans (sumL_mono _ _ _ (fun x' _ => hle x')) (Nat.le_of_eq ?_)
      rw [sumL_add, sumL_mulR, sumL_mulR, sumL_bv, sumL_bv, Found.Owf2.count_one n x hxl, Nat.one_mul]
      rfl
    have hc : pc f n x <= pow2 (clog (pc f n x)) := clog_up _
    have hP := Found.Owf1.pow2_pos (clog (pc f n x))
    have h1' : sumL (fun x' => sumL (fun s => bv (beqL (gV f n s x') (gV f n s x))) (allBits (kv f n x * n + d * n)))
          (allBits n) * (pow2 (clog (pc f n x)) + pow2 (clog (pc f n x))) <=
        pow2 (d * n) * (pow2 (kv f n x * n) * (pow2 (clog (pc f n x)) + pow2 (clog (pc f n x)))) +
          pc f n x * (pow2 (d * n) * pow2 (kv f n x * n)) := h1
    rw [Found.Owf5.pow2_add]
    generalize sumL (fun x' => sumL (fun s => bv (beqL (gV f n s x') (gV f n s x))) (allBits (kv f n x * n + d * n)))
      (allBits n) = S at h1' ⊢
    generalize pc f n x = c at h1' hc hP
    generalize pow2 (clog c) = P at h1' hc hP
    generalize pow2 (d * n) = R at h1' ⊢
    generalize pow2 (kv f n x * n) = A at h1' ⊢
    have h2 := Nat.le_trans h1' (Nat.add_le_add_left (Nat.mul_le_mul_right (R * A) hc) _)
    apply Found.Owf10.mul_cancel_le P _ _ hP
    have e1 : S * (P + P) = P * (S * 2) := by lib_nat
    have e2 : R * (A * (P + P)) + P * (R * A) = P * (3 * (A * R)) := by lib_nat
    rw [e1, e2] at h2
    exact h2
  refine Nat.le_trans (sumL_mono _ _ _ hx) (Nat.le_of_eq ?_)
  rw [sumL_const_eq, Found.Owf6.count_const]
  show 1 * pow2 n * (3 * pow2 ((n + 1) * n)) = _
  generalize pow2 n = Z
  generalize pow2 ((n + 1) * n) = H
  lib_nat

end Found.Owf77

#print axioms Found.Owf77.up_le
#print axioms Found.Owf77.clog_le
#print axioms Found.Owf77.take_app
#print axioms Found.Owf77.drop_app
#print axioms Found.Owf77.len_drop
#print axioms Found.Owf77.rT_app
#print axioms Found.Owf77.pair_ext
#print axioms Found.Owf77.kv_le
#print axioms Found.Owf77.pair_var
#print axioms Found.Owf77.var_hash
