/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 25. found/Owf25 -- decoding (Goldreich--Levin): with the right guesses, the
  majority vote over the nonzero selections recovers every coordinate on which the seed is good.

    * eU n i: the i-th unit vector; bitAt x i: the i-th bit; ip_unit: <x, e_i> = x_i;
    * gst n x l s: the right guesses <x, r_j> for the blocks r_j of the seed;
    * rT_ip: <x, rT n t s> = <t, gst n x l s>;
    * hh n P x i r: the predictor P is right at r + e_i;
    * vote_bit: each vote is x_i exactly when hh holds;
    * maj, mk, cand: the majority bits and the candidate;
    * maj_good: on a good seed the majority bit is x_i;
    * decode: if the seed is good for every coordinate, the candidate is x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf24

namespace Found.Owf25

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf13 (len_drop)
open Found.Owf15 (len_take_le)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL ip ip_xor len_xorL)
open Found.Owf20 (zs rT len_zs len_rT)
open Found.Owf24 (sel)

def eU : Nat -> Nat -> List Bool
  | 0, _ => []
  | n + 1, 0 => true :: zs n
  | n + 1, i + 1 => false :: eU n i

def bitAt : List Bool -> Nat -> Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: x, i + 1 => bitAt x i

theorem len_eU : forall n i, (eU n i).length = n
  | 0, _ => rfl
  | n + 1, 0 => congrArg Nat.succ (len_zs n)
  | n + 1, i + 1 => congrArg Nat.succ (len_eU n i)

theorem xb_false_l (b : Bool) : xb false b = b := by
  cases b with
  | false => rfl
  | true => rfl

theorem and_false' (a : Bool) : (a && false) = false := by
  cases a with
  | false => rfl
  | true => rfl

theorem ip_zs : forall x : List Bool, ip x (zs x.length) = false
  | [] => rfl
  | a :: x => by
    show xb (a && false) (ip x (zs x.length)) = false
    rw [and_false', ip_zs x]
    rfl

theorem ip_unit : forall (x : List Bool) (i : Nat), i < x.length -> ip x (eU x.length i) = bitAt x i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: x, 0, _ => by
    show xb (a && true) (ip x (zs x.length)) = a
    rw [ip_zs x, Found.Owf3.and_true', Found.Owf19.xb_false]
  | a :: x, i + 1, h => by
    show xb (a && false) (ip x (eU x.length i)) = bitAt x i
    rw [and_false', xb_false_l, ip_unit x i (Nat.lt_of_succ_lt_succ h)]

def gst (n : Nat) (x : List Bool) : Nat -> List Bool -> List Bool
  | 0, _ => []
  | l + 1, s => ip x (List.take n s) :: gst n x l (List.drop n s)

theorem len_gst (n : Nat) (x : List Bool) : forall l s, (gst n x l s).length = l
  | 0, _ => rfl
  | l + 1, s => congrArg Nat.succ (len_gst n x l (List.drop n s))

theorem rT_ip (n : Nat) (x : List Bool) (hx : x.length = n) : forall (t s : List Bool), s.length = n * t.length ->
    ip x (rT n t s) = ip t (gst n x t.length s)
  | [], _, _ => by
    show ip x (zs n) = false
    rw [← hx]
    exact ip_zs x
  | true :: t, s, hs => by
    have hn : n <= s.length := by rw [hs]; exact Nat.le_add_left n (n * t.length)
    have hd : (List.drop n s).length = n * t.length := len_drop n s _ (Eq.trans hs (Nat.add_comm _ _))
    show ip x (xorL (List.take n s) (rT n t (List.drop n s))) =
      xb (true && ip x (List.take n s)) (ip t (gst n x t.length (List.drop n s)))
    rw [ip_xor x _ _ (Eq.trans (len_take_le n s hn) hx.symm) (Eq.trans (len_rT n t _ hd) hx.symm),
      rT_ip n x hx t (List.drop n s) hd]
    rfl
  | false :: t, s, hs => by
    have hd : (List.drop n s).length = n * t.length := len_drop n s _ (Eq.trans hs (Nat.add_comm _ _))
    show ip x (rT n t (List.drop n s)) = xb (false && ip x (List.take n s)) (ip t (gst n x t.length (List.drop n s)))
    rw [rT_ip n x hx t (List.drop n s) hd]
    exact (xb_false_l _).symm

/-- The predictor is right at r + e_i. -/
def hh (n : Nat) (P : List Bool -> Bool) (x : List Bool) (i : Nat) (r : List Bool) : Bool :=
  !(xb (P (xorL r (eU n i))) (ip x (xorL r (eU n i))))

theorem bit_vote (p a b : Bool) : xb p a = xb (!(!(xb p (xb a b)))) b := by
  cases p with
  | false => cases a with
    | false => cases b with
      | false => rfl
      | true => rfl
    | true => cases b with
      | false => rfl
      | true => rfl
  | true => cases a with
    | false => cases b with
      | false => rfl
      | true => rfl
    | true => cases b with
      | false => rfl
      | true => rfl

/-- A vote with the right guess is x_i exactly when the predictor is right. -/
theorem vote_bit (n : Nat) (P : List Bool -> Bool) (x r : List Bool) (i : Nat) (hx : x.length = n) (hr : r.length = n) :
    xb (P (xorL r (eU n i))) (ip x r) = xb (!(hh n P x i r)) (ip x (eU n i)) := by
  show xb (P (xorL r (eU n i))) (ip x r) = xb (!(!(xb (P (xorL r (eU n i))) (ip x (xorL r (eU n i)))))) (ip x (eU n i))
  rw [ip_xor x r (eU n i) (Eq.trans hr hx.symm) (Eq.trans (len_eU n i) hx.symm)]
  exact bit_vote _ _ _

def ones (n : Nat) (P : List Bool -> Bool) (l : Nat) (s g : List Bool) (i : Nat) : Nat :=
  sumL (fun t => bv (xb (P (xorL (rT n t s) (eU n i))) (ip t g))) (sel l)

def maj (n : Nat) (P : List Bool -> Bool) (l : Nat) (s g : List Bool) (i : Nat) : Bool :=
  Nat.blt (count (fun _ => true) (sel l)) (ones n P l s g i + ones n P l s g i)

def mk (F : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | n + 1 => F 0 :: mk (fun i => F (i + 1)) n

def cand (n : Nat) (P : List Bool -> Bool) (l : Nat) (s g : List Bool) : List Bool := mk (maj n P l s g) n

theorem mk_eq : forall (x : List Bool) (F : Nat -> Bool), (forall i, i < x.length -> F i = bitAt x i) ->
    mk F x.length = x
  | [], _, _ => rfl
  | a :: x, F, h => by
    show F 0 :: mk (fun i => F (i + 1)) x.length = a :: x
    rw [h 0 (Nat.succ_pos _), mk_eq x (fun i => F (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]
    rfl

/-- The votes with the right guesses. -/
theorem ones_eq (n : Nat) (P : List Bool -> Bool) (x : List Bool) (hx : x.length = n) (l : Nat) (s : List Bool)
    (hs : s.length = n * l) (i : Nat) :
    ones n P l s (gst n x l s) i = sumL (fun t => bv (xb (!(hh n P x i (rT n t s))) (ip x (eU n i)))) (sel l) := by
  refine sumL_congr_mem _ _ (sel l) (fun t ht => ?_)
  have hl : t.length = l := allBits_len l t (Found.Owf24.mem_filt _ t _ ht).2
  have hs' : s.length = n * t.length := by rw [hl]; exact hs
  show bv (xb (P (xorL (rT n t s) (eU n i))) (ip t (gst n x l s))) = _
  rw [← hl, ← rT_ip n x hx t s hs', vote_bit n P x (rT n t s) i hx (len_rT n t s hs')]

theorem xb_not_true (h : Bool) : xb (!h) true = h := by
  cases h with
  | false => rfl
  | true => rfl

theorem xb_not_false (h : Bool) : xb (!h) false = !h := by
  cases h with
  | false => rfl
  | true => rfl

/-- On a good seed the majority bit is the coordinate. -/
theorem maj_good (n : Nat) (P : List Bool -> Bool) (x : List Bool) (hx : x.length = n) (l : Nat) (s : List Bool)
    (hs : s.length = n * l) (i : Nat)
    (hg : Nat.ble (sumL (fun t => bv (hh n P x i (rT n t s))) (sel l) + sumL (fun t => bv (hh n P x i (rT n t s))) (sel l))
      (count (fun _ => true) (sel l)) = false) :
    maj n P l s (gst n x l s) i = ip x (eU n i) := by
  let S := sumL (fun t => bv (hh n P x i (rT n t s))) (sel l)
  let M := count (fun _ => true) (sel l)
  have hlt : M < S + S := Nat.lt_of_not_le (fun hle => by
    have t := Nat.ble_eq_true_of_le hle
    rw [hg] at t
    exact Bool.noConfusion t)
  show Nat.blt M (ones n P l s (gst n x l s) i + ones n P l s (gst n x l s) i) = ip x (eU n i)
  rw [ones_eq n P x hx l s hs i]
  cases eb : ip x (eU n i) with
  | true =>
    rw [sumL_congr _ _ (fun t => congrArg bv (xb_not_true (hh n P x i (rT n t s)))) (sel l)]
    exact Nat.ble_eq_true_of_le hlt
  | false =>
    rw [sumL_congr _ _ (fun t => congrArg bv (xb_not_false (hh n P x i (rT n t s)))) (sel l)]
    let O := sumL (fun t => bv (!(hh n P x i (rT n t s)))) (sel l)
    have hOS : O + S = M := by
      show sumL (fun t => bv (!(hh n P x i (rT n t s)))) (sel l) + sumL (fun t => bv (hh n P x i (rT n t s))) (sel l) =
        count (fun _ => true) (sel l)
      rw [sumL_bv (fun t => !(hh n P x i (rT n t s))), sumL_bv (fun t => hh n P x i (rT n t s))]
      exact Found.Owf16.count_not (fun t => hh n P x i (rT n t s)) (sel l)
    cases em : Nat.blt M (O + O) with
    | false => rfl
    | true =>
      have h1 : M + 1 <= O + O := Nat.le_of_ble_eq_true em
      have h2 : M + 1 + (M + 1) <= O + O + (S + S) := Nat.add_le_add h1 hlt
      have h3 : O + O + (S + S) = M + M := by
        rw [Found.Owf23.add_swap4, hOS]
      rw [h3, Found.Owf23.add_swap4 M 1 M 1] at h2
      have h6 : M + M + (1 + 1) <= M + M + 0 := h2
      exact absurd (Found.Owf3.add_cancel_le _ _ _ h6) (Nat.not_succ_le_zero 1)

/-- With the right guesses, a seed good for every coordinate decodes x. -/
theorem decode (n : Nat) (P : List Bool -> Bool) (x : List Bool) (hx : x.length = n) (l : Nat) (s : List Bool)
    (hs : s.length = n * l)
    (hg : forall i, i < n -> Nat.ble (sumL (fun t => bv (hh n P x i (rT n t s))) (sel l) +
      sumL (fun t => bv (hh n P x i (rT n t s))) (sel l)) (count (fun _ => true) (sel l)) = false) :
    cand n P l s (gst n x l s) = x := by
  show mk (maj n P l s (gst n x l s)) n = x
  have e := mk_eq x (maj n P l s (gst n x l s)) (fun i hi => by
    rw [maj_good n P x hx l s hs i (hg i (by rw [← hx]; exact hi)), ← ip_unit x i hi, hx])
  rw [hx] at e
  exact e

end Found.Owf25

#print axioms Found.Owf25.len_eU
#print axioms Found.Owf25.xb_false_l
#print axioms Found.Owf25.and_false'
#print axioms Found.Owf25.ip_zs
#print axioms Found.Owf25.ip_unit
#print axioms Found.Owf25.len_gst
#print axioms Found.Owf25.rT_ip
#print axioms Found.Owf25.bit_vote
#print axioms Found.Owf25.vote_bit
#print axioms Found.Owf25.mk_eq
#print axioms Found.Owf25.ones_eq
#print axioms Found.Owf25.xb_not_true
#print axioms Found.Owf25.xb_not_false
#print axioms Found.Owf25.maj_good
#print axioms Found.Owf25.decode
