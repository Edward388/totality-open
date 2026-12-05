/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 22. found/Owf22 -- two different nonempty subset sums of a seed are a uniform
  pair (pairwise independence for Goldreich--Levin).

    * xorL_back, xorL_mix: (r + u) + r = u and (r + u) + r' = u + (r + r');
    * fin_ar: arithmetic step;
    * pair_unif: for t, t' of the same length with t, t' and t + t' all selecting some block,
      sum over seeds of G (rT n t s) (rT n t' s) times 2^n 2^n is 2^(n |t|) times the sum of G over
      all pairs of n-bit strings.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf21

namespace Found.Owf22

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf5 (pow2_add)
open Found.Owf7 (xb)
open Found.Owf8 (sumL len_allBits)
open Found.Owf10 (sumL_congr mul_comm' mul_assoc')
open Found.Owf13 (len_drop)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (xorL len_xorL)
open Found.Owf20 (rT anyB xorL_comm len_rT sumL_const_eq take_mem drop_mem)
open Found.Owf21 (sumL_split sumL_shift sumL_unif rT_xor)

theorem bit_back (r x : Bool) : xb (xb r x) r = x := by
  cases r with
  | false => cases x with
    | false => rfl
    | true => rfl
  | true => cases x with
    | false => rfl
    | true => rfl

theorem bit_mix (r x r' : Bool) : xb (xb r x) r' = xb x (xb r r') := by
  cases r with
  | false => cases x with
    | false => cases r' with
      | false => rfl
      | true => rfl
    | true => cases r' with
      | false => rfl
      | true => rfl
  | true => cases x with
    | false => cases r' with
      | false => rfl
      | true => rfl
    | true => cases r' with
      | false => rfl
      | true => rfl

theorem xorL_back : forall (r u : List Bool), r.length = u.length -> xorL (xorL r u) r = u
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: r, x :: u, h => by
    show xb (xb a x) a :: xorL (xorL r u) r = x :: u
    rw [bit_back, xorL_back r u (Nat.succ.inj h)]

theorem xorL_mix : forall (r u r' : List Bool), r.length = u.length -> r'.length = u.length ->
    xorL (xorL r u) r' = xorL u (xorL r r')
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | [], _ :: _, _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h, _ => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | a :: r, x :: u, b :: r', h1, h2 => by
    show xb (xb a x) b :: xorL (xorL r u) r' = xb x (xb a b) :: xorL u (xorL r r')
    rw [bit_mix, xorL_mix r u r' (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem fin_ar (X pn P Y : Nat) (h : X * pn = P * Y) : X * (pn * pn) = pn * P * Y := by
  rw [← mul_assoc', h, mul_comm' (P * Y) pn, mul_assoc']

/-- Pairwise uniformity of subset sums. -/
theorem pair_unif (n : Nat) (G : List Bool -> List Bool -> Nat) : forall t t' : List Bool,
    t.length = t'.length -> anyB t = true -> anyB t' = true -> anyB (xorL t t') = true ->
    sumL (fun s => G (rT n t s) (rT n t' s)) (allBits (n * t.length)) * (pow2 n * pow2 n) =
      pow2 (n * t.length) * sumL (fun v => sumL (fun w => G v w) (allBits n)) (allBits n)
  | [], [], _, h, _, _ => Bool.noConfusion h
  | [], _ :: _, hl, _, _, _ => absurd hl (fun e => Nat.noConfusion e)
  | _ :: _, [], hl, _, _, _ => absurd hl (fun e => Nat.noConfusion e)
  | a :: t, a' :: t', hl, ht, ht', hx => by
    have hl' : t.length = t'.length := Nat.succ.inj hl
    show sumL (fun s => G (rT n (a :: t) s) (rT n (a' :: t') s)) (allBits (n * t.length + n)) * (pow2 n * pow2 n) =
      pow2 (n * t.length + n) * sumL (fun v => sumL (fun w => G v w) (allBits n)) (allBits n)
    rw [Nat.add_comm (n * t.length) n, sumL_split (n * t.length) n, pow2_add]
    have hR : forall s, InL s (allBits (n * t.length)) -> (rT n t s).length = n := fun s hs =>
      len_rT n t s (allBits_len _ s hs)
    have hR' : forall s, InL s (allBits (n * t.length)) -> (rT n t' s).length = n := fun s hs =>
      len_rT n t' s (Eq.trans (allBits_len _ s hs) (by rw [hl']))
    cases a with
    | false =>
      cases a' with
      | false =>
        have ih := pair_unif n G t t' hl' ht ht' hx
        have e1 : forall u, InL u (allBits n) ->
            sumL (fun s => G (rT n (false :: t) (u ++ s)) (rT n (false :: t') (u ++ s))) (allBits (n * t.length)) =
              sumL (fun s => G (rT n t s) (rT n t' s)) (allBits (n * t.length)) := by
          intro u hu
          have hl0 := allBits_len n u hu
          refine sumL_congr _ _ (fun s => ?_) _
          show G (rT n t (List.drop n (u ++ s))) (rT n t' (List.drop n (u ++ s))) = G (rT n t s) (rT n t' s)
          rw [drop_mem n u s hl0]
        rw [sumL_congr_mem _ _ (allBits n) e1, sumL_const_eq, len_allBits, mul_assoc', ih, mul_assoc']
      | true =>
        -- the first sum is rT t, the second is u + rT t'
        let H2 : List Bool -> Nat := fun v => sumL (fun w => G v w) (allBits n)
        have e1 : forall u, InL u (allBits n) ->
            sumL (fun s => G (rT n (false :: t) (u ++ s)) (rT n (true :: t') (u ++ s))) (allBits (n * t.length)) =
              sumL (fun s => G (rT n t s) (xorL u (rT n t' s))) (allBits (n * t.length)) := by
          intro u hu
          have hl0 := allBits_len n u hu
          refine sumL_congr _ _ (fun s => ?_) _
          show G (rT n t (List.drop n (u ++ s))) (xorL (List.take n (u ++ s)) (rT n t' (List.drop n (u ++ s)))) =
            G (rT n t s) (xorL u (rT n t' s))
          rw [take_mem n u s hl0, drop_mem n u s hl0]
        have e2 : forall s, InL s (allBits (n * t.length)) ->
            sumL (fun u => G (rT n t s) (xorL u (rT n t' s))) (allBits n) = H2 (rT n t s) := by
          intro s hs
          rw [sumL_congr _ (fun u => G (rT n t s) (xorL (rT n t' s) u)) (fun u => by rw [xorL_comm])]
          exact sumL_shift n (rT n t' s) (fun w => G (rT n t s) w) (hR' s hs)
        rw [sumL_congr_mem _ _ (allBits n) e1, sumL_swap (fun u s => G (rT n t s) (xorL u (rT n t' s))),
          sumL_congr_mem _ _ (allBits (n * t.length)) e2]
        exact fin_ar _ _ _ _ (sumL_unif n H2 t ht)
    | true =>
      cases a' with
      | false =>
        let H1 : List Bool -> Nat := fun w => sumL (fun v => G v w) (allBits n)
        have e1 : forall u, InL u (allBits n) ->
            sumL (fun s => G (rT n (true :: t) (u ++ s)) (rT n (false :: t') (u ++ s))) (allBits (n * t.length)) =
              sumL (fun s => G (xorL u (rT n t s)) (rT n t' s)) (allBits (n * t.length)) := by
          intro u hu
          have hl0 := allBits_len n u hu
          refine sumL_congr _ _ (fun s => ?_) _
          show G (xorL (List.take n (u ++ s)) (rT n t (List.drop n (u ++ s)))) (rT n t' (List.drop n (u ++ s))) =
            G (xorL u (rT n t s)) (rT n t' s)
          rw [take_mem n u s hl0, drop_mem n u s hl0]
        have e2 : forall s, InL s (allBits (n * t.length)) ->
            sumL (fun u => G (xorL u (rT n t s)) (rT n t' s)) (allBits n) = H1 (rT n t' s) := by
          intro s hs
          rw [sumL_congr _ (fun u => G (xorL (rT n t s) u) (rT n t' s)) (fun u => by rw [xorL_comm])]
          exact sumL_shift n (rT n t s) (fun v => G v (rT n t' s)) (hR s hs)
        rw [sumL_congr_mem _ _ (allBits n) e1, sumL_swap (fun u s => G (xorL u (rT n t s)) (rT n t' s)),
          sumL_congr_mem _ _ (allBits (n * t.length)) e2]
        have hu := sumL_unif n H1 t' ht'
        rw [← hl'] at hu
        rw [fin_ar _ _ _ _ hu]
        exact congrArg (fun z => pow2 n * pow2 (n * t.length) * z) (sumL_swap (fun w v => G v w) (allBits n) (allBits n))
      | true =>
        let H3 : List Bool -> Nat := fun w => sumL (fun u => G u (xorL u w)) (allBits n)
        have e1 : forall u, InL u (allBits n) ->
            sumL (fun s => G (rT n (true :: t) (u ++ s)) (rT n (true :: t') (u ++ s))) (allBits (n * t.length)) =
              sumL (fun s => G (xorL u (rT n t s)) (xorL u (rT n t' s))) (allBits (n * t.length)) := by
          intro u hu
          have hl0 := allBits_len n u hu
          refine sumL_congr _ _ (fun s => ?_) _
          show G (xorL (List.take n (u ++ s)) (rT n t (List.drop n (u ++ s))))
              (xorL (List.take n (u ++ s)) (rT n t' (List.drop n (u ++ s)))) =
            G (xorL u (rT n t s)) (xorL u (rT n t' s))
          rw [take_mem n u s hl0, drop_mem n u s hl0]
        have e2 : forall s, InL s (allBits (n * t.length)) ->
            sumL (fun u => G (xorL u (rT n t s)) (xorL u (rT n t' s))) (allBits n) = H3 (rT n (xorL t t') s) := by
          intro s hs
          let R := rT n t s
          let R' := rT n t' s
          have e3 : sumL (fun u => G (xorL u R) (xorL u R')) (allBits n) =
              sumL (fun u => G (xorL (xorL R u) R) (xorL (xorL R u) R')) (allBits n) :=
            (sumL_shift n R (fun u => G (xorL u R) (xorL u R')) (hR s hs)).symm
          refine Eq.trans e3 ?_
          refine Eq.trans (sumL_congr_mem _ (fun u => G u (xorL u (xorL R R'))) (allBits n) (fun u hu => ?_)) ?_
          · have hl0 := allBits_len n u hu
            have h1 : R.length = u.length := Eq.trans (hR s hs) hl0.symm
            have h2 : R'.length = u.length := Eq.trans (hR' s hs) hl0.symm
            show G (xorL (xorL R u) R) (xorL (xorL R u) R') = G u (xorL u (xorL R R'))
            rw [xorL_back R u h1, xorL_mix R u R' h1 h2]
          · show sumL (fun u => G u (xorL u (xorL R R'))) (allBits n) = H3 (rT n (xorL t t') s)
            rw [rT_xor n t t' s hl' (allBits_len _ s hs)]
        rw [sumL_congr_mem _ _ (allBits n) e1, sumL_swap (fun u s => G (xorL u (rT n t s)) (xorL u (rT n t' s))),
          sumL_congr_mem _ _ (allBits (n * t.length)) e2]
        have hlx : (xorL t t').length = t.length := Eq.trans (len_xorL t t' hl') hl'.symm
        have hu := sumL_unif n H3 (xorL t t') hx
        rw [hlx] at hu
        rw [fin_ar _ _ _ _ hu]
        refine congrArg (fun z => pow2 n * pow2 (n * t.length) * z) ?_
        show sumL (fun w => sumL (fun u => G u (xorL u w)) (allBits n)) (allBits n) =
          sumL (fun v => sumL (fun w => G v w) (allBits n)) (allBits n)
        rw [sumL_swap (fun w u => G u (xorL u w)) (allBits n) (allBits n)]
        exact sumL_congr_mem _ _ (allBits n) (fun u hu => sumL_shift n u (fun w => G u w) (allBits_len n u hu))

end Found.Owf22

#print axioms Found.Owf22.bit_back
#print axioms Found.Owf22.bit_mix
#print axioms Found.Owf22.xorL_back
#print axioms Found.Owf22.xorL_mix
#print axioms Found.Owf22.fin_ar
#print axioms Found.Owf22.pair_unif
