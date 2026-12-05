/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 299. found/Owf299 -- if every inverter's decider of the shortest description length is
  wrong on many strings, the Liu--Pass candidate is weakly one-way (T332L, Liu--Pass backward, 8).

    * succ_le_of_not_le, le_or_gt: the order of Nat by structural recursion;
    * lp_weak: if the lengths m >= n1 split as m = BF m + NF m with NF m + 1 <= 2^(BF m), and for
      every inverter A (budget eA) the derived deciders are wrong on more than 2^m / (q m + 1)
      strings of some length at every large m and advice, then fAll is weakly one-way with
      bound q (Owf18.WeakOWa).  Proof: Owf298.lp_step, with the order of Nat decided by
      the structural le_or_gt (no classical step).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf298

namespace Found.Owf299

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf18 (WeakOWa)
open Found.Owf212 (encN)
open Found.Owf292 (bad)
open Found.Owf296 (invA)
open Found.Owf298 (fAll invW lp_step)

theorem succ_le_of_not_le : forall a b : Nat, (a <= b -> False) -> b + 1 <= a
  | 0, b, h => False.elim (h (Nat.zero_le b))
  | a + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le a)
  | a + 1, b + 1, h => Nat.succ_le_succ (succ_le_of_not_le a b (fun q => h (Nat.succ_le_succ q)))

theorem le_or_gt : forall a b : Nat, a <= b \/ b + 1 <= a
  | 0, b => Or.inl (Nat.zero_le b)
  | a + 1, 0 => Or.inr (Nat.succ_le_succ (Nat.zero_le a))
  | a + 1, b + 1 =>
    match le_or_gt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

section
variable (M : OM) (Rf : Nat -> List Bool -> Option (List Bool)) (BF NF : Nat -> Nat)

theorem lp_weak (q : PE) (n1 : Nat)
    (hshape : forall m, n1 <= m -> BF m + NF m = m /\ NF m + 1 <= pow2 (BF m))
    (H : forall (A : M.Prog) (eA : PE), Exists fun n0 => forall m, n0 <= m -> forall adv : List Bool,
      Exists fun n => pow2 m + 1 <=
        count (bad (Rf m) (NF m) (invA (BF m) (invW M A eA adv m))) (allBits n) * (pe q m + 1)) :
    WeakOWa M encN (fAll Rf BF NF) q := by
  intro A eA
  have ⟨n0, h0⟩ := H A eA
  refine Exists.intro (n0 + n1) (fun m hm adv => ?_)
  have hm0 : n0 <= m := Nat.le_trans (Nat.le_add_right n0 n1) hm
  have hm1 : n1 <= m := Nat.le_trans (Nat.le_add_left n1 n0) hm
  have ⟨hs1, hs2⟩ := hshape m hm1
  match le_or_gt (count (fun x => Found.Owf1.invOut (fAll Rf BF NF) x
      (M.run A (pe eA m) (encN adv (fAll Rf BF NF x)))) (allBits m) * (pe q m + 1)) (pow2 m * pe q m) with
  | Or.inl h => exact h
  | Or.inr h =>
    have hb := lp_step M Rf BF NF A eA q adv m
    have ⟨n, hn⟩ := h0 m hm0 adv
    exact False.elim (Found.Owf293.not_succ_le (pow2 m)
      (Nat.le_trans hn (hb n hs1 hs2 h)))

end

end Found.Owf299

#print axioms Found.Owf299.succ_le_of_not_le
#print axioms Found.Owf299.le_or_gt
#print axioms Found.Owf299.lp_weak
