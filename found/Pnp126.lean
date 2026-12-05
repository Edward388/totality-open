/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 126. found/Pnp126 -- pigeonhole for lists of distinct numbers, and counting edge
  variables over a vertex set (proof complexity ladder, step 2).

  A list of pairwise different numbers below N, all with property P, has at most cntI P N
  elements. The edge variables p(i, j) = i n + j with i, j in a vertex set V (i, j < n) number
  exactly |V|^2 among the numbers below n * n. Hence a correction set of s different edge
  variables with all end points in V has s <= |V|^2. Proved:
    * pigeon: the pigeonhole bound;
    * cntI_add, cntI_ext_lt, cntI_and_l: counting tools;
    * pairB_eval, pairs_count: the edge variables over V.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp125

namespace Found.Pnp126

open Found.Pnp65 (bv cntI anyI anyI_true var var_inj)
open Found.Pnp96 (anyI_ex)
open Found.Pnp97 (cntI_sumI)
open Found.Pnp106 (sumI_ext_lt)
open Found.Pnp115 (Pw lsum filt mem_filt pw_filt lsum_filt lsum_split len_lsum lsum_le beq_eq beq_self and_true_l and_true_r one_mul')
open Found.Pnp123 (Dist)
open Found.Pnp124 (le_one_unique)
open Found.Pnp98 (add_mul')
open Found.Pnp104 (pv)

theorem pigeon (P : Nat -> Bool) : forall (N : Nat) (T : List Nat), Dist T -> (forall v, v ∈ T -> v < N /\ P v = true) ->
    T.length <= cntI P N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, v :: _, _, h => absurd (h v (List.Mem.head _)).1 (Nat.not_lt_zero v)
  | N + 1, T, hd, h => by
    show T.length <= cntI P N + bv (P N)
    have sp : T.length = lsum (fun v => bv (true && !(Nat.beq v N))) T + lsum (fun v => bv (true && !(!(Nat.beq v N)))) T := by
      rw [len_lsum T]
      exact lsum_split (fun _ => true) (fun v => !(Nat.beq v N)) T
    rw [sp]
    refine Nat.add_le_add ?_ ?_
    · rw [<- lsum_filt (fun v => true && !(Nat.beq v N)) T]
      refine pigeon P N _ (pw_filt _ _ T hd) (fun v hv => ?_)
      have m := mem_filt _ v T hv
      have hvN := h v m.1
      refine And.intro ?_ hvN.2
      cases Found.Pnp115.lt_succ_cases hvN.1 with
      | inl l => exact l
      | inr e =>
        have t : (true && !(Nat.beq v N)) = true := m.2
        rw [e, beq_self] at t
        exact Bool.noConfusion t
    · cases eP : P N with
      | true =>
        refine le_one_unique (fun v => true && !(!(Nat.beq v N))) T hd (fun v w _ _ hv hw => ?_)
        have hv' : (true && !(!(Nat.beq v N))) = true := hv
        have hw' : (true && !(!(Nat.beq w N))) = true := hw
        cases ev : Nat.beq v N with
        | false => rw [ev] at hv'; exact Bool.noConfusion hv'
        | true =>
          cases ew : Nat.beq w N with
          | false => rw [ew] at hw'; exact Bool.noConfusion hw'
          | true => exact (beq_eq v N ev).trans (beq_eq w N ew).symm
      | false =>
        have z : lsum (fun v => bv (true && !(!(Nat.beq v N)))) T = 0 :=
          Found.Pnp115.lsum_zero_of _ T (fun v hv => by
            cases ev : Nat.beq v N with
            | false => rfl
            | true =>
              have t := (h v hv).2
              rw [beq_eq v N ev, eP] at t
              exact Bool.noConfusion t)
        rw [z]
        exact Nat.le_refl 0

theorem cntI_add (g : Nat -> Bool) (a : Nat) : forall b, cntI g (a + b) = cntI g a + cntI (fun r => g (a + r)) b
  | 0 => rfl
  | b + 1 => by
    show cntI g (a + b) + bv (g (a + b)) = cntI g a + (cntI (fun r => g (a + r)) b + bv (g (a + b)))
    rw [cntI_add g a b, Nat.add_assoc]

theorem cntI_ext_lt (g h : Nat -> Bool) (k : Nat) (he : forall j, j < k -> g j = h j) : cntI g k = cntI h k := by
  rw [cntI_sumI, cntI_sumI]
  exact sumI_ext_lt _ _ k (fun j hj => congrArg bv (he j hj))

theorem cntI_and_l (b : Bool) (h : Nat -> Bool) : forall k, cntI (fun r => b && h r) k = bv b * cntI h k
  | 0 => rfl
  | k + 1 => by
    show cntI (fun r => b && h r) k + bv (b && h k) = bv b * (cntI h k + bv (h k))
    rw [cntI_and_l b h k, Found.Pnp98.mul_add']
    cases b <;> cases h k <;> rfl

/-- p is an edge variable p(i, j) with both ends in V. -/
def pairB (n : Nat) (V : Nat -> Bool) (v : Nat) : Bool :=
  anyI (fun i => anyI (fun j => Nat.beq v (pv n i j) && V i && V j) n) n

theorem pairB_eval (n : Nat) (V : Nat -> Bool) (q r : Nat) (hq : q < n) (hr : r < n) :
    pairB n V (pv n q r) = (V q && V r) := by
  cases e : (V q && V r) with
  | true =>
    refine anyI_true _ q ?_ n hq
    refine anyI_true _ r ?_ n hr
    show (Nat.beq (pv n q r) (pv n q r) && V q && V r) = true
    rw [beq_self, Found.Pnp115.and_true_l e, Found.Pnp115.and_true_r e]
    rfl
  | false =>
    cases eb : pairB n V (pv n q r) with
    | false => rfl
    | true =>
      cases anyI_ex _ n eb with
      | intro i hi =>
        cases anyI_ex _ n hi.2 with
        | intro j hj =>
          have h3 := hj.2
          have hb : Nat.beq (pv n q r) (pv n i j) = true := and_true_l (and_true_l h3)
          have vi : V i = true := and_true_r (and_true_l h3)
          have vj : V j = true := and_true_r h3
          have inj := var_inj n q i r j hr hj.1 (beq_eq _ _ hb)
          rw [inj.1, inj.2, vi, vj] at e
          exact Bool.noConfusion e

theorem pairs_q (n : Nat) (V : Nat -> Bool) : forall q, q <= n -> cntI (pairB n V) (q * n) = cntI V q * cntI V n
  | 0, _ => by
    show cntI (pairB n V) (0 * n) = 0 * cntI V n
    exact (congrArg (cntI (pairB n V)) (Nat.zero_mul n)).trans (Nat.zero_mul _).symm
  | q + 1, hq => by
    rw [add_mul', one_mul', cntI_add, pairs_q n V q (Nat.le_of_succ_le hq)]
    have inner : cntI (fun r => pairB n V (q * n + r)) n = bv (V q) * cntI V n := by
      rw [<- cntI_and_l (V q) V n]
      exact cntI_ext_lt _ _ n (fun r hr => pairB_eval n V q r hq hr)
    rw [inner]
    show cntI V q * cntI V n + bv (V q) * cntI V n = (cntI V q + bv (V q)) * cntI V n
    rw [add_mul']

theorem pairs_count (n : Nat) (V : Nat -> Bool) : cntI (pairB n V) (n * n) = cntI V n * cntI V n :=
  pairs_q n V n (Nat.le_refl n)

/-- s different edge variables with all end points in V: s <= |V|^2. -/
theorem edges_le_sq (n : Nat) (V : Nat -> Bool) (T : List Nat) (hd : Dist T)
    (h : forall v, v ∈ T -> Exists fun i => Exists fun j => i < n /\ j < n /\ v = pv n i j /\ V i = true /\ V j = true) :
    T.length <= cntI V n * cntI V n := by
  rw [<- pairs_count n V]
  refine pigeon _ (n * n) T hd (fun v hv => ?_)
  cases h v hv with
  | intro i hi =>
    cases hi with
    | intro j hj =>
      rw [hj.2.2.1]
      refine And.intro (Found.Pnp104.lin_lt i j n n hj.1 hj.2.1) ?_
      rw [pairB_eval n V i j hj.1 hj.2.1, hj.2.2.2.1, hj.2.2.2.2]
      rfl

end Found.Pnp126

#print axioms Found.Pnp126.pigeon
#print axioms Found.Pnp126.cntI_add
#print axioms Found.Pnp126.cntI_ext_lt
#print axioms Found.Pnp126.cntI_and_l
#print axioms Found.Pnp126.pairB_eval
#print axioms Found.Pnp126.pairs_q
#print axioms Found.Pnp126.pairs_count
#print axioms Found.Pnp126.edges_le_sq
