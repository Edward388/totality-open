/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 121. found/Pnp121 -- sizes of the approximators of a monotone real circuit
  (proof complexity ladder, step 2).

  With 2 <= s and 2 <= r: every clause of every CNF approximator has at most s - 1 variables
  and every monomial of every DNF approximator at most r - 1; the correction sets of KL have
  exactly s elements and those of KR exactly r; one gate has at most (2r)^s sets in KL and
  (2s)^r in KR, so the whole circuit C has at most |C| (2r)^s and |C| (2s)^r. Proved:
    * apx_sz: the clause and monomial bound for every gate;
    * kl_len, kr_len: lengths of the correction sets;
    * kl_count, kr_count: the counts for one gate;
    * allKL_count, allKR_count, allKL_len, allKR_len: for the whole circuit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp120

namespace Found.Pnp121

open Found.Pnp115 (mem_cons_cases)
open Found.Pnp116 (tr tr_fst_len tr_snd_len tr_snd_count mem_app len_app)
open Found.Pnp119 (GD Lf Rf KL KR cm mem_cm joinL mem_joinL fD fC Md Ma)
open Found.Pnp120 (Apx selF cstA inpA nthA apx apxG gdOf allKL allKR)
open Found.Pnp113 (Gate)

/-- Clause and monomial bounds of one gate's approximators. -/
def Sz (s r : Nat) (A : Apx) : Prop :=
  (forall b m, m ∈ A.L b -> m.length + 1 <= s) /\ (forall b m, m ∈ A.R b -> m.length + 1 <= r)

theorem mem_selF (b : Bool) (u w : List (List Nat)) (m : List Nat) (h : m ∈ selF b u w) : m ∈ u \/ m ∈ w := by
  cases b with
  | true => exact Or.inl h
  | false => exact Or.inr h

theorem small_one (t : Nat) (ht : 2 <= t) (i : Nat) : forall m, m ∈ ([[i]] : List (List Nat)) -> m.length + 1 <= t := by
  intro m hm
  cases mem_cons_cases hm with
  | inl q => rw [q]; exact ht
  | inr h2 => exact nomatch h2

theorem small_nil (t : Nat) (ht : 2 <= t) : forall m, m ∈ ([[]] : List (List Nat)) -> m.length + 1 <= t := by
  intro m hm
  cases mem_cons_cases hm with
  | inl q => rw [q]; exact Nat.le_trans (Nat.le_succ 1) ht
  | inr h2 => exact nomatch h2

theorem small_empty (t : Nat) : forall m, m ∈ ([] : List (List Nat)) -> m.length + 1 <= t := fun _ h => nomatch h

theorem cst_sz (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) (v : Nat × Nat) : Sz s r (cstA v) := by
  refine And.intro (fun b m hm => ?_) (fun b m hm => ?_)
  · cases mem_selF _ _ _ m hm with
    | inl l => exact small_empty s m l
    | inr q => exact small_nil s hs m q
  · cases mem_selF _ _ _ m hm with
    | inl l => exact small_nil r hr m l
    | inr q => exact small_empty r m q

theorem inp_sz (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) (i : Nat) : Sz s r (inpA i) := by
  refine And.intro (fun b m hm => ?_) (fun b m hm => ?_)
  · cases mem_selF _ _ _ m hm with
    | inl l => exact small_empty s m l
    | inr q =>
      cases mem_selF _ _ _ m q with
      | inl l => exact small_one s hs i m l
      | inr q' => exact small_nil s hs m q'
  · cases mem_selF _ _ _ m hm with
    | inl l => exact small_nil r hr m l
    | inr q =>
      cases mem_selF _ _ _ m q with
      | inl l => exact small_one r hr i m l
      | inr q' => exact small_empty r m q'

theorem leaf_sz (C : List (List Nat)) (d : Nat) (m : List Nat) (h : m ∈ (tr C d []).1) : m.length + 1 <= d := by
  have t := tr_fst_len C d [] m h
  rw [show ([] : List Nat).length + d = d from Nat.zero_add d] at t
  exact t

theorem op_sz (s r : Nat) (G : GD) : Sz s r (Apx.mk (Lf s G) (Rf r G) (KL s G) (KR r G)) :=
  And.intro (fun _ m hm => leaf_sz _ s m hm) (fun _ m hm => leaf_sz _ r m hm)

theorem nthA_sz (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) : forall (As : List Apx), (forall A, A ∈ As -> Sz s r A) ->
    forall j, Sz s r (nthA As j)
  | [], _, _ => cst_sz s r hs hr (0, 0)
  | A :: _, h, 0 => h A (List.Mem.head _)
  | A :: As, h, j + 1 => nthA_sz s r hs hr As (fun B hB => h B (List.Mem.tail A hB)) j

theorem apx_sz (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) (X : List (Nat -> Bool)) : forall (C : List Gate) (A : Apx),
    A ∈ apx s r X C -> Sz s r A
  | [], _, h => nomatch h
  | g :: gs, A, h => by
    cases mem_cons_cases h with
    | inr h2 => exact apx_sz s r hs hr X gs A h2
    | inl q =>
      rw [q]
      cases g with
      | inp i => exact inp_sz s r hs hr i
      | cst v => exact cst_sz s r hs hr v
      | op f _ j k => exact op_sz s r _

/-! Correction sets. -/

theorem kl_len (s : Nat) (G : GD) (T : List Nat) (h : T ∈ KL s G) : T.length = s := by
  have t := tr_snd_len _ s [] T h
  rw [show ([] : List Nat).length + s = s from Nat.zero_add s] at t
  exact t

theorem kr_len (r : Nat) (G : GD) (T : List Nat) (h : T ∈ KR r G) : T.length = r := by
  have t := tr_snd_len _ r [] T h
  rw [show ([] : List Nat).length + r = r from Nat.zero_add r] at t
  exact t

theorem join_len (A B : List (List Nat)) (w : Nat) (hA : forall m, m ∈ A -> m.length + 1 <= w)
    (hB : forall m, m ∈ B -> m.length + 1 <= w) (q : List Nat) (hq : q ∈ joinL A B) : q.length <= 2 * w := by
  cases mem_joinL A B q hq with
  | intro a ha =>
    cases ha.2 with
    | intro b hb =>
      rw [hb.2, len_app, Nat.two_mul]
      exact Nat.add_le_add (Nat.le_of_succ_le (hA a ha.1)) (Nat.le_of_succ_le (hB b hb.1))

theorem kl_count (s r : Nat) (G : GD) (hg : forall b m, m ∈ G.Rg b -> m.length + 1 <= r)
    (hh : forall b m, m ∈ G.Rh b -> m.length + 1 <= r) : (KL s G).length <= (2 * r) ^ s := by
  refine tr_snd_count _ (2 * r) (fun q hq => ?_) s []
  cases mem_cm (fD G) q (Md G) hq with
  | intro u hu => exact join_len _ _ r (hg u.1) (hh u.2) q hu.2

theorem kr_count (s r : Nat) (G : GD) (hg : forall b m, m ∈ G.Lg b -> m.length + 1 <= s)
    (hh : forall b m, m ∈ G.Lh b -> m.length + 1 <= s) : (KR r G).length <= (2 * s) ^ r := by
  refine tr_snd_count _ (2 * s) (fun q hq => ?_) r []
  cases mem_cm (fC G) q (Ma G) hq with
  | intro u hu => exact join_len _ _ s (hg _) (hh _) q hu.2

/-- One gate: the counts and lengths of its correction sets. -/
def KOK (s r : Nat) (A : Apx) : Prop :=
  A.KL.length <= (2 * r) ^ s /\ A.KR.length <= (2 * s) ^ r /\
  (forall T, T ∈ A.KL -> T.length = s) /\ (forall T, T ∈ A.KR -> T.length = r)

theorem apx_kok (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) (X : List (Nat -> Bool)) : forall (C : List Gate) (A : Apx),
    A ∈ apx s r X C -> KOK s r A
  | [], _, h => nomatch h
  | g :: gs, A, h => by
    cases mem_cons_cases h with
    | inr h2 => exact apx_kok s r hs hr X gs A h2
    | inl q =>
      rw [q]
      cases g with
      | inp i => exact And.intro (Nat.zero_le _) (And.intro (Nat.zero_le _) (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)))
      | cst v => exact And.intro (Nat.zero_le _) (And.intro (Nat.zero_le _) (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)))
      | op f _ j k =>
        have hz := nthA_sz s r hs hr (apx s r X gs) (apx_sz s r hs hr X gs)
        exact And.intro (kl_count s r _ (hz j).2 (hz k).2)
          (And.intro (kr_count s r _ (hz j).1 (hz k).1)
            (And.intro (kl_len s _) (kr_len r _)))

theorem apx_len (s r : Nat) (X : List (Nat -> Bool)) : forall C : List Gate, (apx s r X C).length = C.length
  | [] => rfl
  | _ :: gs => congrArg (· + 1) (apx_len s r X gs)

theorem allKL_count (s r : Nat) (M : Nat) : forall As : List Apx, (forall A, A ∈ As -> A.KL.length <= M) ->
    (allKL As).length <= As.length * M
  | [], _ => Nat.zero_le _
  | A :: As, h => by
    show (A.KL ++ allKL As).length <= (As.length + 1) * M
    rw [len_app, Found.Pnp98.add_mul', Found.Pnp115.one_mul', Nat.add_comm (As.length * M)]
    exact Nat.add_le_add (h A (List.Mem.head As)) (allKL_count s r M As (fun B hB => h B (List.Mem.tail A hB)))

theorem allKR_count (s r : Nat) (M : Nat) : forall As : List Apx, (forall A, A ∈ As -> A.KR.length <= M) ->
    (allKR As).length <= As.length * M
  | [], _ => Nat.zero_le _
  | A :: As, h => by
    show (A.KR ++ allKR As).length <= (As.length + 1) * M
    rw [len_app, Found.Pnp98.add_mul', Found.Pnp115.one_mul', Nat.add_comm (As.length * M)]
    exact Nat.add_le_add (h A (List.Mem.head As)) (allKR_count s r M As (fun B hB => h B (List.Mem.tail A hB)))

theorem mem_allKL (T : List Nat) : forall As : List Apx, T ∈ allKL As -> Exists fun A => A ∈ As /\ T ∈ A.KL
  | [], h => nomatch h
  | A :: As, h => by
    cases mem_app T A.KL (allKL As) h with
    | inl l => exact Exists.intro A (And.intro (List.Mem.head As) l)
    | inr r' =>
      cases mem_allKL T As r' with
      | intro B hB => exact Exists.intro B (And.intro (List.Mem.tail A hB.1) hB.2)

theorem mem_allKR (T : List Nat) : forall As : List Apx, T ∈ allKR As -> Exists fun A => A ∈ As /\ T ∈ A.KR
  | [], h => nomatch h
  | A :: As, h => by
    cases mem_app T A.KR (allKR As) h with
    | inl l => exact Exists.intro A (And.intro (List.Mem.head As) l)
    | inr r' =>
      cases mem_allKR T As r' with
      | intro B hB => exact Exists.intro B (And.intro (List.Mem.tail A hB.1) hB.2)

/-- The whole circuit: at most |C| (2r)^s sets of s elements in allKL, |C| (2s)^r sets of r elements in allKR. -/
theorem circuit_sizes (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) (X : List (Nat -> Bool)) (C : List Gate) :
    (allKL (apx s r X C)).length <= C.length * (2 * r) ^ s /\
    (allKR (apx s r X C)).length <= C.length * (2 * s) ^ r /\
    (forall T, T ∈ allKL (apx s r X C) -> T.length = s) /\
    (forall T, T ∈ allKR (apx s r X C) -> T.length = r) := by
  have hk := apx_kok s r hs hr X C
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · have t := allKL_count s r _ (apx s r X C) (fun A hA => (hk A hA).1)
    rw [apx_len] at t
    exact t
  · have t := allKR_count s r _ (apx s r X C) (fun A hA => (hk A hA).2.1)
    rw [apx_len] at t
    exact t
  · intro T hT
    cases mem_allKL T _ hT with
    | intro A hA => exact (hk A hA.1).2.2.1 T hA.2
  · intro T hT
    cases mem_allKR T _ hT with
    | intro A hA => exact (hk A hA.1).2.2.2 T hA.2

/-- The output CNF approximator has clauses of at most s - 1 variables. -/
theorem out_clauses (s r : Nat) (hs : 2 <= s) (hr : 2 <= r) (X : List (Nat -> Bool)) (C : List Gate) :
    forall m, m ∈ (nthA (apx s r X C) 0).L (0, 0) -> m.length + 1 <= s :=
  (nthA_sz s r hs hr _ (apx_sz s r hs hr X C) 0).1 (0, 0)

end Found.Pnp121

#print axioms Found.Pnp121.mem_selF
#print axioms Found.Pnp121.small_one
#print axioms Found.Pnp121.small_nil
#print axioms Found.Pnp121.small_empty
#print axioms Found.Pnp121.cst_sz
#print axioms Found.Pnp121.inp_sz
#print axioms Found.Pnp121.leaf_sz
#print axioms Found.Pnp121.op_sz
#print axioms Found.Pnp121.nthA_sz
#print axioms Found.Pnp121.apx_sz
#print axioms Found.Pnp121.kl_len
#print axioms Found.Pnp121.kr_len
#print axioms Found.Pnp121.join_len
#print axioms Found.Pnp121.kl_count
#print axioms Found.Pnp121.kr_count
#print axioms Found.Pnp121.apx_kok
#print axioms Found.Pnp121.apx_len
#print axioms Found.Pnp121.allKL_count
#print axioms Found.Pnp121.allKR_count
#print axioms Found.Pnp121.mem_allKL
#print axioms Found.Pnp121.mem_allKR
#print axioms Found.Pnp121.circuit_sizes
#print axioms Found.Pnp121.out_clauses
