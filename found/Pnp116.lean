/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 116. found/Pnp116 -- the transversal tree of the monotone switching lemma
  (Jukna, Boolean Function Complexity, Lemma 9.15; proof complexity ladder, step 2).

  For a list C of sets (lists of variables), each with at most w elements, and a depth budget
  d, the tree tr C d p grows the set p: if p pierces every member of C it is a leaf (first
  list); with no budget left it is cut (second list); otherwise it branches on the variables of
  the first member of C that p misses. Proved:
    * tr_fst_pierce: every leaf pierces every member of C;
    * tr_fst_len, tr_snd_len: leaves have fewer than |p| + d elements, cuts exactly |p| + d;
    * tr_snd_count: there are at most w ^ d cuts;
    * tr_complete: if y covers p and hits every member of C, then y covers some leaf or cut;
    * leaf_hits: if y covers a set that pierces q, then y hits q.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp115

namespace Found.Pnp116

open Found.Pnp115 (anyL anyL_true mem_cons_cases and_true_l and_true_r beq_eq beq_self)
open Found.Pnp98 (mul_le_r)
open Found.Pnp65 (or_true_r)

def memN (v : Nat) : List Nat -> Bool
  | [] => false
  | a :: l => Nat.beq v a || memN v l

def allL (y : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | a :: l => y a && allL y l

/-- p meets q. -/
def pierce (p q : List Nat) : Bool := anyL (fun v => memN v p) q

def selO (b : Bool) (q : List Nat) (o : Option (List Nat)) : Option (List Nat) :=
  match b with
  | true => o
  | false => some q

/-- The first member of C that p misses. -/
def firstU (p : List Nat) : List (List Nat) -> Option (List Nat)
  | [] => none
  | q :: C => selO (pierce p q) q (firstU p C)

def app2 (a b : List (List Nat) × List (List Nat)) : List (List Nat) × List (List Nat) :=
  (a.1 ++ b.1, a.2 ++ b.2)

def brs (f : Nat -> List (List Nat) × List (List Nat)) : List Nat -> List (List Nat) × List (List Nat)
  | [] => ([], [])
  | v :: q => app2 (f v) (brs f q)

def selT (o : Option (List Nat)) (p : List Nat) (g : List Nat -> List (List Nat) × List (List Nat)) :
    List (List Nat) × List (List Nat) :=
  match o with
  | none => ([p], [])
  | some q => g q

/-- The transversal tree: (leaves, cuts). -/
def tr (C : List (List Nat)) : Nat -> List Nat -> List (List Nat) × List (List Nat)
  | 0, p => ([], [p])
  | d + 1, p => selT (firstU p C) p (fun q => brs (fun v => tr C d (v :: p)) q)

/-! Lists. -/

theorem mem_app {α : Type} (x : α) : forall (A B : List α), x ∈ A ++ B -> x ∈ A \/ x ∈ B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases mem_cons_cases h with
    | inl q => rw [q]; exact Or.inl (List.Mem.head A)
    | inr h2 =>
      cases mem_app x A B h2 with
      | inl l => exact Or.inl (List.Mem.tail a l)
      | inr r => exact Or.inr r

theorem mem_app_l {α : Type} (x : α) (B : List α) : forall A : List α, x ∈ A -> x ∈ A ++ B
  | [], h => nomatch h
  | a :: A, h => by
    cases mem_cons_cases h with
    | inl q => rw [q]; exact List.Mem.head _
    | inr h2 => exact List.Mem.tail a (mem_app_l x B A h2)

theorem mem_app_r {α : Type} (x : α) (B : List α) : forall A : List α, x ∈ B -> x ∈ A ++ B
  | [], h => h
  | a :: A, h => List.Mem.tail a (mem_app_r x B A h)

theorem len_app {α : Type} : forall (A B : List α), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_right_comm]

theorem anyL_ex {α : Type} (g : α -> Bool) : forall L : List α, anyL g L = true -> Exists fun a => a ∈ L /\ g a = true
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    cases e : g a with
    | true => exact Exists.intro a (And.intro (List.Mem.head l) e)
    | false =>
      have h' : (g a || anyL g l) = true := h
      rw [e] at h'
      cases anyL_ex g l h' with
      | intro b hb => exact Exists.intro b (And.intro (List.Mem.tail a hb.1) hb.2)

theorem memN_mem : forall (v : Nat) (l : List Nat), memN v l = true -> v ∈ l
  | _, [], h => Bool.noConfusion h
  | v, a :: l, h => by
    cases e : Nat.beq v a with
    | true => rw [beq_eq v a e]; exact List.Mem.head l
    | false =>
      have h' : (Nat.beq v a || memN v l) = true := h
      rw [e] at h'
      exact List.Mem.tail a (memN_mem v l h')

theorem allL_mem (y : Nat -> Bool) : forall (l : List Nat) (v : Nat), allL y l = true -> v ∈ l -> y v = true
  | [], _, _, h => nomatch h
  | a :: l, v, h, hv => by
    cases mem_cons_cases hv with
    | inl q => rw [q]; exact and_true_l h
    | inr h2 => exact allL_mem y l v (and_true_r h) h2

/-! The first missed member. -/

theorem firstU_none (p : List Nat) : forall C : List (List Nat), firstU p C = none -> forall q, q ∈ C -> pierce p q = true
  | [], _, _, hq => nomatch hq
  | q' :: C, h, q, hq => by
    cases e : pierce p q' with
    | false =>
      have h' : selO (pierce p q') q' (firstU p C) = none := h
      rw [e] at h'
      cases h'
    | true =>
      have h' : selO (pierce p q') q' (firstU p C) = none := h
      rw [e] at h'
      cases mem_cons_cases hq with
      | inl r => rw [r]; exact e
      | inr h2 => exact firstU_none p C h' q h2

theorem firstU_some (p : List Nat) : forall (C : List (List Nat)) (q : List Nat), firstU p C = some q ->
    q ∈ C /\ pierce p q = false
  | [], _, h => by cases h
  | q' :: C, q, h => by
    cases e : pierce p q' with
    | false =>
      have h' : selO (pierce p q') q' (firstU p C) = some q := h
      rw [e] at h'
      cases h'
      exact And.intro (List.Mem.head C) e
    | true =>
      have h' : selO (pierce p q') q' (firstU p C) = some q := h
      rw [e] at h'
      have r := firstU_some p C q h'
      exact And.intro (List.Mem.tail q' r.1) r.2

/-! Branching. -/

theorem mem_brs1 (f : Nat -> List (List Nat) × List (List Nat)) (m : List Nat) : forall q : List Nat,
    m ∈ (brs f q).1 -> Exists fun v => v ∈ q /\ m ∈ (f v).1
  | [], h => nomatch h
  | v :: q, h => by
    cases mem_app m (f v).1 (brs f q).1 h with
    | inl l => exact Exists.intro v (And.intro (List.Mem.head q) l)
    | inr r =>
      cases mem_brs1 f m q r with
      | intro u hu => exact Exists.intro u (And.intro (List.Mem.tail v hu.1) hu.2)

theorem mem_brs2 (f : Nat -> List (List Nat) × List (List Nat)) (m : List Nat) : forall q : List Nat,
    m ∈ (brs f q).2 -> Exists fun v => v ∈ q /\ m ∈ (f v).2
  | [], h => nomatch h
  | v :: q, h => by
    cases mem_app m (f v).2 (brs f q).2 h with
    | inl l => exact Exists.intro v (And.intro (List.Mem.head q) l)
    | inr r =>
      cases mem_brs2 f m q r with
      | intro u hu => exact Exists.intro u (And.intro (List.Mem.tail v hu.1) hu.2)

theorem brs_of1 (f : Nat -> List (List Nat) × List (List Nat)) (m : List Nat) (v : Nat) (hm : m ∈ (f v).1) :
    forall q : List Nat, v ∈ q -> m ∈ (brs f q).1
  | [], h => nomatch h
  | u :: q, h => by
    cases mem_cons_cases h with
    | inl e => rw [<- e]; exact mem_app_l m _ _ hm
    | inr h2 => exact mem_app_r m _ _ (brs_of1 f m v hm q h2)

theorem brs_of2 (f : Nat -> List (List Nat) × List (List Nat)) (m : List Nat) (v : Nat) (hm : m ∈ (f v).2) :
    forall q : List Nat, v ∈ q -> m ∈ (brs f q).2
  | [], h => nomatch h
  | u :: q, h => by
    cases mem_cons_cases h with
    | inl e => rw [<- e]; exact mem_app_l m _ _ hm
    | inr h2 => exact mem_app_r m _ _ (brs_of2 f m v hm q h2)

theorem brs_count (f : Nat -> List (List Nat) × List (List Nat)) (M : Nat) (hf : forall v, (f v).2.length <= M) :
    forall q : List Nat, (brs f q).2.length <= q.length * M
  | [] => by show 0 <= 0 * M; exact Nat.zero_le _
  | v :: q => by
    show ((f v).2 ++ (brs f q).2).length <= (q.length + 1) * M
    rw [len_app, Found.Pnp98.add_mul', Found.Pnp115.one_mul', Nat.add_comm (q.length * M)]
    exact Nat.add_le_add (hf v) (brs_count f M hf q)

/-! The tree. -/

theorem tr_none (C : List (List Nat)) (d : Nat) (p : List Nat) (e : firstU p C = none) : tr C (d + 1) p = ([p], []) :=
  congrArg (fun o => selT o p (fun q => brs (fun v => tr C d (v :: p)) q)) e

theorem tr_some (C : List (List Nat)) (d : Nat) (p q : List Nat) (e : firstU p C = some q) :
    tr C (d + 1) p = brs (fun v => tr C d (v :: p)) q :=
  congrArg (fun o => selT o p (fun q => brs (fun v => tr C d (v :: p)) q)) e

/-- Every leaf pierces every member of C. -/
theorem tr_fst_pierce (C : List (List Nat)) : forall (d : Nat) (p m : List Nat), m ∈ (tr C d p).1 ->
    forall q, q ∈ C -> pierce m q = true
  | 0, _, _, h => nomatch h
  | d + 1, p, m, h => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e] at h
      cases mem_cons_cases h with
      | inl r => rw [r]; exact firstU_none p C e
      | inr h2 => exact nomatch h2
    | some q =>
      rw [tr_some C d p q e] at h
      cases mem_brs1 _ m q h with
      | intro v hv => exact tr_fst_pierce C d (v :: p) m hv.2

/-- Leaves are short. -/
theorem tr_fst_len (C : List (List Nat)) : forall (d : Nat) (p m : List Nat), m ∈ (tr C d p).1 ->
    m.length + 1 <= p.length + d
  | 0, _, _, h => nomatch h
  | d + 1, p, m, h => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e] at h
      cases mem_cons_cases h with
      | inl r => rw [r]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) _
      | inr h2 => exact nomatch h2
    | some q =>
      rw [tr_some C d p q e] at h
      cases mem_brs1 _ m q h with
      | intro v hv =>
        have t := tr_fst_len C d (v :: p) m hv.2
        have t' : m.length + 1 <= p.length + 1 + d := t
        rw [Nat.add_right_comm] at t'
        exact t'

/-- Cuts have exactly |p| + d elements. -/
theorem tr_snd_len (C : List (List Nat)) : forall (d : Nat) (p m : List Nat), m ∈ (tr C d p).2 ->
    m.length = p.length + d
  | 0, p, m, h => by
    cases mem_cons_cases h with
    | inl r => rw [r]; rfl
    | inr h2 => exact nomatch h2
  | d + 1, p, m, h => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e] at h
      exact nomatch h
    | some q =>
      rw [tr_some C d p q e] at h
      cases mem_brs2 _ m q h with
      | intro v hv =>
        have t := tr_snd_len C d (v :: p) m hv.2
        have t' : m.length = p.length + 1 + d := t
        rw [Nat.add_right_comm] at t'
        exact t'

/-- At most w ^ d cuts. -/
theorem tr_snd_count (C : List (List Nat)) (w : Nat) (hw : forall q, q ∈ C -> q.length <= w) :
    forall (d : Nat) (p : List Nat), (tr C d p).2.length <= w ^ d
  | 0, _ => Nat.le_refl 1
  | d + 1, p => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e]
      exact Nat.zero_le _
    | some q =>
      rw [tr_some C d p q e]
      have hq := firstU_some p C q e
      have t := brs_count (fun v => tr C d (v :: p)) (w ^ d) (fun v => tr_snd_count C w hw d (v :: p)) q
      refine Nat.le_trans t ?_
      show q.length * w ^ d <= w ^ d * w
      rw [Nat.mul_comm (w ^ d) w]
      exact mul_le_r (hw q hq.1) (w ^ d)

/-- If y covers p and hits every member of C, it covers a leaf or a cut. -/
theorem tr_complete (C : List (List Nat)) (y : Nat -> Bool) (hC : forall q, q ∈ C -> anyL y q = true) :
    forall (d : Nat) (p : List Nat), allL y p = true ->
      Exists fun m => (m ∈ (tr C d p).1 \/ m ∈ (tr C d p).2) /\ allL y m = true
  | 0, p, hp => Exists.intro p (And.intro (Or.inr (List.Mem.head [])) hp)
  | d + 1, p, hp => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e]
      exact Exists.intro p (And.intro (Or.inl (List.Mem.head [])) hp)
    | some q =>
      rw [tr_some C d p q e]
      have hq := firstU_some p C q e
      cases anyL_ex y q (hC q hq.1) with
      | intro v hv =>
        have hp' : allL y (v :: p) = true := by
          show (y v && allL y p) = true
          rw [hv.2, hp]
          try rfl
        cases tr_complete C y hC d (v :: p) hp' with
        | intro m hm =>
          refine Exists.intro m (And.intro ?_ hm.2)
          cases hm.1 with
          | inl l => exact Or.inl (brs_of1 _ m v l q hv.1)
          | inr r => exact Or.inr (brs_of2 _ m v r q hv.1)

/-- If y covers a set that pierces q, then y hits q. -/
theorem leaf_hits (y : Nat -> Bool) (m q : List Nat) (hm : allL y m = true) (hp : pierce m q = true) :
    anyL y q = true := by
  cases anyL_ex _ q hp with
  | intro v hv => exact anyL_true y v (allL_mem y m v hm (memN_mem v m hv.2)) q hv.1

end Found.Pnp116

#print axioms Found.Pnp116.mem_app
#print axioms Found.Pnp116.mem_app_l
#print axioms Found.Pnp116.mem_app_r
#print axioms Found.Pnp116.len_app
#print axioms Found.Pnp116.anyL_ex
#print axioms Found.Pnp116.memN_mem
#print axioms Found.Pnp116.allL_mem
#print axioms Found.Pnp116.firstU_none
#print axioms Found.Pnp116.firstU_some
#print axioms Found.Pnp116.mem_brs1
#print axioms Found.Pnp116.mem_brs2
#print axioms Found.Pnp116.brs_of1
#print axioms Found.Pnp116.brs_of2
#print axioms Found.Pnp116.brs_count
#print axioms Found.Pnp116.tr_none
#print axioms Found.Pnp116.tr_some
#print axioms Found.Pnp116.tr_fst_pierce
#print axioms Found.Pnp116.tr_fst_len
#print axioms Found.Pnp116.tr_snd_len
#print axioms Found.Pnp116.tr_snd_count
#print axioms Found.Pnp116.tr_complete
#print axioms Found.Pnp116.leaf_hits
