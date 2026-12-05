/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 327. found/Owf327 -- sizes of the advice of the Yao search program (T332L, weak to
  strong, 10; YaoLawB in RMN, Y4).

  The search advice lists the triples cands f n T tl (Owf324).  Here: what a triple is, how many
  there are, how long their code is, and how long the inverter inputs are.
    * fimg_le: |Fimg n f j s| <= j K when f maps strings of length at most n to length at most K;
    * mem_appT, mem_trip_inv, mem_cands_inv: a triple of cands comes from an entry and a trial;
    * len_appT, len_trip, len_cands, len_map': |cands f n T tl| = |tl| T, |tl| = m for TlShape;
    * codeT_le: |codeT L| <= |L| W when every triple has code length at most W;
    * trip_len, trip_ok: for an entry with p in splits m, the triple has q = 1^(n p1) with
      n p1 <= n m, |pre|, |suf| <= m K, and pre ++ (y ++ suf) = U f n p adv k y.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf326

namespace Found.Owf327

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf13 (Fimg)
open Found.Owf14 (splits blk mem_splits len_splits)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf324 (take_tk pre0 suf0 trip appT cands)
open Found.Owf326 (codeT tk_le_n)

theorem succ_mul' (j K : Nat) : (j + 1) * K = j * K + K := Nat.succ_mul j K

theorem fimg_le (f : List Bool -> List Bool) (n K : Nat) (hf : forall w, w.length <= n -> (f w).length <= K) :
    forall (j : Nat) (s : List Bool), (Fimg n f j s).length <= j * K
  | 0, _ => Nat.le_of_eq (Nat.zero_mul K).symm
  | j + 1, s => by
    show (f (List.take n s) ++ Fimg n f j (List.drop n s)).length <= (j + 1) * K
    rw [lenB_app, succ_mul', Nat.add_comm (j * K) K]
    have h1 : (List.take n s).length <= n := by
      rw [take_tk]
      exact tk_le_n n s
    exact Nat.add_le_add (hf _ h1) (fimg_le f n K hf j _)

abbrev Tr := List Bool × List Bool × List Bool

theorem mem_appT : forall (K L : List Tr) (t : Tr), t ∈ appT K L -> t ∈ K \/ t ∈ L
  | [], _, _, h => Or.inr h
  | _ :: K, L, t, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_appT K L t h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_trip_inv (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) :
    forall (ks : List (Nat × Nat)) (t : Tr), t ∈ trip f n p adv ks ->
      Exists fun k => k ∈ ks /\ t = (tr (n * p.1), pre0 f n p adv k, suf0 f n p adv k)
  | [], _, h => by cases h
  | k :: ks, t, h => by
    cases h with
    | head => exact Exists.intro k (And.intro (List.Mem.head _) rfl)
    | tail _ h' =>
      have ⟨k', hk', e⟩ := mem_trip_inv f n p adv ks t h'
      exact Exists.intro k' (And.intro (List.Mem.tail _ hk') e)

theorem mem_cands_inv (f : List Bool -> List Bool) (n T : Nat) :
    forall (tl : List ((Nat × Nat) × List Bool)) (t : Tr), t ∈ cands f n T tl ->
      Exists fun p => Exists fun adv => Exists fun k => (p, adv) ∈ tl /\ k ∈ splits T /\
        t = (tr (n * p.1), pre0 f n p adv k, suf0 f n p adv k)
  | [], _, h => by cases h
  | pa :: tl, t, h => by
    cases mem_appT _ _ t h with
    | inl h1 =>
      have ⟨k, hk, e⟩ := mem_trip_inv f n pa.1 pa.2 (splits T) t h1
      exact Exists.intro pa.1 (Exists.intro pa.2 (Exists.intro k (And.intro (List.Mem.head _) (And.intro hk e))))
    | inr h2 =>
      have ⟨p, adv, k, hm, hk, e⟩ := mem_cands_inv f n T tl t h2
      exact Exists.intro p (Exists.intro adv (Exists.intro k (And.intro (List.Mem.tail _ hm) (And.intro hk e))))

theorem len_appT : forall (K L : List Tr), (appT K L).length = K.length + L.length
  | [], L => (Nat.zero_add _).symm
  | _ :: K, L => by
    show (appT K L).length + 1 = (K.length + 1) + L.length
    rw [len_appT K L, Nat.add_right_comm]

theorem len_trip (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) :
    forall ks : List (Nat × Nat), (trip f n p adv ks).length = ks.length
  | [] => rfl
  | _ :: ks => congrArg (fun x => x + 1) (len_trip f n p adv ks)

theorem len_cands (f : List Bool -> List Bool) (n T : Nat) :
    forall tl : List ((Nat × Nat) × List Bool), (cands f n T tl).length = tl.length * T
  | [] => (Nat.zero_mul T).symm
  | pa :: tl => by
    show (appT (trip f n pa.1 pa.2 (splits T)) (cands f n T tl)).length = (tl.length + 1) * T
    rw [len_appT, len_trip, len_splits, len_cands f n T tl, succ_mul', Nat.add_comm]

theorem len_map' {a b : Type} (g : a -> b) : forall l : List a, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg (fun x => x + 1) (len_map' g l)

theorem tl_len (m : Nat) (tl : List ((Nat × Nat) × List Bool)) (h : tl.map Prod.fst = splits m) :
    tl.length = m := by
  rw [<- len_map' Prod.fst tl, h, len_splits]

def wT (t : Tr) : Nat := (t.1.length + t.1.length + 2) + ((t.2.1.length + t.2.1.length + 2) +
  (t.2.2.length + t.2.2.length + 2))

theorem codeT_le (W : Nat) : forall L : List Tr, (forall t, t ∈ L -> wT t <= W) -> (codeT L).length <= L.length * W
  | [], _ => Nat.le_of_eq (Nat.zero_mul W).symm
  | t :: L, h => by
    show (enc t.1 (enc t.2.1 (enc t.2.2 (codeT L)))).length <= (L.length + 1) * W
    rw [enc_len, enc_len, enc_len, succ_mul']
    have h1 := h t (List.Mem.head _)
    have h2 := codeT_le W L (fun t' ht' => h t' (List.Mem.tail _ ht'))
    unfold wT at h1
    generalize t.1.length = A at h1
    generalize t.2.1.length = Bq at h1
    generalize t.2.2.length = Cq at h1
    generalize (codeT L).length = D at h2
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add h2 h1)
    lib_nat

theorem take_le (n : Nat) (s : List Bool) : (List.take n s).length <= n := by
  rw [take_tk]
  exact tk_le_n n s

/-- The triple of an entry with p in splits m. -/
theorem trip_len (f : List Bool -> List Bool) (n m K : Nat) (hf : forall w, w.length <= n -> (f w).length <= K)
    (p : Nat × Nat) (hp : p ∈ splits m) (adv : List Bool) (k : Nat × Nat) :
    n * p.1 <= n * m /\ (pre0 f n p adv k).length <= m * K /\ (suf0 f n p adv k).length <= m * K := by
  have hm := mem_splits m p hp
  have h1 : p.1 <= m := by
    rw [<- hm, Nat.add_assoc]
    exact Nat.le_add_right _ _
  have h2 : p.2 <= m := by
    rw [<- hm]
    exact Nat.le_add_left _ _
  exact And.intro (Nat.mul_le_mul_left n h1)
    (And.intro (Nat.le_trans (fimg_le f n K hf p.1 _) (Nat.mul_le_mul_right K h1))
      (Nat.le_trans (fimg_le f n K hf p.2 _) (Nat.mul_le_mul_right K h2)))

theorem trip_U (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) (k : Nat × Nat)
    (y : List Bool) : pre0 f n p adv k ++ (y ++ suf0 f n p adv k) = Found.Owf323.U f n p adv k y := rfl

end Found.Owf327

#print axioms Found.Owf327.succ_mul'
#print axioms Found.Owf327.fimg_le
#print axioms Found.Owf327.mem_appT
#print axioms Found.Owf327.mem_trip_inv
#print axioms Found.Owf327.mem_cands_inv
#print axioms Found.Owf327.len_appT
#print axioms Found.Owf327.len_trip
#print axioms Found.Owf327.len_cands
#print axioms Found.Owf327.len_map'
#print axioms Found.Owf327.tl_len
#print axioms Found.Owf327.codeT_le
#print axioms Found.Owf327.take_le
#print axioms Found.Owf327.trip_len
#print axioms Found.Owf327.trip_U
