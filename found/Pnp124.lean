/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 124. found/Pnp124 -- sequences and forced positions (proof complexity ladder,
  step 2: counting test inputs).

  allSeq c n lists c ^ n sequences f with f i < c for i < n (built position by position with
  extF). A test t p f at each position p looks only at f on positions <= p; at a forced
  position at most one value passes, whatever came before. Then the sequences passing all
  tests below n number at most c ^ (n - F), where F is the number of forced positions below n;
  stated without subtraction:
    #{f in allSeq c n : all tests pass} * c ^ F <= c ^ n.
  Proved:
    * allSeq_len, allSeq_rng: the list;
    * lsum_cm, lsum_mapL, lsum_mul_r, lsum_const_eq, le_one_unique: counting tools;
    * forced_count: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp123

namespace Found.Pnp124

open Found.Pnp65 (bv selN cntI)
open Found.Pnp90 (allI)
open Found.Pnp115 (Pw lsum lsum_le lsum_const_le mem_cons_cases beq_eq beq_self and_true_l and_true_r one_mul')
open Found.Pnp116 (mem_app len_app)
open Found.Pnp119 (cm mem_cm mem_cm_of)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp123 (Dist)
open Found.Pnp98 (mul_le_r add_mul' mul_add')
open Found.Pnp99 (mul_le_l' mul_assoc')
open Found.Pnp114 (mul_one')

def rng : Nat -> List Nat
  | 0 => []
  | c + 1 => c :: rng c

theorem mem_rng : forall (c v : Nat), v ∈ rng c -> v < c
  | 0, _, h => nomatch h
  | c + 1, v, h => by
    cases mem_cons_cases h with
    | inl q => rw [q]; exact Nat.lt_succ_self c
    | inr h2 => exact Nat.lt_succ_of_lt (mem_rng c v h2)

theorem mem_rng_of : forall (c v : Nat), v < c -> v ∈ rng c
  | 0, v, h => absurd h (Nat.not_lt_zero v)
  | c + 1, v, h => by
    cases Found.Pnp115.lt_succ_cases h with
    | inl l => exact List.Mem.tail c (mem_rng_of c v l)
    | inr e => rw [e]; exact List.Mem.head _

theorem rng_dist : forall c, Dist (rng c)
  | 0 => True.intro
  | c + 1 => And.intro (fun w hw e => Nat.lt_irrefl c (e ▸ mem_rng c w hw)) (rng_dist c)

theorem len_rng : forall c, (rng c).length = c
  | 0 => rfl
  | c + 1 => congrArg (· + 1) (len_rng c)

def extF (f : Nat -> Nat) (p v : Nat) (i : Nat) : Nat := selN (Nat.beq i p) v (f i)

theorem beq_lt (i p : Nat) (h : i < p) : Nat.beq i p = false := by
  cases e : Nat.beq i p with
  | false => rfl
  | true => rw [beq_eq i p e] at h; exact absurd h (Nat.lt_irrefl p)

theorem extF_at (f : Nat -> Nat) (p v : Nat) : extF f p v p = v := by
  show selN (Nat.beq p p) v (f p) = v
  rw [beq_self]
  rfl

theorem extF_lt (f : Nat -> Nat) (p v i : Nat) (h : i < p) : extF f p v i = f i := by
  show selN (Nat.beq i p) v (f i) = f i
  rw [beq_lt i p h]
  rfl

def allSeq (c : Nat) : Nat -> List (Nat -> Nat)
  | 0 => [fun _ => 0]
  | n + 1 => cm (fun f => mapL (fun v => extF f n v) (rng c)) (allSeq c n)

/-! Counting tools. -/

theorem lsum_app {α : Type} (h : α -> Nat) (B : List α) : forall A : List α, lsum h (A ++ B) = lsum h A + lsum h B
  | [] => (Nat.zero_add _).symm
  | a :: A => by
    show h a + lsum h (A ++ B) = h a + lsum h A + lsum h B
    rw [lsum_app h B A, Nat.add_assoc]

theorem lsum_cm {α β : Type} (h : β -> Nat) (f : α -> List β) : forall L : List α,
    lsum h (cm f L) = lsum (fun u => lsum h (f u)) L
  | [] => rfl
  | u :: L => by
    show lsum h (f u ++ cm f L) = lsum h (f u) + lsum (fun u => lsum h (f u)) L
    rw [lsum_app, lsum_cm h f L]

theorem lsum_mapL {α β : Type} (h : β -> Nat) (f : α -> β) : forall L : List α,
    lsum h (mapL f L) = lsum (fun u => h (f u)) L
  | [] => rfl
  | u :: L => congrArg (h (f u) + ·) (lsum_mapL h f L)

theorem lsum_mul_r {α : Type} (h : α -> Nat) (M : Nat) : forall L : List α, lsum (fun u => h u * M) L = lsum h L * M
  | [] => (Found.Pnp97.zero_mul' M).symm
  | u :: L => by
    show h u * M + lsum (fun u => h u * M) L = (h u + lsum h L) * M
    rw [lsum_mul_r h M L, add_mul']

theorem lsum_const_eq {α : Type} (c : Nat) : forall L : List α, lsum (fun _ => c) L = L.length * c
  | [] => (Found.Pnp97.zero_mul' c).symm
  | _ :: L => by
    show c + lsum (fun _ => c) L = (L.length + 1) * c
    rw [lsum_const_eq c L, add_mul', one_mul', Nat.add_comm]

theorem len_cm {α β : Type} (f : α -> List β) : forall L : List α, (cm f L).length = lsum (fun u => (f u).length) L
  | [] => rfl
  | u :: L => by
    show (f u ++ cm f L).length = (f u).length + lsum (fun u => (f u).length) L
    rw [len_app, len_cm f L]

theorem len_mapL {α β : Type} (f : α -> β) : forall L : List α, (mapL f L).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_mapL f L)

theorem allSeq_len (c : Nat) : forall n, (allSeq c n).length = c ^ n
  | 0 => rfl
  | n + 1 => by
    show (cm (fun f => mapL (fun v => extF f n v) (rng c)) (allSeq c n)).length = c ^ n * c
    rw [len_cm]
    have e : lsum (fun f => (mapL (fun v => extF f n v) (rng c)).length) (allSeq c n) = lsum (fun _ => c) (allSeq c n) := by
      refine Nat.le_antisymm (lsum_le _ _ _ (fun f _ => ?_)) (lsum_le _ _ _ (fun f _ => ?_))
      · rw [len_mapL, len_rng]; exact Nat.le_refl c
      · rw [len_mapL, len_rng]; exact Nat.le_refl c
    rw [e, lsum_const_eq, allSeq_len c n]

theorem allSeq_rng (c : Nat) : forall (n : Nat) (f : Nat -> Nat), f ∈ allSeq c n -> forall i, i < n -> f i < c
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, f, h, i, hi => by
    cases mem_cm _ f _ h with
    | intro g hg =>
      have hm : f ∈ mapL (fun v => extF g n v) (rng c) := hg.2
      have ex : forall L : List Nat, f ∈ mapL (fun v => extF g n v) L -> Exists fun v => v ∈ L /\ f = extF g n v := by
        intro L
        induction L with
        | nil => intro h'; exact nomatch h'
        | cons v L ih =>
          intro h'
          cases mem_cons_cases h' with
          | inl q => exact Exists.intro v (And.intro (List.Mem.head L) q)
          | inr h2 =>
            cases ih h2 with
            | intro w hw => exact Exists.intro w (And.intro (List.Mem.tail v hw.1) hw.2)
      cases ex (rng c) hm with
      | intro v hv =>
        rw [hv.2]
        cases Found.Pnp115.lt_succ_cases hi with
        | inl l => rw [extF_lt g n v i l]; exact allSeq_rng c n g hg.1 i l
        | inr e => rw [e, extF_at]; exact mem_rng c v hv.1

/-- At most one element of a list of distinct numbers satisfies a property with at most one witness. -/
theorem le_one_unique (P : Nat -> Bool) : forall L : List Nat, Dist L ->
    (forall v w, v ∈ L -> w ∈ L -> P v = true -> P w = true -> v = w) -> lsum (fun v => bv (P v)) L <= 1
  | [], _, _ => Nat.zero_le 1
  | v :: L, hd, hu => by
    show bv (P v) + lsum (fun v => bv (P v)) L <= 1
    cases e : P v with
    | false =>
      show 0 + _ <= 1
      rw [Nat.zero_add]
      exact le_one_unique P L hd.2 (fun a b ha hb => hu a b (List.Mem.tail v ha) (List.Mem.tail v hb))
    | true =>
      have z : lsum (fun v => bv (P v)) L = 0 := Found.Pnp115.lsum_zero_of _ L (fun w hw => by
        cases ew : P w with
        | false => rfl
        | true => exact absurd (hu v w (List.Mem.head L) (List.Mem.tail v hw) e ew) (hd.1 w hw))
      exact Nat.le_of_eq (congrArg (bv true + ·) z)

/-! Forced positions. -/

def good (t : Nat -> (Nat -> Nat) -> Bool) (n : Nat) (f : Nat -> Nat) : Bool := allI (fun p => t p f) n

theorem good_ext (t : Nat -> (Nat -> Nat) -> Bool)
    (loc : forall p f f', (forall i, i <= p -> f i = f' i) -> t p f = t p f') (f : Nat -> Nat) (n v : Nat) :
    forall k, k <= n -> allI (fun p => t p (extF f n v)) k = allI (fun p => t p f) k
  | 0, _ => rfl
  | k + 1, hk => by
    show (allI (fun p => t p (extF f n v)) k && t k (extF f n v)) = (allI (fun p => t p f) k && t k f)
    rw [good_ext t loc f n v k (Nat.le_of_succ_le hk),
      loc k (extF f n v) f (fun i hi => extF_lt f n v i (Nat.lt_of_le_of_lt hi hk))]

theorem forced_count (c : Nat) (t : Nat -> (Nat -> Nat) -> Bool) (forced : Nat -> Bool)
    (loc : forall p f f', (forall i, i <= p -> f i = f' i) -> t p f = t p f')
    (uniq : forall p f, forced p = true -> forall v w, t p (extF f p v) = true -> t p (extF f p w) = true -> v = w) :
    forall n, lsum (fun f => bv (good t n f)) (allSeq c n) * c ^ (cntI forced n) <= c ^ n
  | 0 => by
    show (bv true + 0) * 1 <= 1
    exact Nat.le_refl 1
  | n + 1 => by
    have inner : forall f, lsum (fun v => bv (good t (n + 1) (extF f n v))) (rng c) <= bv (good t n f) * selN (forced n) 1 c := by
      intro f
      have e1 : forall v, good t (n + 1) (extF f n v) = (good t n f && t n (extF f n v)) := by
        intro v
        show (allI (fun p => t p (extF f n v)) n && t n (extF f n v)) = (good t n f && t n (extF f n v))
        rw [good_ext t loc f n v n (Nat.le_refl n)]
        rfl
      have e2 : lsum (fun v => bv (good t (n + 1) (extF f n v))) (rng c) =
          lsum (fun v => bv (good t n f && t n (extF f n v))) (rng c) :=
        Nat.le_antisymm (lsum_le _ _ _ (fun v _ => by rw [e1 v]; exact Nat.le_refl _))
          (lsum_le _ _ _ (fun v _ => by rw [e1 v]; exact Nat.le_refl _))
      rw [e2]
      cases eg : good t n f with
      | false =>
        have z := Found.Pnp115.lsum_zero_of (fun v => bv (false && t n (extF f n v))) (rng c) (fun _ _ => rfl)
        rw [z]
        exact Nat.zero_le _
      | true =>
        show lsum (fun v => bv (true && t n (extF f n v))) (rng c) <= 1 * selN (forced n) 1 c
        rw [one_mul']
        cases ef : forced n with
        | true =>
          show lsum (fun v => bv (true && t n (extF f n v))) (rng c) <= selN true 1 c
          exact le_one_unique (fun v => true && t n (extF f n v)) (rng c) (rng_dist c)
            (fun v w _ _ hv hw => uniq n f ef v w hv hw)
        | false =>
          show lsum (fun v => bv (true && t n (extF f n v))) (rng c) <= selN false 1 c
          have t1 := lsum_const_le (fun v => bv (true && t n (extF f n v))) 1 (rng c)
            (fun v _ => Found.Pnp107.bv_le1 _)
          rw [len_rng, mul_one'] at t1
          exact t1
    have hstep : lsum (fun f => bv (good t (n + 1) f)) (allSeq c (n + 1)) <=
        lsum (fun f => bv (good t n f)) (allSeq c n) * selN (forced n) 1 c := by
      show lsum (fun f => bv (good t (n + 1) f)) (cm (fun f => mapL (fun v => extF f n v) (rng c)) (allSeq c n)) <= _
      rw [lsum_cm, <- lsum_mul_r]
      refine lsum_le _ _ _ (fun f _ => ?_)
      rw [lsum_mapL]
      exact inner f
    have ih := forced_count c t forced loc uniq n
    show lsum (fun f => bv (good t (n + 1) f)) (allSeq c (n + 1)) * c ^ (cntI forced n + bv (forced n)) <= c ^ n * c
    cases ef : forced n with
    | true =>
      rw [ef] at hstep
      have hstep' := Nat.le_trans hstep (Nat.le_of_eq (mul_one' _))
      show lsum (fun f => bv (good t (n + 1) f)) (allSeq c (n + 1)) * (c ^ (cntI forced n) * c) <= c ^ n * c
      rw [<- mul_assoc']
      exact mul_le_r (Nat.le_trans (mul_le_r hstep' _) ih) c
    | false =>
      rw [ef] at hstep
      have hstep' : lsum (fun f => bv (good t (n + 1) f)) (allSeq c (n + 1)) <=
          lsum (fun f => bv (good t n f)) (allSeq c n) * c := hstep
      show lsum (fun f => bv (good t (n + 1) f)) (allSeq c (n + 1)) * c ^ (cntI forced n) <= c ^ n * c
      refine Nat.le_trans (mul_le_r hstep' _) ?_
      rw [mul_assoc', Nat.mul_comm c, <- mul_assoc']
      exact mul_le_r ih c

end Found.Pnp124

#print axioms Found.Pnp124.mem_rng
#print axioms Found.Pnp124.mem_rng_of
#print axioms Found.Pnp124.rng_dist
#print axioms Found.Pnp124.len_rng
#print axioms Found.Pnp124.beq_lt
#print axioms Found.Pnp124.extF_at
#print axioms Found.Pnp124.extF_lt
#print axioms Found.Pnp124.lsum_app
#print axioms Found.Pnp124.lsum_cm
#print axioms Found.Pnp124.lsum_mapL
#print axioms Found.Pnp124.lsum_mul_r
#print axioms Found.Pnp124.lsum_const_eq
#print axioms Found.Pnp124.len_cm
#print axioms Found.Pnp124.len_mapL
#print axioms Found.Pnp124.allSeq_len
#print axioms Found.Pnp124.allSeq_rng
#print axioms Found.Pnp124.le_one_unique
#print axioms Found.Pnp124.good_ext
#print axioms Found.Pnp124.forced_count
