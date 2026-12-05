/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 115. found/Pnp115 -- the sunflower lemma (Erdos--Rado), the combinatorial tool of
  the approximation method for the monotone real circuit lower bound (proof complexity ladder,
  step 2: cutting planes).

  Sets are Boolean functions on the ground set {0, ..., m-1}. The lemma is proved for families
  above a base set B: every member contains B, the parts outside B are nonempty with at most l
  elements, and the members are pairwise different. If such a family has more than Sb q l
  members, where Sb q 0 = 0 and Sb q (l+1) = q (l+1) (Sb q l + 1), then q + 1 of its members
  form a sunflower: pairwise different, with one common pairwise intersection (the core).
  Proof: a greedy pairwise disjoint subfamily (outside B); if it has q + 1 members they form a
  sunflower with core B; otherwise its union has at most q (l+1) points, every member meets it,
  so one point x lies in more than Sb q l + 1 members, and the family of those members above
  B + {x} (at most one of them is exactly B + {x}) gives the sunflower by induction. Proved:
    * mem_filt, pw_filt, mem_take, pw_take, len_take, pw_imp: lists;
    * grd_mem, grd_keep, grd_pw, grd_cov: the greedy disjoint subfamily;
    * swapS, mul_lsum, sumI_mul_r, lsum_const_le, sumI_pos: counting;
    * findx: a point with a large count, or a uniform bound;
    * card_split, cnt_le_one, fixed_set: the induction step's size and count;
    * sunflower: the lemma.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp114

namespace Found.Pnp115

open Found.Pnp65 (bv anyI anyI_true anyI_false or_true_r)
open Found.Pnp95 (sumI)
open Found.Pnp96 (anyI_ex sumI_le)
open Found.Pnp97 (sumI_add sumI_ext sumI_zero zero_mul')
open Found.Pnp98 (mul_add' add_mul' mul_le_r)
open Found.Pnp99 (mul_le_l')
open Found.Pnp106 (sumI_ext_lt)

/-- Pairwise relation along a list (each element with every later one). -/
def Pw {α : Type} (R : α -> α -> Prop) : List α -> Prop
  | [] => True
  | a :: l => (forall b, b ∈ l -> R a b) /\ Pw R l

def SetEq (m : Nat) (S T : Nat -> Bool) : Prop := forall i, i < m -> S i = T i

def SubB (m : Nat) (B S : Nat -> Bool) : Prop := forall i, i < m -> B i = true -> S i = true

/-- The part of S outside B. -/
def dif (B S : Nat -> Bool) (i : Nat) : Bool := S i && !(B i)

def nonE (m : Nat) (B S : Nat -> Bool) : Bool := anyI (dif B S) m

def card (m : Nat) (S : Nat -> Bool) : Nat := sumI (fun i => bv (S i)) m

/-- S and T meet outside B. -/
def meets (m : Nat) (B S T : Nat -> Bool) : Bool := anyI (fun i => dif B S i && dif B T i) m

def Sunflower (m : Nat) (C : Nat -> Bool) (W : List (Nat -> Bool)) : Prop :=
  Pw (fun S T => (forall i, i < m -> (S i && T i) = C i) /\ Not (SetEq m S T)) W

def Sb (q : Nat) : Nat -> Nat
  | 0 => 0
  | l + 1 => q * (l + 1) * (Sb q l + 1)

/-! Lists. -/

def lsum {α : Type} (h : α -> Nat) : List α -> Nat
  | [] => 0
  | a :: l => h a + lsum h l

def consB {α : Type} (b : Bool) (a : α) (l : List α) : List α :=
  match b with
  | true => a :: l
  | false => l

def filt {α : Type} (r : α -> Bool) : List α -> List α
  | [] => []
  | a :: l => consB (r a) a (filt r l)

def takeL {α : Type} : Nat -> List α -> List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: takeL n l

def anyL {α : Type} (g : α -> Bool) : List α -> Bool
  | [] => false
  | a :: l => g a || anyL g l

theorem mem_cons_cases {α : Type} {x a : α} {l : List α} (h : x ∈ a :: l) : x = a \/ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h2 => exact Or.inr h2

theorem mem_filt {α : Type} (r : α -> Bool) (x : α) : forall L : List α, x ∈ filt r L -> x ∈ L /\ r x = true
  | [], h => nomatch h
  | a :: l, h => by
    cases e : r a with
    | true =>
      have t : filt r (a :: l) = a :: filt r l := congrArg (fun b => consB b a (filt r l)) e
      rw [t] at h
      cases mem_cons_cases h with
      | inl q => rw [q]; exact And.intro (List.Mem.head l) e
      | inr h2 => exact And.intro (List.Mem.tail a (mem_filt r x l h2).1) (mem_filt r x l h2).2
    | false =>
      have t : filt r (a :: l) = filt r l := congrArg (fun b => consB b a (filt r l)) e
      rw [t] at h
      exact And.intro (List.Mem.tail a (mem_filt r x l h).1) (mem_filt r x l h).2

theorem pw_filt {α : Type} (R : α -> α -> Prop) (r : α -> Bool) : forall L : List α, Pw R L -> Pw R (filt r L)
  | [], _ => True.intro
  | a :: l, h => by
    cases e : r a with
    | true =>
      have t : filt r (a :: l) = a :: filt r l := congrArg (fun b => consB b a (filt r l)) e
      rw [t]
      exact And.intro (fun b hb => h.1 b (mem_filt r b l hb).1) (pw_filt R r l h.2)
    | false =>
      have t : filt r (a :: l) = filt r l := congrArg (fun b => consB b a (filt r l)) e
      rw [t]
      exact pw_filt R r l h.2

theorem mem_take {α : Type} (x : α) : forall (n : Nat) (L : List α), x ∈ takeL n L -> x ∈ L
  | 0, _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | n + 1, a :: l, h => by
    cases mem_cons_cases h with
    | inl q => rw [q]; exact List.Mem.head l
    | inr h2 => exact List.Mem.tail a (mem_take x n l h2)

theorem pw_take {α : Type} (R : α -> α -> Prop) : forall (n : Nat) (L : List α), Pw R L -> Pw R (takeL n L)
  | 0, _, _ => True.intro
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: l, h => And.intro (fun b hb => h.1 b (mem_take b n l hb)) (pw_take R n l h.2)

theorem len_take {α : Type} : forall (n : Nat) (L : List α), n <= L.length -> (takeL n L).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: l, h => congrArg (· + 1) (len_take n l (Nat.le_of_succ_le_succ h))

theorem pw_imp {α : Type} (R R' : α -> α -> Prop) : forall L : List α,
    (forall a b, a ∈ L -> b ∈ L -> R a b -> R' a b) -> Pw R L -> Pw R' L
  | [], _, _ => True.intro
  | a :: l, hi, h => And.intro
      (fun b hb => hi a b (List.Mem.head l) (List.Mem.tail a hb) (h.1 b hb))
      (pw_imp R R' l (fun x y hx hy => hi x y (List.Mem.tail a hx) (List.Mem.tail a hy)) h.2)

theorem anyL_true {α : Type} (g : α -> Bool) (x : α) (hx : g x = true) : forall L : List α, x ∈ L -> anyL g L = true
  | [], h => nomatch h
  | a :: l, h => by
    cases mem_cons_cases h with
    | inl q =>
      rw [<- q]
      exact congrArg (· || anyL g l) hx
    | inr h2 =>
      show (g a || anyL g l) = true
      rw [anyL_true g x hx l h2]
      exact or_true_r _

theorem bv_or_le (a b : Bool) : bv (a || b) <= bv a + bv b := by
  cases a <;> cases b <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact Nat.le_succ _

theorem bv_anyL_le {α : Type} (g : α -> Bool) : forall L : List α, bv (anyL g L) <= lsum (fun a => bv (g a)) L
  | [] => Nat.le_refl 0
  | a :: l => Nat.le_trans (bv_or_le (g a) (anyL g l)) (Nat.add_le_add_left (bv_anyL_le g l) _)

/-! Counting. -/

theorem one_mul' : forall c : Nat, 1 * c = c
  | 0 => rfl
  | c + 1 => congrArg (· + 1) (one_mul' c)

theorem len_lsum {α : Type} : forall L : List α, L.length = lsum (fun _ => 1) L
  | [] => rfl
  | _ :: l => by
    show l.length + 1 = 1 + lsum (fun _ => 1) l
    rw [len_lsum l, Nat.add_comm]

theorem lsum_le {α : Type} (h h' : α -> Nat) : forall L : List α, (forall a, a ∈ L -> h a <= h' a) -> lsum h L <= lsum h' L
  | [], _ => Nat.le_refl 0
  | a :: l, hl => Nat.add_le_add (hl a (List.Mem.head l)) (lsum_le h h' l (fun b hb => hl b (List.Mem.tail a hb)))

theorem swapS {α : Type} (f : α -> Nat -> Nat) (k : Nat) : forall L : List α,
    sumI (fun i => lsum (fun a => f a i) L) k = lsum (fun a => sumI (f a) k) L
  | [] => sumI_zero k
  | a :: l => by
    show sumI (fun i => f a i + lsum (fun a => f a i) l) k = sumI (f a) k + lsum (fun a => sumI (f a) k) l
    rw [sumI_add (fun i => f a i) (fun i => lsum (fun a => f a i) l) k, swapS f k l]

theorem mul_lsum {α : Type} (c : Nat) (h : α -> Nat) : forall L : List α, c * lsum h L = lsum (fun a => c * h a) L
  | [] => rfl
  | a :: l => by
    show c * (h a + lsum h l) = c * h a + lsum (fun a => c * h a) l
    rw [mul_add', mul_lsum c h l]

theorem sumI_mul_r (h : Nat -> Nat) (M : Nat) : forall k, sumI (fun i => h i * M) k = sumI h k * M
  | 0 => (zero_mul' M).symm
  | k + 1 => by
    show sumI (fun i => h i * M) k + h k * M = (sumI h k + h k) * M
    rw [sumI_mul_r h M k, add_mul']

theorem lsum_const_le {α : Type} (h : α -> Nat) (c : Nat) : forall L : List α, (forall a, a ∈ L -> h a <= c) ->
    lsum h L <= L.length * c
  | [], _ => Nat.zero_le _
  | a :: l, hl => by
    show h a + lsum h l <= (l.length + 1) * c
    rw [add_mul', one_mul', Nat.add_comm (l.length * c)]
    exact Nat.add_le_add (hl a (List.Mem.head l)) (lsum_const_le h c l (fun b hb => hl b (List.Mem.tail a hb)))

theorem lt_succ_cases {i k : Nat} (h : i < k + 1) : i < k \/ i = k := by
  cases Nat.lt_or_ge i k with
  | inl l => exact Or.inl l
  | inr g => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) g)

theorem sumI_pos (h : Nat -> Nat) (j : Nat) (hj : 1 <= h j) : forall k, j < k -> 1 <= sumI h k
  | 0, hk => absurd hk (Nat.not_succ_le_zero j)
  | k + 1, hk => by
    show 1 <= sumI h k + h k
    cases lt_succ_cases hk with
    | inl l => exact Nat.le_trans (sumI_pos h j hj k l) (Nat.le_add_right _ _)
    | inr e => rw [<- e]; exact Nat.le_trans hj (Nat.le_add_left _ _)

theorem findx (g : Nat -> Bool) (c : Nat -> Nat) (M : Nat) : forall k,
    (Exists fun i => i < k /\ g i = true /\ M < c i) \/ (forall i, i < k -> g i = true -> c i <= M)
  | 0 => Or.inr (fun i hi _ => absurd hi (Nat.not_succ_le_zero i))
  | k + 1 => by
    cases findx g c M k with
    | inl ex =>
      cases ex with
      | intro i hi => exact Or.inl (Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2))
    | inr al =>
      cases eg : g k with
      | false =>
        refine Or.inr (fun i hi hg => ?_)
        cases lt_succ_cases hi with
        | inl l => exact al i l hg
        | inr e => rw [e, eg] at hg; exact Bool.noConfusion hg
      | true =>
        cases Nat.lt_or_ge M (c k) with
        | inl l => exact Or.inl (Exists.intro k (And.intro (Nat.lt_succ_self k) (And.intro eg l)))
        | inr g' =>
          refine Or.inr (fun i hi hg => ?_)
          cases lt_succ_cases hi with
          | inl l => exact al i l hg
          | inr e => rw [e]; exact g'

/-! The greedy disjoint subfamily. -/

def allDj (m : Nat) (B S : Nat -> Bool) : List (Nat -> Bool) -> Bool
  | [] => true
  | T :: K => !(meets m B S T) && allDj m B S K

def cIf (b : Bool) (S : Nat -> Bool) (K : List (Nat -> Bool)) : List (Nat -> Bool) :=
  match b with
  | true => S :: K
  | false => K

def grd (m : Nat) (B : Nat -> Bool) : List (Nat -> Bool) -> List (Nat -> Bool) -> List (Nat -> Bool)
  | [], K => K
  | S :: L, K => grd m B L (cIf (allDj m B S K) S K)

def Dj (m : Nat) (B : Nat -> Bool) (S T : Nat -> Bool) : Prop := meets m B S T = false

theorem allDj_true (m : Nat) (B S : Nat -> Bool) : forall K : List (Nat -> Bool), allDj m B S K = true ->
    forall T, T ∈ K -> meets m B S T = false
  | [], _, _, hT => nomatch hT
  | T' :: K, h, T, hT => by
    have h' : (!(meets m B S T') && allDj m B S K) = true := h
    cases e1 : meets m B S T' with
    | true => rw [e1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e1] at h'
      cases mem_cons_cases hT with
      | inl q => rw [q]; exact e1
      | inr h2 => exact allDj_true m B S K h' T h2

theorem allDj_false (m : Nat) (B S : Nat -> Bool) : forall K : List (Nat -> Bool), allDj m B S K = false ->
    Exists fun T => T ∈ K /\ meets m B S T = true
  | [], h => Bool.noConfusion h
  | T' :: K, h => by
    have h' : (!(meets m B S T') && allDj m B S K) = false := h
    cases e1 : meets m B S T' with
    | true => exact Exists.intro T' (And.intro (List.Mem.head K) e1)
    | false =>
      rw [e1] at h'
      cases allDj_false m B S K h' with
      | intro T hT => exact Exists.intro T (And.intro (List.Mem.tail T' hT.1) hT.2)

theorem cIf_keep (b : Bool) (S T : Nat -> Bool) (K : List (Nat -> Bool)) (h : T ∈ K) : T ∈ cIf b S K := by
  cases b with
  | true => exact List.Mem.tail S h
  | false => exact h

theorem grd_keep (m : Nat) (B : Nat -> Bool) : forall (L K : List (Nat -> Bool)) (T : Nat -> Bool), T ∈ K -> T ∈ grd m B L K
  | [], _, _, h => h
  | S :: L, K, T, h => grd_keep m B L _ T (cIf_keep _ S T K h)

theorem grd_mem (m : Nat) (B : Nat -> Bool) : forall (L K : List (Nat -> Bool)) (T : Nat -> Bool), T ∈ grd m B L K ->
    T ∈ L \/ T ∈ K
  | [], _, _, h => Or.inr h
  | S :: L, K, T, h => by
    cases grd_mem m B L _ T h with
    | inl l => exact Or.inl (List.Mem.tail S l)
    | inr k =>
      cases e : allDj m B S K with
      | true =>
        have t : cIf (allDj m B S K) S K = S :: K := congrArg (fun b => cIf b S K) e
        rw [t] at k
        cases mem_cons_cases k with
        | inl q => rw [q]; exact Or.inl (List.Mem.head L)
        | inr k2 => exact Or.inr k2
      | false =>
        have t : cIf (allDj m B S K) S K = K := congrArg (fun b => cIf b S K) e
        rw [t] at k
        exact Or.inr k

theorem grd_pw (m : Nat) (B : Nat -> Bool) : forall (L K : List (Nat -> Bool)), Pw (Dj m B) K -> Pw (Dj m B) (grd m B L K)
  | [], _, h => h
  | S :: L, K, h => by
    refine grd_pw m B L _ ?_
    cases e : allDj m B S K with
    | true => exact And.intro (fun T hT => allDj_true m B S K e T hT) h
    | false => exact h

theorem meets_self (m : Nat) (B S : Nat -> Bool) (h : nonE m B S = true) : meets m B S S = true := by
  cases anyI_ex (dif B S) m h with
  | intro j hj =>
    refine anyI_true _ j ?_ m hj.1
    exact congrArg (fun b => b && b) hj.2

theorem grd_cov (m : Nat) (B : Nat -> Bool) : forall (L K : List (Nat -> Bool)) (S : Nat -> Bool), S ∈ L ->
    nonE m B S = true -> Exists fun T => T ∈ grd m B L K /\ meets m B S T = true
  | [], _, _, h, _ => nomatch h
  | S' :: L, K, S, h, hn => by
    cases mem_cons_cases h with
    | inr h2 => exact grd_cov m B L _ S h2 hn
    | inl e =>
      rw [e] at hn
      rw [e]
      cases e2 : allDj m B S' K with
      | true =>
        have t : cIf (allDj m B S' K) S' K = S' :: K := congrArg (fun b => cIf b S' K) e2
        refine Exists.intro S' (And.intro ?_ (meets_self m B S' hn))
        show S' ∈ grd m B L (cIf (allDj m B S' K) S' K)
        rw [t]
        exact grd_keep m B L _ S' (List.Mem.head K)
      | false =>
        cases allDj_false m B S' K e2 with
        | intro T hT => exact Exists.intro T (And.intro (grd_keep m B L _ T (cIf_keep _ S' T K hT.1)) hT.2)

/-! Pieces of the main step. -/

theorem core_bool (s t b : Bool) (hs : b = true -> s = true) (ht : b = true -> t = true)
    (hd : ((s && !b) && (t && !b)) = false) : (s && t) = b := by
  cases s <;> cases t <;> cases b <;>
    first | rfl | exact Bool.noConfusion (hs rfl) | exact Bool.noConfusion (ht rfl) | exact Bool.noConfusion hd

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_true_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

/-- Disjoint (outside B) members above B form a sunflower with core B. -/
theorem dj_sun (m : Nat) (B : Nat -> Bool) (S T : Nat -> Bool) (hS : SubB m B S) (hT : SubB m B T)
    (hn : nonE m B S = true) (hd : Dj m B S T) :
    (forall i, i < m -> (S i && T i) = B i) /\ Not (SetEq m S T) := by
  refine And.intro (fun i hi => ?_) (fun he => ?_)
  · exact core_bool (S i) (T i) (B i) (hS i hi) (hT i hi) (anyI_false _ m hd i hi)
  · cases anyI_ex (dif B S) m hn with
    | intro j hj =>
      have hj' : dif B T j = true := by
        show (T j && !(B j)) = true
        rw [<- he j hj.1]; exact hj.2
      have t : meets m B S T = true := by
        refine anyI_true _ j ?_ m hj.1
        show (dif B S j && dif B T j) = true
        rw [hj.2, hj']
        try rfl
      rw [hd] at t
      exact Bool.noConfusion t

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq_eq a b h)

theorem beq_self : forall a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

/-- The new base B + {x}. -/
def addB (B : Nat -> Bool) (x : Nat) (i : Nat) : Bool := B i || Nat.beq i x

theorem sumI_one_more (f g : Nat -> Nat) (x : Nat) (hf : f x = 1) (hg : g x = 0)
    (he : forall i, Nat.beq i x = false -> f i = g i) : forall k, x < k -> sumI f k = sumI g k + 1
  | 0, h => absurd h (Nat.not_succ_le_zero x)
  | k + 1, h => by
    show sumI f k + f k = sumI g k + g k + 1
    cases lt_succ_cases h with
    | inl l =>
      have ek : f k = g k := by
        apply he
        cases e : Nat.beq k x with
        | false => rfl
        | true =>
          have q := beq_eq k x e
          rw [q] at l
          exact absurd l (Nat.lt_irrefl x)
      rw [sumI_one_more f g x hf hg he k l, ek, Nat.add_right_comm]
    | inr e =>
      have es : sumI f k = sumI g k := by
        refine sumI_ext_lt f g k (fun i hi => he i ?_)
        cases eb : Nat.beq i x with
        | false => rfl
        | true =>
          have q := beq_eq i x eb
          rw [q, e] at hi
          exact absurd hi (Nat.lt_irrefl k)
      rw [es, <- e, hf, hg]
      try rfl

theorem card_split (m : Nat) (B S : Nat -> Bool) (x : Nat) (hx : x < m) (hS : dif B S x = true) :
    card m (dif B S) = card m (dif (addB B x) S) + 1 := by
  show sumI (fun i => bv (dif B S i)) m = sumI (fun i => bv (dif (addB B x) S i)) m + 1
  refine sumI_one_more _ _ x ?_ ?_ ?_ m hx
  · exact congrArg bv hS
  · show bv (S x && !(B x || Nat.beq x x)) = 0
    rw [beq_self x, or_true_r]
    cases S x <;> rfl
  · intro i hi
    show bv (S i && !(B i)) = bv (S i && !(B i || Nat.beq i x))
    rw [hi]
    cases B i <;> rfl

theorem lsum_zero_of {α : Type} (h : α -> Nat) : forall L : List α, (forall a, a ∈ L -> h a = 0) -> lsum h L = 0
  | [], _ => rfl
  | a :: l, hl => by
    show h a + lsum h l = 0
    rw [hl a (List.Mem.head l), lsum_zero_of h l (fun b hb => hl b (List.Mem.tail a hb))]

/-- At most one member of a family of pairwise different sets satisfies a condition that fixes the set. -/
theorem cnt_le_one (m : Nat) (p : (Nat -> Bool) -> Bool) : forall L : List (Nat -> Bool),
    Pw (fun S T => Not (SetEq m S T)) L ->
    (forall S T, S ∈ L -> T ∈ L -> p S = true -> p T = true -> SetEq m S T) -> lsum (fun S => bv (p S)) L <= 1
  | [], _, _ => Nat.zero_le 1
  | S :: L, hd, hp => by
    show bv (p S) + lsum (fun S => bv (p S)) L <= 1
    cases e : p S with
    | false =>
      show 0 + _ <= 1
      rw [Nat.zero_add]
      exact cnt_le_one m p L hd.2 (fun a b ha hb => hp a b (List.Mem.tail S ha) (List.Mem.tail S hb))
    | true =>
      have z : lsum (fun S => bv (p S)) L = 0 := lsum_zero_of _ L (fun T hT => by
        cases eT : p T with
        | false => rfl
        | true => exact absurd (hp S T (List.Mem.head L) (List.Mem.tail S hT) e eT) (hd.1 T hT))
      exact Nat.le_of_eq (congrArg (bv true + ·) z)

theorem lsum_filt {α : Type} (r : α -> Bool) : forall L : List α, (filt r L).length = lsum (fun a => bv (r a)) L
  | [] => rfl
  | a :: l => by
    cases e : r a with
    | true =>
      have t : filt r (a :: l) = a :: filt r l := congrArg (fun b => consB b a (filt r l)) e
      rw [t]
      show (filt r l).length + 1 = bv (r a) + lsum (fun a => bv (r a)) l
      rw [lsum_filt r l, e]
      exact Nat.add_comm _ _
    | false =>
      have t : filt r (a :: l) = filt r l := congrArg (fun b => consB b a (filt r l)) e
      rw [t]
      show (filt r l).length = bv (r a) + lsum (fun a => bv (r a)) l
      rw [lsum_filt r l, e]
      exact (Nat.zero_add _).symm

theorem bv_split (a b : Bool) : bv a = bv (a && b) + bv (a && !b) := by
  cases a <;> cases b <;> rfl

theorem lsum_split {α : Type} (p q : α -> Bool) (L : List α) :
    lsum (fun a => bv (p a)) L = lsum (fun a => bv (p a && q a)) L + lsum (fun a => bv (p a && !(q a))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    show bv (p a) + lsum (fun a => bv (p a)) l =
      (bv (p a && q a) + lsum (fun a => bv (p a && q a)) l) + (bv (p a && !(q a)) + lsum (fun a => bv (p a && !(q a))) l)
    rw [ih, bv_split (p a) (q a), Found.Pnp93.add4]

/-- A member above B containing x with nothing outside B + {x} is B + {x}. -/
theorem fixed_set (m : Nat) (B S : Nat -> Bool) (x : Nat) (hS : SubB m B S) (hx : S x = true)
    (he : nonE m (addB B x) S = false) : forall i, i < m -> S i = addB B x i := by
  intro i hi
  have z : (S i && !(B i || Nat.beq i x)) = false := anyI_false _ m he i hi
  show S i = (B i || Nat.beq i x)
  cases eB : B i with
  | true => rw [hS i hi eB]; rfl
  | false =>
    cases eb : Nat.beq i x with
    | true => rw [beq_eq i x eb]; exact hx
    | false =>
      rw [eB, eb] at z
      cases eS : S i with
      | false => rfl
      | true => rw [eS] at z; exact Bool.noConfusion z

/-! The lemma. -/

theorem sunflower (m q : Nat) : forall (l : Nat) (B : Nat -> Bool) (F : List (Nat -> Bool)),
    (forall S, S ∈ F -> SubB m B S) -> Pw (fun S T => Not (SetEq m S T)) F ->
    (forall S, S ∈ F -> nonE m B S = true /\ card m (dif B S) <= l) -> Sb q l < F.length ->
    Exists fun W : List (Nat -> Bool) => Exists fun C : Nat -> Bool =>
      Sunflower m C W /\ W.length = q + 1 /\ (forall S, S ∈ W -> S ∈ F)
  | 0, B, F, _, _, hsz, hlen => by
    cases F with
    | nil => exact absurd hlen (Nat.lt_irrefl 0)
    | cons S F =>
      have h := hsz S (List.Mem.head F)
      cases anyI_ex (dif B S) m h.1 with
      | intro j hj =>
        have p := sumI_pos (fun i => bv (dif B S i)) j (Nat.le_of_eq (congrArg bv hj.2).symm) m hj.1
        exact absurd (Nat.le_trans p h.2) (Nat.not_succ_le_zero 0)
  | l + 1, B, F, hsub, hdis, hsz, hlen => by
    have hK := grd_pw m B F [] True.intro
    have inF : forall S, S ∈ grd m B F [] -> S ∈ F := fun S hS => by
      cases grd_mem m B F [] S hS with
      | inl a => exact a
      | inr b => exact nomatch b
    cases Nat.lt_or_ge q (grd m B F []).length with
    | inl big =>
      -- q + 1 pairwise disjoint members: a sunflower with core B
      refine Exists.intro (takeL (q + 1) (grd m B F [])) (Exists.intro B (And.intro ?_ (And.intro ?_ ?_)))
      · refine pw_imp (Dj m B) _ _ ?_ (pw_take (Dj m B) (q + 1) _ hK)
        intro S T hS hT hd
        have hS' := inF S (mem_take S _ _ hS)
        have hT' := inF T (mem_take T _ _ hT)
        exact dj_sun m B S T (hsub S hS') (hsub T hT') (hsz S hS').1 hd
      · exact len_take (q + 1) _ big
      · intro S hS
        exact inF S (mem_take S _ _ hS)
    | inr small =>
      let K := grd m B F []
      let U : Nat -> Bool := fun i => anyL (fun T => dif B T i) K
      let cnt : Nat -> Nat := fun i => lsum (fun S => bv (dif B S i)) F
      cases findx U cnt (Sb q l + 1) m with
      | inr al =>
        -- every point of the union is in at most Sb q l + 1 members: too few members
        have hA : F.length <= sumI (fun i => bv (U i) * cnt i) m := by
          rw [len_lsum F]
          have t : lsum (fun _ => 1) F <= lsum (fun S => sumI (fun i => bv (U i) * bv (dif B S i)) m) F := by
            refine lsum_le _ _ F (fun S hS => ?_)
            cases grd_cov m B F [] S hS (hsz S hS).1 with
            | intro T hT =>
              cases anyI_ex _ m hT.2 with
              | intro j hj =>
                refine sumI_pos _ j ?_ m hj.1
                have d1 : dif B S j = true := and_true_l hj.2
                have d2 : dif B T j = true := and_true_r hj.2
                have u : U j = true := anyL_true (fun T => dif B T j) T d2 K hT.1
                exact Nat.le_of_eq (congr (congrArg (fun a b => bv a * bv b) u) d1).symm
          refine Nat.le_trans t (Nat.le_of_eq (Eq.trans (swapS (fun S i => bv (U i) * bv (dif B S i)) m F).symm ?_))
          exact sumI_ext _ _ (fun i => (mul_lsum (bv (U i)) (fun S => bv (dif B S i)) F).symm) m
        have hC : sumI (fun i => bv (U i) * cnt i) m <= sumI (fun i => bv (U i)) m * (Sb q l + 1) := by
          rw [<- sumI_mul_r]
          refine sumI_le _ _ m (fun i hi => ?_)
          cases eU : U i with
          | false => show 0 * cnt i <= 0 * (Sb q l + 1); rw [zero_mul', zero_mul']; exact Nat.le_refl 0
          | true => exact mul_le_l' (al i hi eU) (bv true)
        have hB : sumI (fun i => bv (U i)) m <= q * (l + 1) := by
          have t1 : sumI (fun i => bv (U i)) m <= sumI (fun i => lsum (fun T => bv (dif B T i)) K) m :=
            sumI_le _ _ m (fun i _ => bv_anyL_le (fun T => dif B T i) K)
          have t1' := Nat.le_trans t1 (Nat.le_of_eq (swapS (fun T i => bv (dif B T i)) m K))
          have t2 : lsum (fun T => sumI (fun i => bv (dif B T i)) m) K <= K.length * (l + 1) :=
            lsum_const_le _ _ K (fun T hT => (hsz T (inF T hT)).2)
          exact Nat.le_trans t1' (Nat.le_trans t2 (mul_le_r small (l + 1)))
        have hall : F.length <= Sb q (l + 1) :=
          Nat.le_trans hA (Nat.le_trans hC (mul_le_r hB (Sb q l + 1)))
        exact absurd (Nat.lt_of_lt_of_le hlen hall) (Nat.lt_irrefl _)
      | inl ex =>
        cases ex with
        | intro x hx =>
          -- the members containing x, above B + {x}
          let r : (Nat -> Bool) -> Bool := fun S => dif B S x && nonE m (addB B x) S
          have hF' := sunflower m q l (addB B x) (filt r F)
            (fun S hS => by
              have h := mem_filt r S F hS
              intro i hi hb
              cases eB : B i with
              | true => exact hsub S h.1 i hi eB
              | false =>
                have hb' : (B i || Nat.beq i x) = true := hb
                rw [eB] at hb'
                rw [beq_eq i x hb']
                exact and_true_l (and_true_l h.2))
            (pw_filt _ r F hdis)
            (fun S hS => by
              have h := mem_filt r S F hS
              refine And.intro (and_true_r h.2) ?_
              have e := card_split m B S x hx.1 (and_true_l h.2)
              have t := (hsz S h.1).2
              rw [e] at t
              exact Nat.le_of_succ_le_succ t)
            (by
              show Sb q l < (filt r F).length
              rw [lsum_filt r F]
              have s := lsum_split (fun S => dif B S x) (fun S => nonE m (addB B x) S) F
              have o : lsum (fun S => bv (dif B S x && !(nonE m (addB B x) S))) F <= 1 := by
                refine cnt_le_one m (fun S => dif B S x && !(nonE m (addB B x) S)) F hdis ?_
                intro S T hS hT hpS hpT
                have fS := fixed_set m B S x (hsub S hS) (and_true_l (and_true_l hpS)) (Found.Pnp91.not_true (and_true_r hpS))
                have fT := fixed_set m B T x (hsub T hT) (and_true_l (and_true_l hpT)) (Found.Pnp91.not_true (and_true_r hpT))
                intro i hi
                exact (fS i hi).trans (fT i hi).symm
              have h1 : lsum (fun S => bv (dif B S x)) F <= lsum (fun a => bv (r a)) F + 1 :=
                Nat.le_trans (Nat.le_of_eq s) (Nat.add_le_add_left o _)
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hx.2.2 h1))
          cases hF' with
          | intro W hW =>
            cases hW with
            | intro C hC =>
              exact Exists.intro W (Exists.intro C (And.intro hC.1 (And.intro hC.2.1
                (fun S hS => (mem_filt r S F (hC.2.2 S hS)).1))))

end Found.Pnp115

#print axioms Found.Pnp115.mem_cons_cases
#print axioms Found.Pnp115.mem_filt
#print axioms Found.Pnp115.pw_filt
#print axioms Found.Pnp115.mem_take
#print axioms Found.Pnp115.pw_take
#print axioms Found.Pnp115.len_take
#print axioms Found.Pnp115.pw_imp
#print axioms Found.Pnp115.anyL_true
#print axioms Found.Pnp115.bv_or_le
#print axioms Found.Pnp115.bv_anyL_le
#print axioms Found.Pnp115.one_mul'
#print axioms Found.Pnp115.len_lsum
#print axioms Found.Pnp115.lsum_le
#print axioms Found.Pnp115.swapS
#print axioms Found.Pnp115.mul_lsum
#print axioms Found.Pnp115.sumI_mul_r
#print axioms Found.Pnp115.lsum_const_le
#print axioms Found.Pnp115.lt_succ_cases
#print axioms Found.Pnp115.sumI_pos
#print axioms Found.Pnp115.findx
#print axioms Found.Pnp115.allDj_true
#print axioms Found.Pnp115.allDj_false
#print axioms Found.Pnp115.cIf_keep
#print axioms Found.Pnp115.grd_keep
#print axioms Found.Pnp115.grd_mem
#print axioms Found.Pnp115.grd_pw
#print axioms Found.Pnp115.meets_self
#print axioms Found.Pnp115.grd_cov
#print axioms Found.Pnp115.core_bool
#print axioms Found.Pnp115.and_true_l
#print axioms Found.Pnp115.and_true_r
#print axioms Found.Pnp115.dj_sun
#print axioms Found.Pnp115.beq_eq
#print axioms Found.Pnp115.beq_self
#print axioms Found.Pnp115.sumI_one_more
#print axioms Found.Pnp115.card_split
#print axioms Found.Pnp115.lsum_zero_of
#print axioms Found.Pnp115.cnt_le_one
#print axioms Found.Pnp115.lsum_filt
#print axioms Found.Pnp115.bv_split
#print axioms Found.Pnp115.lsum_split
#print axioms Found.Pnp115.fixed_set
#print axioms Found.Pnp115.sunflower
