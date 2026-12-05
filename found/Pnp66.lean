/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 66. found/Pnp66 -- tree resolution refutations of the pigeonhole principle
  PHP(n+1, n) have at least 2^n nodes (a Prover--Delayer bound, Pnp64).

  Variables x(i, j) = var n i j (pigeon i < n + 1 in hole j < n). Clauses: for each pigeon,
  x(i, 0) or ... or x(i, n-1); for each hole j and pigeons i' < i, not x(i', j) or not
  x(i, j). The Delayer keeps the true values a partial matching (S). Available holes of
  pigeon i: unset x(i, j) with hole j not taken (av); potential phi = the least av over
  unmatched pigeons (n at the start). Queried x(i, j): if pigeon i is matched or hole j
  taken, answer false (phi kept); otherwise offer both (false: pigeon i loses one hole;
  true: pigeon i leaves the minimum and other pigeons lose hole j); other variables: false.
  Proved:
    * lose: a state of S falsifying a clause of PHP has phi = 0;
    * move: the Delayer's two rules;
    * php_tree_lb: every tree resolution refutation of PHP(n+1, n) has >= 2^n nodes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp65

namespace Found.Pnp66

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit beqLit_refl memL memC beqCl beqCl_eq RProof or_l or_r)
open Found.Pnp64 (PA Fals ext selO ext_same Delayer pd_refute pow2_mono)
open Found.Pnp65
open Found.Pnp9 (pow2)

/-! ## The formula -/

def pcl (n i : Nat) : Nat -> Clause
  | 0 => []
  | j + 1 => (true, var n i j) :: pcl n i j

def pigeons (n : Nat) : Nat -> CNF
  | 0 => []
  | i + 1 => pcl n i n :: pigeons n i

def hcl (n j i : Nat) : Nat -> CNF
  | 0 => []
  | i' + 1 => [(false, var n i' j), (false, var n i j)] :: hcl n j i i'

def holesJ (n j : Nat) : Nat -> CNF
  | 0 => []
  | i + 1 => hcl n j i i ++ holesJ n j i

def holes (n : Nat) : Nat -> CNF
  | 0 => []
  | j + 1 => holesJ n j (n + 1) ++ holes n j

def PHP (n : Nat) : CNF := pigeons n (n + 1) ++ holes n n

/-! ## Membership -/

theorem beqCl_refl : forall C : Clause, beqCl C C = true := by
  intro C
  induction C with
  | nil => rfl
  | cons l C ih =>
    show (beqLit l l && beqCl C C) = true
    rw [beqLit_refl, ih]
    rfl

theorem memC_cons (C D : Clause) (F : CNF) (h : memC C (D :: F) = true) : C = D \/ memC C F = true := by
  have h' : (beqCl D C || memC C F) = true := h
  cases e : beqCl D C with
  | true => exact Or.inl (beqCl_eq D C e).symm
  | false => rw [e] at h'; exact Or.inr h'

theorem memC_app (C : Clause) (B : CNF) : forall A : CNF, memC C (A ++ B) = true -> memC C A = true \/ memC C B = true := by
  intro A
  induction A with
  | nil => intro h; exact Or.inr h
  | cons D A ih =>
    intro h
    cases memC_cons C D (A ++ B) h with
    | inl e => exact Or.inl (by rw [e]; exact or_l (beqCl_refl D))
    | inr h2 =>
      cases ih h2 with
      | inl h3 => exact Or.inl (or_r h3)
      | inr h3 => exact Or.inr h3

theorem pigeons_mem (n : Nat) (C : Clause) : forall k, memC C (pigeons n k) = true ->
    Exists fun i => i < k /\ C = pcl n i n := by
  intro k
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih =>
    intro h
    cases memC_cons C _ _ h with
    | inl e => exact Exists.intro k (And.intro (Nat.le_refl _) e)
    | inr h2 =>
      cases ih h2 with
      | intro i hi => exact Exists.intro i (And.intro (Nat.le_trans hi.1 (Nat.le_succ k)) hi.2)

theorem hcl_mem (n j i : Nat) (C : Clause) : forall k, memC C (hcl n j i k) = true ->
    Exists fun i' => i' < k /\ C = [(false, var n i' j), (false, var n i j)] := by
  intro k
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih =>
    intro h
    cases memC_cons C _ _ h with
    | inl e => exact Exists.intro k (And.intro (Nat.le_refl _) e)
    | inr h2 =>
      cases ih h2 with
      | intro i' hi => exact Exists.intro i' (And.intro (Nat.le_trans hi.1 (Nat.le_succ k)) hi.2)

theorem holesJ_mem (n j : Nat) (C : Clause) : forall k, memC C (holesJ n j k) = true ->
    Exists fun i => Exists fun i' => i < k /\ i' < i /\ C = [(false, var n i' j), (false, var n i j)] := by
  intro k
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih =>
    intro h
    cases memC_app C _ _ h with
    | inl h1 =>
      cases hcl_mem n j k C k h1 with
      | intro i' hi => exact Exists.intro k (Exists.intro i' (And.intro (Nat.le_refl _) hi))
    | inr h2 =>
      cases ih h2 with
      | intro i hi =>
        cases hi with
        | intro i' hh => exact Exists.intro i (Exists.intro i' (And.intro (Nat.le_trans hh.1 (Nat.le_succ k)) hh.2))

theorem holes_mem (n : Nat) (C : Clause) : forall k, memC C (holes n k) = true ->
    Exists fun j => Exists fun i => Exists fun i' => j < k /\ i < n + 1 /\ i' < i /\
      C = [(false, var n i' j), (false, var n i j)] := by
  intro k
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih =>
    intro h
    cases memC_app C _ _ h with
    | inl h1 =>
      cases holesJ_mem n k C (n + 1) h1 with
      | intro i hi =>
        cases hi with
        | intro i' hh => exact Exists.intro k (Exists.intro i (Exists.intro i' (And.intro (Nat.le_refl _) hh)))
    | inr h2 =>
      cases ih h2 with
      | intro j hj =>
        cases hj with
        | intro i hi =>
          cases hi with
          | intro i' hh =>
            exact Exists.intro j (Exists.intro i (Exists.intro i'
              (And.intro (Nat.le_trans hh.1 (Nat.le_succ k)) hh.2)))

theorem mem_pcl (n i : Nat) : forall k j, j < k -> memL (true, var n i j) (pcl n i k) = true := by
  intro k
  induction k with
  | zero => intro j h; exact absurd h (Nat.not_succ_le_zero j)
  | succ k ih =>
    intro j h
    show (beqLit (true, var n i k) (true, var n i j) || memL (true, var n i j) (pcl n i k)) = true
    have hle : j <= k := Nat.le_of_lt_succ h
    cases hle with
    | refl => exact or_l (beqLit_refl _)
    | step hm => exact or_r (ih j (Nat.succ_le_succ hm))

/-! ## The Delayer -/

def isT : Option Bool -> Bool
  | none => false
  | some false => false
  | some true => true

def isN : Option Bool -> Bool
  | none => true
  | some _ => false

def taken (n : Nat) (rho : PA) (j : Nat) : Bool := anyI (fun i => isT (rho (var n i j))) (n + 1)
def mtd (n : Nat) (rho : PA) (i : Nat) : Bool := anyI (fun j => isT (rho (var n i j))) n
def avg (n : Nat) (rho : PA) (i : Nat) (j : Nat) : Bool := isN (rho (var n i j)) && !(taken n rho j)
def av (n : Nat) (rho : PA) (i : Nat) : Nat := cntI (avg n rho i) n
def phi (n : Nat) (rho : PA) : Nat := minU n (mtd n rho) (av n rho) (n + 1)

def S (n : Nat) (rho : PA) : Prop :=
  forall i i' j, i < n + 1 -> i' < n + 1 -> j < n ->
    rho (var n i j) = some true -> rho (var n i' j) = some true -> i = i'

theorem le_zero_eq {a : Nat} (h : a <= 0) : a = 0 := by
  cases h with
  | refl => rfl

theorem anyI_none (g : Nat -> Bool) : forall k, (forall j, j < k -> g j = false) -> anyI g k = false := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show (anyI g k || g k) = false
    rw [ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))), h k (Nat.le_refl _)]
    rfl

theorem lose (n : Nat) (rho : PA) (hs : S n rho) (C : Clause) (hm : memC C (PHP n) = true)
    (hf : Fals rho C) : phi n rho = 0 := by
  cases memC_app C _ _ hm with
  | inl h1 =>
    cases pigeons_mem n C (n + 1) h1 with
    | intro i hi =>
      have hz : forall j, j < n -> rho (var n i j) = some false := by
        intro j hj
        have t := hf (true, var n i j) (by rw [hi.2]; exact mem_pcl n i n j hj)
        exact t
      have hmt : mtd n rho i = false :=
        anyI_none _ n (fun j hj => by show isT (rho (var n i j)) = false; rw [hz j hj]; rfl)
      have hav : av n rho i = 0 :=
        cntI_zero _ n (fun j hj => by show (isN (rho (var n i j)) && _) = false; rw [hz j hj]; rfl)
      have t := minU_le n (mtd n rho) (av n rho) i hmt (n + 1) hi.1
      rw [hav] at t
      exact le_zero_eq t
  | inr h2 =>
    cases holes_mem n C n h2 with
    | intro j hj =>
      cases hj with
      | intro i hi =>
        cases hi with
        | intro i' hh =>
          have a1 : rho (var n i' j) = some true :=
            hf (false, var n i' j) (by rw [hh.2.2.2]; exact or_l (beqLit_refl _))
          have a2 : rho (var n i j) = some true :=
            hf (false, var n i j) (by rw [hh.2.2.2]; exact or_r (or_l (beqLit_refl _)))
          have e := hs i' i j (Nat.le_trans hh.2.2.1 (Nat.le_of_lt hh.2.1))
            hh.2.1 hh.1 a1 a2
          exact absurd hh.2.2.1 (fun hl => Nat.not_succ_le_self i (by rw [e] at hl; exact hl))

/-! ## Extensions -/

theorem ext_other (rho : PA) (v : Nat) (b : Bool) (w : Nat) (h : Nat.beq w v = false) : ext rho v b w = rho w := by
  show selO (Nat.beq w v) (some b) (rho w) = rho w
  rw [h]
  rfl

theorem ext_eq (rho : PA) (v : Nat) (b : Bool) (w : Nat) (h : Nat.beq w v = true) : ext rho v b w = some b := by
  show selO (Nat.beq w v) (some b) (rho w) = some b
  rw [h]
  rfl

theorem isT_zero (rho : PA) (v : Nat) (hv : rho v = none) (w : Nat) : isT (ext rho v false w) = isT (rho w) := by
  cases e : Nat.beq w v with
  | false => rw [ext_other rho v false w e]
  | true =>
    rw [ext_eq rho v false w e, Found.Pnp2.beq_eq w v e, hv]
    rfl

theorem true_zero (rho : PA) (v : Nat) (w : Nat) (h : ext rho v false w = some true) : rho w = some true := by
  cases e : Nat.beq w v with
  | false => rw [ext_other rho v false w e] at h; exact h
  | true => rw [ext_eq rho v false w e] at h; cases h

theorem mtd_zero (n : Nat) (rho : PA) (v : Nat) (hv : rho v = none) (i : Nat) :
    mtd n (ext rho v false) i = mtd n rho i :=
  anyI_congr _ _ n (fun _ _ => isT_zero rho v hv _)

theorem taken_zero (n : Nat) (rho : PA) (v : Nat) (hv : rho v = none) (j : Nat) :
    taken n (ext rho v false) j = taken n rho j :=
  anyI_congr _ _ (n + 1) (fun _ _ => isT_zero rho v hv _)

theorem avg_zero (n : Nat) (rho : PA) (v : Nat) (hv : rho v = none) (i j : Nat)
    (hg : avg n rho i j = true) (hb : Nat.beq (var n i j) v = false) : avg n (ext rho v false) i j = true := by
  show (isN (ext rho v false (var n i j)) && !(taken n (ext rho v false) j)) = true
  rw [ext_other rho v false _ hb, taken_zero n rho v hv j]
  exact hg

theorem S_zero (n : Nat) (rho : PA) (v : Nat) (hs : S n rho) : S n (ext rho v false) :=
  fun i i' j hi hi' hj a1 a2 => hs i i' j hi hi' hj (true_zero rho v _ a1) (true_zero rho v _ a2)

/-- A forced false answer: phi drops by at most d when every unmatched pigeon loses at most d. -/
theorem zero_ok (n d : Nat) (rho : PA) (v : Nat) (hv : rho v = none)
    (hav : forall i, i < n + 1 -> mtd n rho i = false -> av n rho i <= av n (ext rho v false) i + d) :
    phi n rho <= phi n (ext rho v false) + d :=
  minU_mono n d (mtd n rho) (mtd n (ext rho v false)) (av n rho) (av n (ext rho v false)) (n + 1)
    (fun i hi hm => by
      rw [mtd_zero n rho v hv i] at hm
      exact And.intro hm (hav i hi hm))

/-! ## Finding a pigeonhole variable -/

def optOr {a : Type} : Option a -> Option a -> Option a
  | some r, _ => some r
  | none, o => o

def selOn (b : Bool) (j : Nat) : Option Nat := match b with | true => some j | false => none

def findJ (n v i : Nat) : Nat -> Option Nat
  | 0 => none
  | j + 1 => optOr (findJ n v i j) (selOn (Nat.beq (var n i j) v) j)

def mapJ (i : Nat) : Option Nat -> Option (Nat × Nat)
  | none => none
  | some j => some (i, j)

def findIJ (n v : Nat) : Nat -> Option (Nat × Nat)
  | 0 => none
  | i + 1 => optOr (findIJ n v i) (mapJ i (findJ n v i n))

theorem findJ_some (n v i : Nat) : forall k j, findJ n v i k = some j -> j < k /\ var n i j = v := by
  intro k
  induction k with
  | zero => intro j h; cases h
  | succ k ih =>
    intro j h
    have h' : optOr (findJ n v i k) (selOn (Nat.beq (var n i k) v) k) = some j := h
    cases e : findJ n v i k with
    | some r =>
      rw [e] at h'
      have er : r = j := Option.some.inj h'
      rw [er] at e
      have t := ih j e
      exact And.intro (Nat.le_trans t.1 (Nat.le_succ k)) t.2
    | none =>
      rw [e] at h'
      cases eb : Nat.beq (var n i k) v with
      | false => rw [eb] at h'; cases h'
      | true =>
        rw [eb] at h'
        have ek : k = j := Option.some.inj h'
        rw [ek.symm]
        exact And.intro (Nat.le_refl _) (Found.Pnp2.beq_eq _ _ eb)

theorem findJ_none (n v i : Nat) : forall k, findJ n v i k = none -> forall j, j < k -> Nat.beq (var n i j) v = false := by
  intro k
  induction k with
  | zero => intro _ j h; exact absurd h (Nat.not_succ_le_zero j)
  | succ k ih =>
    intro h j hj
    have h' : optOr (findJ n v i k) (selOn (Nat.beq (var n i k) v) k) = none := h
    cases e : findJ n v i k with
    | some r => rw [e] at h'; cases h'
    | none =>
      rw [e] at h'
      have hle : j <= k := Nat.le_of_lt_succ hj
      cases hle with
      | refl =>
        cases eb : Nat.beq (var n i k) v with
        | false => rfl
        | true => rw [eb] at h'; cases h'
      | step hm => exact ih e j (Nat.succ_le_succ hm)

theorem findIJ_some (n v : Nat) : forall k i j, findIJ n v k = some (i, j) -> i < k /\ j < n /\ var n i j = v := by
  intro k
  induction k with
  | zero => intro i j h; cases h
  | succ k ih =>
    intro i j h
    have h' : optOr (findIJ n v k) (mapJ k (findJ n v k n)) = some (i, j) := h
    cases e : findIJ n v k with
    | some r =>
      rw [e] at h'
      have er : r = (i, j) := Option.some.inj h'
      rw [er] at e
      have t := ih i j e
      exact And.intro (Nat.le_trans t.1 (Nat.le_succ k)) t.2
    | none =>
      rw [e] at h'
      cases ej : findJ n v k n with
      | none => rw [ej] at h'; cases h'
      | some j' =>
        rw [ej] at h'
        have ep : (k, j') = (i, j) := Option.some.inj h'
        cases ep
        have t := findJ_some n v k n _ ej
        exact And.intro (Nat.le_refl _) t

theorem findIJ_none (n v : Nat) : forall k, findIJ n v k = none -> forall i j, i < k -> j < n ->
    Nat.beq (var n i j) v = false := by
  intro k
  induction k with
  | zero => intro _ i j h; exact absurd h (Nat.not_succ_le_zero i)
  | succ k ih =>
    intro h i j hi hj
    have h' : optOr (findIJ n v k) (mapJ k (findJ n v k n)) = none := h
    cases e : findIJ n v k with
    | some r => rw [e] at h'; cases h'
    | none =>
      rw [e] at h'
      have hle : i <= k := Nat.le_of_lt_succ hi
      cases hle with
      | refl =>
        cases ej : findJ n v k n with
        | some j' => rw [ej] at h'; cases h'
        | none => exact findJ_none n v k n ej j hj
      | step hm => exact ih e i j (Nat.succ_le_succ hm) hj

/-! ## Offering true -/

theorem true_split (rho : PA) (v w : Nat) (h : ext rho v true w = some true) :
    Nat.beq w v = true \/ rho w = some true := by
  cases e : Nat.beq w v with
  | true => exact Or.inl rfl
  | false => rw [ext_other rho v true w e] at h; exact Or.inr h

theorem one_ok (n : Nat) (rho : PA) (i0 j0 : Nat) (_hi0 : i0 < n + 1) (hj0 : j0 < n) (hs : S n rho)
    (_hm : mtd n rho i0 = false) (ht : taken n rho j0 = false) :
    S n (ext rho (var n i0 j0) true) /\ phi n rho <= phi n (ext rho (var n i0 j0) true) + 1 := by
  have notT : forall i, i < n + 1 -> rho (var n i j0) = some true -> False := by
    intro i hi h
    have t := anyI_false _ (n + 1) ht i hi
    have t' : isT (rho (var n i j0)) = false := t
    rw [h] at t'
    exact Bool.noConfusion t'
  have newv : forall i j, j < n -> Nat.beq (var n i j) (var n i0 j0) = true -> i = i0 /\ j = j0 :=
    fun i j hj e => var_inj n i i0 j j0 hj hj0 (Found.Pnp2.beq_eq _ _ e)
  refine And.intro ?_ ?_
  · intro i i' j hi hi' hj a1 a2
    cases true_split rho _ _ a1 with
    | inl e1 =>
      have p1 := newv i j hj e1
      cases true_split rho _ _ a2 with
      | inl e2 => exact (p1.1.trans (newv i' j hj e2).1.symm)
      | inr o2 => rw [p1.2] at o2; exact absurd o2 (notT i' hi')
    | inr o1 =>
      cases true_split rho _ _ a2 with
      | inl e2 =>
        have p2 := newv i' j hj e2
        rw [p2.2] at o1
        exact absurd o1 (notT i hi)
      | inr o2 => exact hs i i' j hi hi' hj o1 o2
  · refine minU_mono n 1 (mtd n rho) (mtd n (ext rho (var n i0 j0) true)) (av n rho)
      (av n (ext rho (var n i0 j0) true)) (n + 1) ?_
    have m0 : mtd n (ext rho (var n i0 j0) true) i0 = true :=
      anyI_true _ j0 (by show isT (ext rho (var n i0 j0) true (var n i0 j0)) = true; rw [ext_same]; rfl) n hj0
    intro i _ hmi
    have hne : forall j, j < n -> Nat.beq (var n i j) (var n i0 j0) = false := by
      intro j hj
      cases e : Nat.beq (var n i j) (var n i0 j0) with
      | false => rfl
      | true =>
        have ei : i = i0 := (newv i j hj e).1
        rw [ei, m0] at hmi
        exact Bool.noConfusion hmi
    have mt_eq : mtd n (ext rho (var n i0 j0) true) i = mtd n rho i :=
      anyI_congr _ _ n (fun j hj => by
        show isT (ext rho (var n i0 j0) true (var n i j)) = isT (rho (var n i j))
        rw [ext_other _ _ _ _ (hne j hj)])
    refine And.intro (by rw [mt_eq] at hmi; exact hmi) ?_
    refine cntI_le_one (avg n rho i) (avg n (ext rho (var n i0 j0) true) i) j0 n (fun j hj hg hjj => ?_)
    have tk : taken n (ext rho (var n i0 j0) true) j = taken n rho j :=
      anyI_congr _ _ (n + 1) (fun i2 _ => by
        cases e : Nat.beq (var n i2 j) (var n i0 j0) with
        | false =>
          show isT (ext rho (var n i0 j0) true (var n i2 j)) = isT (rho (var n i2 j))
          rw [ext_other _ _ _ _ e]
        | true =>
          have ej : j = j0 := (newv i2 j hj e).2
          rw [ej, Found.Pnp62.beq_refl] at hjj
          exact Bool.noConfusion hjj)
    show (isN (ext rho (var n i0 j0) true (var n i j)) && !(taken n (ext rho (var n i0 j0) true) j)) = true
    rw [ext_other _ _ _ _ (hne j hj), tk]
    exact hg

/-! ## The Delayer's rules and the bound -/

theorem andnot_true (a : Bool) : (a && !true) = false := by
  cases a with
  | false => rfl
  | true => rfl

theorem move (n : Nat) (rho : PA) (v : Nat) (hs : S n rho) (hv : rho v = none) :
    Or (Exists fun b => S n (ext rho v b) /\ phi n rho <= phi n (ext rho v b))
       (S n (ext rho v false) /\ S n (ext rho v true) /\
         phi n rho <= phi n (ext rho v false) + 1 /\ phi n rho <= phi n (ext rho v true) + 1) := by
  have forced : (forall i, i < n + 1 -> mtd n rho i = false -> av n rho i <= av n (ext rho v false) i) ->
      Or (Exists fun b => S n (ext rho v b) /\ phi n rho <= phi n (ext rho v b))
       (S n (ext rho v false) /\ S n (ext rho v true) /\
         phi n rho <= phi n (ext rho v false) + 1 /\ phi n rho <= phi n (ext rho v true) + 1) :=
    fun h => Or.inl (Exists.intro false (And.intro (S_zero n rho v hs)
      (zero_ok n 0 rho v hv (fun i hi hm => h i hi hm))))
  have avle : forall i, (forall j, j < n -> avg n rho i j = true -> Nat.beq (var n i j) v = false) ->
      av n rho i <= av n (ext rho v false) i :=
    fun i h => cntI_le _ _ n (fun j hj hg => avg_zero n rho v hv i j hg (h j hj hg))
  cases ef : findIJ n v (n + 1) with
  | none => exact forced (fun i hi _ => avle i (fun j hj _ => findIJ_none n v (n + 1) ef i j hi hj))
  | some pr =>
    cases pr with
    | mk i0 j0 =>
      have hf := findIJ_some n v (n + 1) i0 j0 ef
      have samej : forall i j, j < n -> Nat.beq (var n i j) v = true -> i = i0 /\ j = j0 := by
        intro i j hj e
        exact var_inj n i i0 j j0 hj hf.2.1 ((Found.Pnp2.beq_eq _ _ e).trans hf.2.2.symm)
      cases em : mtd n rho i0 with
      | true =>
        exact forced (fun i _ hm => avle i (fun j hj _ => by
          cases e : Nat.beq (var n i j) v with
          | false => rfl
          | true =>
            rw [(samej i j hj e).1, em] at hm
            exact Bool.noConfusion hm))
      | false =>
        cases et : taken n rho j0 with
        | true =>
          exact forced (fun i _ _ => avle i (fun j hj hg => by
            cases e : Nat.beq (var n i j) v with
            | false => rfl
            | true =>
              have hg' : (isN (rho (var n i j)) && !(taken n rho j)) = true := hg
              rw [(samej i j hj e).2, et, andnot_true] at hg'
              exact Bool.noConfusion hg'))
        | false =>
          have ev : v = var n i0 j0 := hf.2.2.symm
          have one := one_ok n rho i0 j0 hf.1 hf.2.1 hs em et
          rw [ev.symm] at one
          refine Or.inr (And.intro (S_zero n rho v hs) (And.intro one.1 (And.intro ?_ one.2)))
          refine zero_ok n 1 rho v hv (fun i _ _ => ?_)
          refine cntI_le_one (avg n rho i) (avg n (ext rho v false) i) j0 n (fun j hj hg hjj => ?_)
          refine avg_zero n rho v hv i j hg ?_
          cases e : Nat.beq (var n i j) v with
          | false => rfl
          | true =>
            rw [(samej i j hj e).2, Found.Pnp62.beq_refl] at hjj
            exact Bool.noConfusion hjj

theorem delayer (n : Nat) : Delayer (PHP n) (S n) (phi n) :=
  Delayer.mk (fun rho hs C hm hf => lose n rho hs C hm hf) (fun rho v hs hv => move n rho v hs hv)

theorem cntI_all (g : Nat -> Bool) : forall k, (forall j, j < k -> g j = true) -> cntI g k = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show cntI g k + bv (g k) = k + 1
    rw [ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))), h k (Nat.le_refl _)]
    rfl

theorem minU_ge (n : Nat) (mt : Nat -> Bool) (av' : Nat -> Nat) : forall k,
    (forall i, i < k -> mt i = false -> n <= av' i) -> n <= minU n mt av' k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl n
  | succ k ih =>
    intro h
    have ih' := ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ k)))
    show n <= selN (mt k) (minU n mt av' k) (mn (minU n mt av' k) (av' k))
    cases e : mt k with
    | true => exact ih'
    | false =>
      show n <= selN (Nat.ble (minU n mt av' k) (av' k)) (minU n mt av' k) (av' k)
      cases Nat.ble (minU n mt av' k) (av' k) with
      | true => exact ih'
      | false => exact h k (Nat.le_refl _) e

def rho0 : PA := fun _ => none

theorem S0 (n : Nat) : S n rho0 := fun _ _ _ _ _ _ a _ => by cases a

theorem phi0 (n : Nat) : n <= phi n rho0 :=
  minU_ge n _ _ (n + 1) (fun i _ _ => Nat.le_of_eq (cntI_all _ n (fun j _ => by
    show (isN (rho0 (var n i j)) && !(anyI (fun i2 => isT (rho0 (var n i2 j))) (n + 1))) = true
    rw [anyI_none (fun i2 => isT (rho0 (var n i2 j))) (n + 1) (fun _ _ => rfl)]
    rfl)).symm)

/-- Tree resolution refutations of PHP(n+1, n) have at least 2^n nodes. -/
theorem php_tree_lb (n : Nat) (p : RProof (PHP n) []) : pow2 n <= p.size :=
  Nat.le_trans (pow2_mono _ _ (phi0 n)) (pd_refute (PHP n) (S n) (phi n) (delayer n) p rho0 (S0 n))

end Found.Pnp66

#print axioms Found.Pnp66.beqCl_refl
#print axioms Found.Pnp66.memC_app
#print axioms Found.Pnp66.pigeons_mem
#print axioms Found.Pnp66.holes_mem
#print axioms Found.Pnp66.mem_pcl
#print axioms Found.Pnp66.lose
#print axioms Found.Pnp66.zero_ok
#print axioms Found.Pnp66.findIJ_some
#print axioms Found.Pnp66.findIJ_none
#print axioms Found.Pnp66.one_ok
#print axioms Found.Pnp66.move
#print axioms Found.Pnp66.delayer
#print axioms Found.Pnp66.phi0
#print axioms Found.Pnp66.php_tree_lb
