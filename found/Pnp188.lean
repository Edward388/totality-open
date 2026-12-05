/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 188. found/Pnp188 -- the 3-CNF pigeonhole formula has no narrow resolution
  refutation, so its tree-like refutations are exponential (through Pnp182.tree_lower).

    * PHP3 P n: for each pigeon i < P the chain [y_i0], [~y_ij, x_ij, y_i(j+1)] (j < n),
      [~y_in], and for each hole j < n and pigeons i' < i < P the clause [~x_i'j, ~x_ij];
      kind_of_mem: every clause has one of these four forms; wF_php3: width at most 3;
    * Inv n mu a: the placement mu is below n and injective on the owners of the literals of a
      and makes them true; fam: these a form an n-consistent family for PHP3 P n;
    * php3_width: every refutation has width at least n;
    * php3_tree: every tree-like refutation of PHP3 P (K + 4) has more than 2^K nodes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp187
import found.Pnp133

namespace Found.Pnp188

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqCl beqLit_eq beqLit_refl RProof or_l or_r)
open Found.Pnp66 (memC_app beqCl_refl)
open Found.Pnp177 (wF mx mx_le)
open Found.Pnp181 (pw2)
open Found.Pnp182 (negL Falsifies Family width_lower tree_lower)
open Found.Pnp187 (vx vy own sg own_x own_y sg_x sg_y sg_congr)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp124 (rng mem_rng rng_dist len_rng len_mapL)
open Found.Pnp133 (free_hole)

def link (n i j : Nat) : Clause := [(false, vy n i j), (true, vx n i j), (true, vy n i (j + 1))]

def links (n i : Nat) : Nat -> CNF
  | 0 => []
  | j + 1 => link n i j :: links n i j

def pigC (n i : Nat) : CNF := [(true, vy n i 0)] :: [(false, vy n i n)] :: links n i n

def pigs (n : Nat) : Nat -> CNF
  | 0 => []
  | P + 1 => pigC n P ++ pigs n P

def hc (n j i' i : Nat) : Clause := [(false, vx n i' j), (false, vx n i j)]

def holeRow (n j i : Nat) : Nat -> CNF
  | 0 => []
  | i' + 1 => hc n j i' i :: holeRow n j i i'

def holesP (n j : Nat) : Nat -> CNF
  | 0 => []
  | i + 1 => holeRow n j i i ++ holesP n j i

def holes (n P : Nat) : Nat -> CNF
  | 0 => []
  | j + 1 => holesP n j P ++ holes n P j

def PHP3 (P n : Nat) : CNF := pigs n P ++ holes n P n

def Kind (n : Nat) (C : Clause) : Prop :=
  (Exists fun i => C = [(true, vy n i 0)]) \/ (Exists fun i => C = [(false, vy n i n)]) \/
  (Exists fun i => Exists fun j => j < n /\ C = link n i j) \/
  (Exists fun i => Exists fun i' => Exists fun j => i' < i /\ j < n /\ C = hc n j i' i)

theorem memC_cons (C D : Clause) (L : CNF) (h : memC C (D :: L) = true) : D = C \/ memC C L = true := by
  have h' : (beqCl D C || memC C L) = true := h
  cases e : beqCl D C with
  | true => exact Or.inl (Found.Pnp62.beqCl_eq D C e)
  | false => rw [e] at h'; exact Or.inr h'

theorem mem_links' (n i : Nat) (C : Clause) : forall k, memC C (links n i k) = true ->
    Exists fun j => j < k /\ C = link n i j
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    cases memC_cons C _ _ h with
    | inl e => exact Exists.intro k (And.intro (Nat.lt_succ_self k) e.symm)
    | inr t =>
      cases mem_links' n i C k t with
      | intro j hj => exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) hj.2)

theorem mem_pigs (n : Nat) (C : Clause) : forall P, memC C (pigs n P) = true -> Kind n C
  | 0, h => Bool.noConfusion h
  | P + 1, h => by
    cases memC_app C (pigs n P) (pigC n P) h with
    | inr t => exact mem_pigs n C P t
    | inl t =>
      cases memC_cons C _ _ t with
      | inl e => exact Or.inl (Exists.intro P e.symm)
      | inr t =>
        cases memC_cons C _ _ t with
        | inl e => exact Or.inr (Or.inl (Exists.intro P e.symm))
        | inr t =>
          cases mem_links' n P C n t with
          | intro j hj => exact Or.inr (Or.inr (Or.inl (Exists.intro P (Exists.intro j hj))))

theorem mem_holeRow (n j i : Nat) (C : Clause) : forall k, memC C (holeRow n j i k) = true ->
    Exists fun i' => i' < k /\ C = hc n j i' i
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    cases memC_cons C _ _ h with
    | inl e => exact Exists.intro k (And.intro (Nat.lt_succ_self k) e.symm)
    | inr t =>
      cases mem_holeRow n j i C k t with
      | intro i' hi => exact Exists.intro i' (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)

theorem mem_holesP (n j : Nat) (C : Clause) : forall P, memC C (holesP n j P) = true ->
    Exists fun i => Exists fun i' => i' < i /\ C = hc n j i' i
  | 0, h => Bool.noConfusion h
  | P + 1, h => by
    cases memC_app C (holesP n j P) (holeRow n j P P) h with
    | inl t =>
      cases mem_holeRow n j P C P t with
      | intro i' hi => exact Exists.intro P (Exists.intro i' hi)
    | inr t => exact mem_holesP n j C P t

theorem mem_holes (n P : Nat) (C : Clause) : forall k, k <= n -> memC C (holes n P k) = true -> Kind n C
  | 0, _, h => Bool.noConfusion h
  | k + 1, hk, h => by
    cases memC_app C (holes n P k) (holesP n k P) h with
    | inl t =>
      cases mem_holesP n k C P t with
      | intro i r =>
        cases r with
        | intro i' hi =>
          exact Or.inr (Or.inr (Or.inr (Exists.intro i (Exists.intro i' (Exists.intro k
            (And.intro hi.1 (And.intro hk hi.2)))))))
    | inr t => exact mem_holes n P C k (Nat.le_of_succ_le hk) t

theorem kind_of_mem (P n : Nat) (C : Clause) (h : memC C (PHP3 P n) = true) : Kind n C := by
  cases memC_app C (holes n P n) (pigs n P) h with
  | inl t => exact mem_pigs n C P t
  | inr t => exact mem_holes n P C n (Nat.le_refl n) t

theorem wF_le (w : Nat) : forall F : CNF, (forall C, memC C F = true -> C.length <= w) -> wF F <= w
  | [], _ => Nat.zero_le w
  | C :: F, h => mx_le _ _ _ (h C (or_l (beqCl_refl C)))
      (wF_le w F (fun D hD => h D (or_r hD)))

theorem kind_len (n : Nat) (C : Clause) (h : Kind n C) : C.length <= 3 := by
  cases h with
  | inl t => cases t with | intro i e => rw [e]; exact Nat.le_of_ble_eq_true rfl
  | inr t =>
    cases t with
    | inl t => cases t with | intro i e => rw [e]; exact Nat.le_of_ble_eq_true rfl
    | inr t =>
      cases t with
      | inl t =>
        cases t with
        | intro i t => cases t with | intro j e => rw [e.2]; exact Nat.le_refl 3
      | inr t =>
        cases t with
        | intro i t => cases t with
          | intro i' t => cases t with
            | intro j e => rw [e.2.2]; exact Nat.le_of_ble_eq_true rfl

theorem wF_php3 (P n : Nat) : wF (PHP3 P n) <= 3 :=
  wF_le 3 _ (fun C hC => kind_len n C (kind_of_mem P n C hC))

/-! ## The family -/

def Inv (n : Nat) (mu : Nat -> Nat) (a : Clause) : Prop :=
  (forall l, memL l a = true -> mu (own n l.2) < n) /\
  (forall l l', memL l a = true -> memL l' a = true -> mu (own n l.2) = mu (own n l'.2) -> own n l.2 = own n l'.2) /\
  (forall l, memL l a = true -> sg n mu l.2 = l.1)

def Hf (n : Nat) (a : Clause) : Prop := Exists fun mu => Inv n mu a

theorem memL_cons (l x : Lit) (a : Clause) (h : memL l (x :: a) = true) : l = x \/ memL l a = true := by
  have h' : (beqLit x l || memL l a) = true := h
  cases e : beqLit x l with
  | true => exact Or.inl (beqLit_eq x l e).symm
  | false => rw [e] at h'; exact Or.inr h'

theorem mem_of_memL (l : Lit) : forall a : Clause, memL l a = true -> l ∈ a
  | [], h => Bool.noConfusion h
  | x :: a, h => by
    cases memL_cons l x a h with
    | inl e => rw [e]; exact List.Mem.head a
    | inr t => exact List.Mem.tail x (mem_of_memL l a t)

def findO (n o : Nat) : Clause -> Bool
  | [] => false
  | x :: a => Nat.beq (own n x.2) o || findO n o a

theorem findO_true (n o : Nat) : forall a : Clause, findO n o a = true ->
    Exists fun l => memL l a = true /\ own n l.2 = o
  | [], h => Bool.noConfusion h
  | x :: a, h => by
    have h' : (Nat.beq (own n x.2) o || findO n o a) = true := h
    cases e : Nat.beq (own n x.2) o with
    | true => exact Exists.intro x (And.intro (or_l (beqLit_refl x)) (Found.Pnp2.beq_eq _ _ e))
    | false =>
      rw [e] at h'
      cases findO_true n o a h' with
      | intro l hl => exact Exists.intro l (And.intro (or_r hl.1) hl.2)

theorem findO_false (n o : Nat) : forall a : Clause, findO n o a = false ->
    forall l, memL l a = true -> Not (own n l.2 = o)
  | [], _, _, h => Bool.noConfusion h
  | x :: a, h, l, hl => by
    have h' : (Nat.beq (own n x.2) o || findO n o a) = false := h
    cases e : Nat.beq (own n x.2) o with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      cases memL_cons l x a hl with
      | inl ex =>
        intro eo
        have t : own n x.2 = o := by rw [← ex]; exact eo
        rw [t, Found.Pnp62.beq_refl] at e
        exact Bool.noConfusion e
      | inr t => exact findO_false n o a h' l t

theorem ext_old (n : Nat) (mu : Nat -> Nat) (a : Clause) (hI : Inv n mu a) (v : Nat) (l0 : Lit)
    (h0 : memL l0 a = true) (ho : own n l0.2 = own n v) : Inv n mu ((sg n mu v, v) :: a) := by
  have key : forall l, memL l ((sg n mu v, v) :: a) = true -> Exists fun l1 => memL l1 a = true /\ own n l.2 = own n l1.2 := by
    intro l hl
    cases memL_cons l _ a hl with
    | inl e => rw [e]; exact Exists.intro l0 (And.intro h0 ho.symm)
    | inr t => exact Exists.intro l (And.intro t rfl)
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro l hl
    cases key l hl with
    | intro l1 h1 => rw [h1.2]; exact hI.1 l1 h1.1
  · intro l l' hl hl' he
    cases key l hl with
    | intro l1 h1 =>
      cases key l' hl' with
      | intro l2 h2 =>
        rw [h1.2, h2.2] at he
        rw [h1.2, h2.2]
        exact hI.2.1 l1 l2 h1.1 h2.1 he
  · intro l hl
    cases memL_cons l _ a hl with
    | inl e => rw [e]
    | inr t => exact hI.2.2 l t

theorem ext_new (n : Nat) (mu : Nat -> Nat) (a : Clause) (hI : Inv n mu a) (v : Nat)
    (hn : forall l, memL l a = true -> Not (own n l.2 = own n v)) (ha : a.length < n) :
    Exists fun b : Bool => Hf n ((b, v) :: a) := by
  let L := mapL (fun l : Lit => mu (own n l.2)) a
  have hL : L.length < (rng n).length := by
    show (mapL (fun l : Lit => mu (own n l.2)) a).length < (rng n).length
    rw [len_mapL, len_rng]
    exact ha
  cases free_hole (rng n) L (rng_dist n) hL with
  | intro h hh =>
    let mu' : Nat -> Nat := fun x => cond (Nat.beq x (own n v)) h (mu x)
    have same : forall l, memL l a = true -> mu' (own n l.2) = mu (own n l.2) := by
      intro l hl
      show cond (Nat.beq (own n l.2) (own n v)) h (mu (own n l.2)) = mu (own n l.2)
      cases e : Nat.beq (own n l.2) (own n v) with
      | false => rfl
      | true => exact absurd (Found.Pnp2.beq_eq _ _ e) (hn l hl)
    have newv : mu' (own n v) = h := by
      show cond (Nat.beq (own n v) (own n v)) h (mu (own n v)) = h
      rw [Found.Pnp62.beq_refl]
      rfl
    have notL : forall l, memL l a = true -> Not (mu (own n l.2) = h) := by
      intro l hl e
      apply hh.2
      rw [← e]
      exact mem_mapL (fun l : Lit => mu (own n l.2)) l a (mem_of_memL l a hl)
    refine Exists.intro (sg n mu' v) (Exists.intro mu' (And.intro ?_ (And.intro ?_ ?_)))
    · intro l hl
      cases memL_cons l _ a hl with
      | inl e => rw [e]; show mu' (own n v) < n; rw [newv]; exact mem_rng n h hh.1
      | inr t => rw [same l t]; exact hI.1 l t
    · intro l l' hl hl' he
      cases memL_cons l _ a hl with
      | inl e =>
        cases memL_cons l' _ a hl' with
        | inl e' => rw [e, e']
        | inr t' =>
          rw [e, same l' t'] at he
          have he' : mu' (own n v) = mu (own n l'.2) := he
          rw [newv] at he'
          exact absurd he'.symm (notL l' t')
      | inr t =>
        cases memL_cons l' _ a hl' with
        | inl e' =>
          rw [e', same l t] at he
          have he' : mu (own n l.2) = mu' (own n v) := he
          rw [newv] at he'
          exact absurd he' (notL l t)
        | inr t' =>
          rw [same l t, same l' t'] at he
          exact hI.2.1 l l' t t' he
    · intro l hl
      cases memL_cons l _ a hl with
      | inl e => rw [e]
      | inr t => rw [(sg_congr n mu mu' l.2 (same l t).symm).symm]; exact hI.2.2 l t

theorem ble_true (a b : Nat) (h : Nat.ble a b = true) : a <= b := Nat.le_of_ble_eq_true h

theorem ble_false (a b : Nat) (h : Nat.ble a b = false) : Not (a <= b) := fun t => by
  rw [Nat.ble_eq_true_of_le t] at h
  exact Bool.noConfusion h

theorem le_of_add_le (n a b : Nat) (h : n + a <= n + b) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inr t => exact t
  | inl t => exact absurd (Nat.lt_of_le_of_lt h (Nat.add_lt_add_left t n)) (Nat.lt_irrefl _)

theorem no_fals (n : Nat) (mu : Nat -> Nat) (a : Clause) (hI : Inv n mu a) (C : Clause) (hk : Kind n C) :
    Not (Falsifies a C) := by
  intro hf
  have tv : forall l, memL l C = true -> sg n mu (negL l).2 = (negL l).1 := fun l hl => hI.2.2 _ (hf l hl)
  have bd : forall l, memL l C = true -> mu (own n (negL l).2) < n := fun l hl => hI.1 _ (hf l hl)
  cases hk with
  | inl t =>
    cases t with
    | intro i e =>
      have t1 := tv (true, vy n i 0) (by rw [e]; exact or_l (beqLit_refl _))
      have t1' : sg n mu (vy n i 0) = false := t1
      rw [sg_y n mu i 0 (Nat.zero_le n), Nat.ble_eq_true_of_le (Nat.add_le_add_left (Nat.zero_le (mu i)) n)] at t1'
      exact Bool.noConfusion t1'
  | inr t =>
    cases t with
    | inl t =>
      cases t with
      | intro i e =>
        have m : memL (false, vy n i n) C = true := by rw [e]; exact or_l (beqLit_refl _)
        have t1 : sg n mu (vy n i n) = true := tv _ m
        have b1 : mu (own n (vy n i n)) < n := bd _ m
        rw [own_y n i n (Nat.le_refl n)] at b1
        rw [sg_y n mu i n (Nat.le_refl n)] at t1
        have u := le_of_add_le n n (mu i) (ble_true _ _ t1)
        exact absurd (Nat.lt_of_le_of_lt u b1) (Nat.lt_irrefl n)
    | inr t =>
      cases t with
      | inl t =>
        cases t with
        | intro i t =>
          cases t with
          | intro j hj =>
            have m1 : memL (false, vy n i j) C = true := by rw [hj.2]; exact or_l (beqLit_refl _)
            have m2 : memL (true, vx n i j) C = true := by rw [hj.2]; exact or_r (or_l (beqLit_refl _))
            have m3 : memL (true, vy n i (j + 1)) C = true := by rw [hj.2]; exact or_r (or_r (or_l (beqLit_refl _)))
            have t1 : sg n mu (vy n i j) = true := tv _ m1
            have t2 : sg n mu (vx n i j) = false := tv _ m2
            have t3 : sg n mu (vy n i (j + 1)) = false := tv _ m3
            rw [sg_y n mu i j (Nat.le_of_lt hj.1)] at t1
            rw [sg_x n mu i j hj.1] at t2
            rw [sg_y n mu i (j + 1) hj.1] at t3
            have u1 : j <= mu i := le_of_add_le n j (mu i) (ble_true _ _ t1)
            have u3 : Not (j + 1 <= mu i) := fun w => ble_false _ _ t3 (Nat.add_le_add_left w n)
            have ej : mu i = j := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le u3)) u1
            rw [ej, Found.Pnp62.beq_refl] at t2
            exact Bool.noConfusion t2
      | inr t =>
        cases t with
        | intro i t =>
          cases t with
          | intro i' t =>
            cases t with
            | intro j hj =>
              have m1 : memL (false, vx n i' j) C = true := by rw [hj.2.2]; exact or_l (beqLit_refl _)
              have m2 : memL (false, vx n i j) C = true := by rw [hj.2.2]; exact or_r (or_l (beqLit_refl _))
              have t1 : sg n mu (vx n i' j) = true := tv _ m1
              have t2 : sg n mu (vx n i j) = true := tv _ m2
              rw [sg_x n mu i' j hj.2.1] at t1
              rw [sg_x n mu i j hj.2.1] at t2
              have e1 : mu (own n (vx n i' j)) = mu (own n (vx n i j)) := by
                rw [own_x n i' j hj.2.1, own_x n i j hj.2.1, Found.Pnp2.beq_eq _ _ t1, Found.Pnp2.beq_eq _ _ t2]
              have e2 := hI.2.1 _ _ (hf _ m1) (hf _ m2) e1
              have e3 : own n (vx n i' j) = own n (vx n i j) := e2
              rw [own_x n i' j hj.2.1, own_x n i j hj.2.1] at e3
              rw [e3] at hj
              exact absurd hj.1 (Nat.lt_irrefl i)

theorem fam (P n k : Nat) (hk : k <= n) : Family (PHP3 P n) k (Hf n) :=
  { base := Exists.intro (fun _ => 0)
      (And.intro (fun _ h => Bool.noConfusion h) (And.intro (fun _ _ h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h)))
    sub := fun a b ha hs => by
      cases ha with
      | intro mu hI =>
        exact Exists.intro mu (And.intro (fun l hl => hI.1 l (hs l hl))
          (And.intro (fun l l' hl hl' he => hI.2.1 l l' (hs l hl) (hs l' hl') he) (fun l hl => hI.2.2 l (hs l hl))))
    ext := fun a ha hlen v => by
      cases ha with
      | intro mu hI =>
        cases e : findO n (own n v) a with
        | true =>
          cases findO_true n (own n v) a e with
          | intro l0 h0 => exact Exists.intro (sg n mu v) (Exists.intro mu (ext_old n mu a hI v l0 h0.1 h0.2))
        | false =>
          exact ext_new n mu a hI v (findO_false n (own n v) a e) (Nat.lt_of_lt_of_le hlen hk)
    cl := fun a ha C hC => by
      cases ha with
      | intro mu hI => exact no_fals n mu a hI C (kind_of_mem P n C hC) }

/-- Every refutation of the 3-CNF pigeonhole formula has width at least n. -/
theorem php3_width (P n : Nat) (p : RProof (PHP3 P n) []) : n <= Found.Pnp177.wd p :=
  width_lower _ n (Hf n) (fam P n n (Nat.le_refl n)) p

/-- Tree-like refutations of PHP3 P (K + 4) have more than 2^K nodes. -/
theorem php3_tree (P K : Nat) (p : RProof (PHP3 P (K + 4)) []) : Not (p.size <= pw2 K) := by
  have hk : wF (PHP3 P (K + 4)) + K + 1 <= K + 4 := by
    have t : wF (PHP3 P (K + 4)) + K + 1 <= 3 + K + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (wF_php3 P (K + 4)) K) 1
    have e : 3 + K + 1 = K + 4 := by rw [Nat.add_comm 3 K]
    rw [e] at t
    exact t
  exact tree_lower _ (K + 4) K (Hf (K + 4)) (fam P (K + 4) (K + 4) (Nat.le_refl _)) hk p

end Found.Pnp188

#print axioms Found.Pnp188.memC_cons
#print axioms Found.Pnp188.mem_links'
#print axioms Found.Pnp188.mem_pigs
#print axioms Found.Pnp188.mem_holeRow
#print axioms Found.Pnp188.mem_holesP
#print axioms Found.Pnp188.mem_holes
#print axioms Found.Pnp188.kind_of_mem
#print axioms Found.Pnp188.wF_le
#print axioms Found.Pnp188.kind_len
#print axioms Found.Pnp188.wF_php3
#print axioms Found.Pnp188.memL_cons
#print axioms Found.Pnp188.mem_of_memL
#print axioms Found.Pnp188.findO_true
#print axioms Found.Pnp188.findO_false
#print axioms Found.Pnp188.ext_old
#print axioms Found.Pnp188.ext_new
#print axioms Found.Pnp188.ble_true
#print axioms Found.Pnp188.ble_false
#print axioms Found.Pnp188.le_of_add_le
#print axioms Found.Pnp188.no_fals
#print axioms Found.Pnp188.fam
#print axioms Found.Pnp188.php3_width
#print axioms Found.Pnp188.php3_tree
