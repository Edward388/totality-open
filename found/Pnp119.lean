/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 119. found/Pnp119 -- one real gate: the threshold approximators and one step of
  the error invariants (Wigderson's argument in Jukna, Boolean Function Complexity, Section
  9.6, with strict thresholds; proof complexity ladder, step 2).

  A gate f = phi(g, h) with phi monotone. For its inputs g, h we are given value lists Vg, Vh
  and, for every integer threshold b, a CNF Lg b and a DNF Rg b (likewise for h). The pairs
  (b, c) of Vg x Vh are sorted by phi(b, c), decreasing (Md) and increasing (Ma). For a
  threshold a:
    D_a = OR over pairs with phi(b,c) >= a      of  Rg b AND Rh c        (a prefix of Md),
    C_a = AND over pairs with phi(b,c) <= a - 1 of  Lg (b+1) OR Lh (c+1) (a prefix of Ma),
  Lf a = leaves of the transversal tree of D_a (a CNF), Rf a = leaves of that of C_a (a DNF).
  The correction sets KL, KR are the cuts of the trees of the whole master lists: by Pnp117
  they contain the cuts for every threshold. For an input x with gx in Vg, hx in Vh:
    stepA: if the approximators of g and h are never above the truth at x and x misses no set
           of KL entirely, then neither Lf a nor Rf a is above the truth at x;
    stepB: if they are never below the truth at x and x covers no set of KR, then neither
           Lf a nor Rf a is below the truth at x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp118

namespace Found.Pnp119

open Found.Pnp115 (anyL anyL_true mem_cons_cases and_true_l and_true_r)
open Found.Pnp116 (allL tr anyL_ex mem_app mem_app_l mem_app_r)
open Found.Pnp117 (allLL allLL_mem allLL_of allLL_false evDNF evCNF tr_prefix dnf_le_cnf cnf_cut
  dnf_le_cnf' dnf_cut)
open Found.Pnp118 (zleB zleB_zle zle_zleB le_ble isort isort_sorted mem_isort_of tw dw tw_dw mem_tw tw_complete)
open Found.Pnp105 (zle zle_trans zle_refl)
open Found.Pnp113 (Mono2)

/-! Integers as pairs. -/

def succZ (b : Nat × Nat) : Nat × Nat := (b.1 + 1, b.2)
def predZ (a : Nat × Nat) : Nat × Nat := (a.1, a.2 + 1)
def negZ (v : Nat × Nat) : Nat × Nat := (v.2, v.1)

theorem strict (a v : Nat × Nat) (h : zleB a v = false) : zle v (predZ a) := by
  have h' : Nat.ble (a.1 + v.2) (v.1 + a.2) = false := h
  cases Nat.lt_or_ge (v.1 + a.2) (a.1 + v.2) with
  | inl l => exact l
  | inr g => rw [le_ble _ _ g] at h'; exact Bool.noConfusion h'

theorem pred_lt (a v : Nat × Nat) (h1 : zle v (predZ a)) (h2 : zle a v) : False :=
  Nat.not_succ_le_self _ (Nat.le_trans h1 h2)

theorem succ_self (v : Nat × Nat) (h : zle (succZ v) v) : False := by
  have h' : v.1 + 1 + v.2 <= v.1 + v.2 := h
  rw [Nat.add_right_comm] at h'
  exact Nat.not_succ_le_self _ h'

theorem not_succ (b v : Nat × Nat) (h : zleB (succZ b) v = false) : zle v b := by
  have t : v.1 + (b.2 + 1) <= b.1 + 1 + v.2 := strict (succZ b) v h
  rw [Nat.add_right_comm] at t
  exact Nat.le_of_succ_le_succ t

theorem negZ_le (v w : Nat × Nat) (h : zle v w) : zle (negZ w) (negZ v) := by
  show w.2 + v.1 <= v.2 + w.1
  rw [Nat.add_comm w.2, Nat.add_comm v.2]
  exact h

theorem negZ_le' (v w : Nat × Nat) (h : zle (negZ w) (negZ v)) : zle v w := by
  have h' : w.2 + v.1 <= v.2 + w.1 := h
  rw [Nat.add_comm w.2, Nat.add_comm v.2] at h'
  exact h'

/-! Concatenated maps and joins. -/

def cm {α β : Type} (f : α -> List β) : List α -> List β
  | [] => []
  | u :: l => f u ++ cm f l

theorem app_assoc {α : Type} : forall (A B C : List α), (A ++ B) ++ C = A ++ (B ++ C)
  | [], _, _ => rfl
  | a :: A, B, C => congrArg (a :: ·) (app_assoc A B C)

theorem cm_app {α β : Type} (f : α -> List β) (B : List α) : forall A : List α, cm f (A ++ B) = cm f A ++ cm f B
  | [] => rfl
  | u :: A => by
    show f u ++ cm f (A ++ B) = (f u ++ cm f A) ++ cm f B
    rw [cm_app f B A, app_assoc]

theorem mem_cm {α β : Type} (f : α -> List β) (y : β) : forall l : List α, y ∈ cm f l -> Exists fun u => u ∈ l /\ y ∈ f u
  | [], h => nomatch h
  | u :: l, h => by
    cases mem_app y (f u) (cm f l) h with
    | inl a => exact Exists.intro u (And.intro (List.Mem.head l) a)
    | inr b =>
      cases mem_cm f y l b with
      | intro w hw => exact Exists.intro w (And.intro (List.Mem.tail u hw.1) hw.2)

theorem mem_cm_of {α β : Type} (f : α -> List β) (y : β) (u : α) (hy : y ∈ f u) : forall l : List α, u ∈ l -> y ∈ cm f l
  | [], h => nomatch h
  | w :: l, h => by
    cases mem_cons_cases h with
    | inl q => rw [<- q]; exact mem_app_l y _ _ hy
    | inr h2 => exact mem_app_r y _ _ (mem_cm_of f y u hy l h2)

def prodL (A B : List (Nat × Nat)) : List ((Nat × Nat) × (Nat × Nat)) :=
  cm (fun b => cm (fun c => [(b, c)]) B) A

theorem mem_prodL (A B : List (Nat × Nat)) (b c : Nat × Nat) (hb : b ∈ A) (hc : c ∈ B) : (b, c) ∈ prodL A B :=
  mem_cm_of _ _ b (mem_cm_of _ _ c (List.Mem.head []) B hc) A hb

/-- All unions a ++ b with a from A and b from B (AND of DNFs, OR of CNFs). -/
def joinL (A B : List (List Nat)) : List (List Nat) := cm (fun a => cm (fun b => [a ++ b]) B) A

theorem mem_joinL (A B : List (List Nat)) (m : List Nat) (h : m ∈ joinL A B) :
    Exists fun a => a ∈ A /\ Exists fun b => b ∈ B /\ m = a ++ b := by
  cases mem_cm _ m A h with
  | intro a ha =>
    cases mem_cm _ m B ha.2 with
    | intro b hb =>
      cases mem_cons_cases hb.2 with
      | inl q => exact Exists.intro a (And.intro ha.1 (Exists.intro b (And.intro hb.1 q)))
      | inr h2 => exact nomatch h2

theorem mem_joinL_of (A B : List (List Nat)) (a b : List Nat) (ha : a ∈ A) (hb : b ∈ B) : a ++ b ∈ joinL A B :=
  mem_cm_of _ _ a (mem_cm_of _ _ b (List.Mem.head []) B hb) A ha

theorem allL_app_l (x : Nat -> Bool) : forall (a b : List Nat), allL x (a ++ b) = true -> allL x a = true
  | [], _, _ => rfl
  | v :: a, b, h => by
    show (x v && allL x a) = true
    rw [and_true_l h, allL_app_l x a b (and_true_r h)]
    try rfl

theorem allL_app_r (x : Nat -> Bool) : forall (a b : List Nat), allL x (a ++ b) = true -> allL x b = true
  | [], _, h => h
  | _ :: a, b, h => allL_app_r x a b (and_true_r h)

theorem allL_app_of (x : Nat -> Bool) : forall (a b : List Nat), allL x a = true -> allL x b = true -> allL x (a ++ b) = true
  | [], _, _, hb => hb
  | v :: a, b, ha, hb => by
    show (x v && allL x (a ++ b)) = true
    rw [and_true_l ha, allL_app_of x a b (and_true_r ha) hb]
    try rfl

theorem anyL_app_l (x : Nat -> Bool) (a b : List Nat) (h : anyL x a = true) : anyL x (a ++ b) = true := by
  cases anyL_ex x a h with
  | intro v hv => exact anyL_true x v hv.2 _ (mem_app_l v b a hv.1)

theorem anyL_app_r (x : Nat -> Bool) (a b : List Nat) (h : anyL x b = true) : anyL x (a ++ b) = true := by
  cases anyL_ex x b h with
  | intro v hv => exact anyL_true x v hv.2 _ (mem_app_r v b a hv.1)

theorem anyL_app_false (x : Nat -> Bool) (a b : List Nat) (ha : anyL x a = false) (hb : anyL x b = false) :
    anyL x (a ++ b) = false := by
  cases e : anyL x (a ++ b) with
  | false => rfl
  | true =>
    cases anyL_ex x _ e with
    | intro v hv =>
      cases mem_app v a b hv.1 with
      | inl l => rw [anyL_true x v hv.2 a l] at ha; exact Bool.noConfusion ha
      | inr r => rw [anyL_true x v hv.2 b r] at hb; exact Bool.noConfusion hb

/-! Evaluation of joins and concatenated maps. -/

theorem dnf_join_ex (x : Nat -> Bool) (A B : List (List Nat)) (h : evDNF x (joinL A B) = true) :
    evDNF x A = true /\ evDNF x B = true := by
  cases anyL_ex _ _ h with
  | intro m hm =>
    cases mem_joinL A B m hm.1 with
    | intro a ha =>
      cases ha.2 with
      | intro b hb =>
        have e := hb.2
        have hm2 := hm.2
        rw [e] at hm2
        exact And.intro (anyL_true (allL x) a (allL_app_l x a b hm2) A ha.1)
          (anyL_true (allL x) b (allL_app_r x a b hm2) B hb.1)

theorem dnf_join_of (x : Nat -> Bool) (A B : List (List Nat)) (hA : evDNF x A = true) (hB : evDNF x B = true) :
    evDNF x (joinL A B) = true := by
  cases anyL_ex _ _ hA with
  | intro a ha =>
    cases anyL_ex _ _ hB with
    | intro b hb => exact anyL_true (allL x) (a ++ b) (allL_app_of x a b ha.2 hb.2) _ (mem_joinL_of A B a b ha.1 hb.1)

theorem cnf_join_of (x : Nat -> Bool) (A B : List (List Nat)) (h : evCNF x A = true \/ evCNF x B = true) :
    evCNF x (joinL A B) = true := by
  refine allLL_of _ _ (fun m hm => ?_)
  cases mem_joinL A B m hm with
  | intro a ha =>
    cases ha.2 with
    | intro b hb =>
      rw [hb.2]
      cases h with
      | inl l => exact anyL_app_l x a b (allLL_mem _ A a l ha.1)
      | inr r => exact anyL_app_r x a b (allLL_mem _ B b r hb.1)

theorem cnf_join_ex (x : Nat -> Bool) (A B : List (List Nat)) (h : evCNF x (joinL A B) = true) :
    evCNF x A = true \/ evCNF x B = true := by
  cases e1 : evCNF x A with
  | true => exact Or.inl rfl
  | false =>
    cases e2 : evCNF x B with
    | true => exact Or.inr rfl
    | false =>
      cases allLL_false _ A e1 with
      | intro a ha =>
        cases allLL_false _ B e2 with
        | intro b hb =>
          have t := allLL_mem _ _ (a ++ b) h (mem_joinL_of A B a b ha.1 hb.1)
          rw [anyL_app_false x a b ha.2 hb.2] at t
          exact Bool.noConfusion t

theorem dnf_cm_ex {α : Type} (x : Nat -> Bool) (f : α -> List (List Nat)) (P : List α) (h : evDNF x (cm f P) = true) :
    Exists fun u => u ∈ P /\ evDNF x (f u) = true := by
  cases anyL_ex _ _ h with
  | intro m hm =>
    cases mem_cm f m P hm.1 with
    | intro u hu => exact Exists.intro u (And.intro hu.1 (anyL_true (allL x) m hm.2 _ hu.2))

theorem dnf_cm_of {α : Type} (x : Nat -> Bool) (f : α -> List (List Nat)) (P : List α) (u : α) (hu : u ∈ P)
    (h : evDNF x (f u) = true) : evDNF x (cm f P) = true := by
  cases anyL_ex _ _ h with
  | intro m hm => exact anyL_true (allL x) m hm.2 _ (mem_cm_of f m u hm.1 P hu)

theorem cnf_cm_all {α : Type} (x : Nat -> Bool) (f : α -> List (List Nat)) (P : List α) (h : evCNF x (cm f P) = true)
    (u : α) (hu : u ∈ P) : evCNF x (f u) = true :=
  allLL_of _ _ (fun q hq => allLL_mem _ _ q h (mem_cm_of f q u hq P hu))

theorem cnf_cm_of {α : Type} (x : Nat -> Bool) (f : α -> List (List Nat)) (P : List α)
    (h : forall u, u ∈ P -> evCNF x (f u) = true) : evCNF x (cm f P) = true := by
  refine allLL_of _ _ (fun q hq => ?_)
  cases mem_cm f q P hq with
  | intro u hu => exact allLL_mem _ _ q (h u hu.1) hu.2

theorem tr_prefix_cm {α : Type} (f : α -> List (List Nat)) (A B : List α) (d : Nat) (p T : List Nat)
    (h : T ∈ (tr (cm f A) d p).2) : T ∈ (tr (cm f (A ++ B)) d p).2 := by
  rw [cm_app]
  exact tr_prefix _ _ d p T h

/-! One gate. -/

structure GD where
  phi : Nat × Nat -> Nat × Nat -> Nat × Nat
  Vg : List (Nat × Nat)
  Vh : List (Nat × Nat)
  Lg : Nat × Nat -> List (List Nat)
  Rg : Nat × Nat -> List (List Nat)
  Lh : Nat × Nat -> List (List Nat)
  Rh : Nat × Nat -> List (List Nat)

def key1 (G : GD) (u : (Nat × Nat) × (Nat × Nat)) : Nat × Nat := G.phi u.1 u.2
def key2 (G : GD) (u : (Nat × Nat) × (Nat × Nat)) : Nat × Nat := negZ (G.phi u.1 u.2)

def Md (G : GD) := isort (key1 G) (prodL G.Vg G.Vh)
def Ma (G : GD) := isort (key2 G) (prodL G.Vg G.Vh)
def gD (a : Nat × Nat) (G : GD) (u : (Nat × Nat) × (Nat × Nat)) : Bool := zleB a (key1 G u)
def gC (a : Nat × Nat) (G : GD) (u : (Nat × Nat) × (Nat × Nat)) : Bool := zleB (negZ (predZ a)) (key2 G u)
def fD (G : GD) (u : (Nat × Nat) × (Nat × Nat)) : List (List Nat) := joinL (G.Rg u.1) (G.Rh u.2)
def fC (G : GD) (u : (Nat × Nat) × (Nat × Nat)) : List (List Nat) := joinL (G.Lg (succZ u.1)) (G.Lh (succZ u.2))

/-- The DNF of the threshold a, its CNF approximator, and the correction cuts. -/
def Da (G : GD) (a : Nat × Nat) : List (List Nat) := cm (fD G) (tw (gD a G) (Md G))
def Ca (G : GD) (a : Nat × Nat) : List (List Nat) := cm (fC G) (tw (gC a G) (Ma G))
def Lf (s : Nat) (G : GD) (a : Nat × Nat) : List (List Nat) := (tr (Da G a) s []).1
def Rf (r : Nat) (G : GD) (a : Nat × Nat) : List (List Nat) := (tr (Ca G a) r []).1
def KL (s : Nat) (G : GD) : List (List Nat) := (tr (cm (fD G) (Md G)) s []).2
def KR (r : Nat) (G : GD) : List (List Nat) := (tr (cm (fC G) (Ma G)) r []).2

theorem KL_sub (s : Nat) (G : GD) (a : Nat × Nat) (T : List Nat) (h : T ∈ (tr (Da G a) s []).2) : T ∈ KL s G := by
  have h' := tr_prefix_cm (fD G) (tw (gD a G) (Md G)) (dw (gD a G) (Md G)) s [] T h
  rw [tw_dw] at h'
  exact h'

theorem KR_sub (r : Nat) (G : GD) (a : Nat × Nat) (T : List Nat) (h : T ∈ (tr (Ca G a) r []).2) : T ∈ KR r G := by
  have h' := tr_prefix_cm (fC G) (tw (gC a G) (Ma G)) (dw (gC a G) (Ma G)) r [] T h
  rw [tw_dw] at h'
  exact h'

theorem pair_in_Md (G : GD) (gx hx : Nat × Nat) (hg : gx ∈ G.Vg) (hh : hx ∈ G.Vh) : (gx, hx) ∈ Md G :=
  mem_isort_of _ _ _ (mem_prodL _ _ gx hx hg hh)

theorem pair_in_Ma (G : GD) (gx hx : Nat × Nat) (hg : gx ∈ G.Vg) (hh : hx ∈ G.Vh) : (gx, hx) ∈ Ma G :=
  mem_isort_of _ _ _ (mem_prodL _ _ gx hx hg hh)

/-- Never above the truth. -/
theorem stepA (s r : Nat) (G : GD) (hphi : Mono2 G.phi) (x : Nat -> Bool) (gx hx : Nat × Nat)
    (hg : gx ∈ G.Vg) (hh : hx ∈ G.Vh)
    (IgL : forall b, evCNF x (G.Lg b) = true -> zle b gx) (IgR : forall b, evDNF x (G.Rg b) = true -> zle b gx)
    (IhL : forall c, evCNF x (G.Lh c) = true -> zle c hx) (IhR : forall c, evDNF x (G.Rh c) = true -> zle c hx)
    (hK : forall T, T ∈ KL s G -> anyL x T = true) (a : Nat × Nat) :
    (evCNF x (Lf s G a) = true -> zle a (G.phi gx hx)) /\ (evDNF x (Rf r G a) = true -> zle a (G.phi gx hx)) := by
  refine And.intro (fun hL => ?_) (fun hR => ?_)
  · have hD : evDNF x (Da G a) = true := by
      cases e : evDNF x (Da G a) with
      | true => rfl
      | false =>
        cases cnf_cut (Da G a) s x hL e with
        | intro T hT =>
          have t := hK T (KL_sub s G a T hT.1)
          rw [hT.2] at t
          exact Bool.noConfusion t
    cases dnf_cm_ex x (fD G) _ hD with
    | intro u hu =>
      have j := dnf_join_ex x _ _ hu.2
      have hb := IgR u.1 j.1
      have hc := IhR u.2 j.2
      have ha : zle a (G.phi u.1 u.2) := zleB_zle _ _ (mem_tw (gD a G) u (Md G) hu.1).2
      exact zle_trans _ _ _ ha (hphi _ _ _ _ hb hc)
  · have hC : evCNF x (Ca G a) = true := dnf_le_cnf' _ r x hR
    cases e : zleB a (G.phi gx hx) with
    | true => exact zleB_zle _ _ e
    | false =>
      have hlt : zle (G.phi gx hx) (predZ a) := strict a _ e
      have hu : (gx, hx) ∈ tw (gC a G) (Ma G) :=
        tw_complete (key2 G) (negZ (predZ a)) (Ma G) (isort_sorted _ _) (gx, hx) (pair_in_Ma G gx hx hg hh)
          (negZ_le _ _ hlt)
      cases cnf_join_ex x _ _ (cnf_cm_all x (fC G) _ hC (gx, hx) hu) with
      | inl l => exact absurd (IgL _ l) (succ_self gx)
      | inr r' => exact absurd (IhL _ r') (succ_self hx)

/-- Never below the truth. -/
theorem stepB (s r : Nat) (G : GD) (hphi : Mono2 G.phi) (x : Nat -> Bool) (gx hx : Nat × Nat)
    (hg : gx ∈ G.Vg) (hh : hx ∈ G.Vh)
    (IgB : forall b, zle b gx -> evCNF x (G.Lg b) = true /\ evDNF x (G.Rg b) = true)
    (IhB : forall c, zle c hx -> evCNF x (G.Lh c) = true /\ evDNF x (G.Rh c) = true)
    (hK : forall T, T ∈ KR r G -> allL x T = false) (a : Nat × Nat) (ha : zle a (G.phi gx hx)) :
    evCNF x (Lf s G a) = true /\ evDNF x (Rf r G a) = true := by
  refine And.intro ?_ ?_
  · have hu : (gx, hx) ∈ tw (gD a G) (Md G) :=
      tw_complete (key1 G) a (Md G) (isort_sorted _ _) (gx, hx) (pair_in_Md G gx hx hg hh) ha
    have hD : evDNF x (Da G a) = true :=
      dnf_cm_of x (fD G) _ (gx, hx) hu (dnf_join_of x _ _ (IgB gx (zle_refl gx)).2 (IhB hx (zle_refl hx)).2)
    exact dnf_le_cnf _ s x hD
  · have hC : evCNF x (Ca G a) = true := by
      refine cnf_cm_of x (fC G) _ (fun u hu => ?_)
      have hlt : zle (G.phi u.1 u.2) (predZ a) := negZ_le' _ _ (zleB_zle _ _ (mem_tw (gC a G) u (Ma G) hu).2)
      cases e1 : zleB (succZ u.1) gx with
      | true => exact cnf_join_of x _ _ (Or.inl (IgB _ (zleB_zle _ _ e1)).1)
      | false =>
        cases e2 : zleB (succZ u.2) hx with
        | true => exact cnf_join_of x _ _ (Or.inr (IhB _ (zleB_zle _ _ e2)).1)
        | false =>
          have m := hphi _ _ _ _ (not_succ u.1 gx e1) (not_succ u.2 hx e2)
          exact absurd ha (fun ha' => pred_lt a _ (zle_trans _ _ _ m hlt) ha')
    cases e : evDNF x (Rf r G a) with
    | true => rfl
    | false =>
      cases dnf_cut (Ca G a) r x hC e with
      | intro T hT =>
        have t := hK T (KR_sub r G a T hT.1)
        rw [hT.2] at t
        exact Bool.noConfusion t

end Found.Pnp119

#print axioms Found.Pnp119.strict
#print axioms Found.Pnp119.pred_lt
#print axioms Found.Pnp119.succ_self
#print axioms Found.Pnp119.not_succ
#print axioms Found.Pnp119.negZ_le
#print axioms Found.Pnp119.negZ_le'
#print axioms Found.Pnp119.app_assoc
#print axioms Found.Pnp119.cm_app
#print axioms Found.Pnp119.mem_cm
#print axioms Found.Pnp119.mem_cm_of
#print axioms Found.Pnp119.mem_prodL
#print axioms Found.Pnp119.mem_joinL
#print axioms Found.Pnp119.mem_joinL_of
#print axioms Found.Pnp119.allL_app_l
#print axioms Found.Pnp119.allL_app_r
#print axioms Found.Pnp119.allL_app_of
#print axioms Found.Pnp119.anyL_app_l
#print axioms Found.Pnp119.anyL_app_r
#print axioms Found.Pnp119.anyL_app_false
#print axioms Found.Pnp119.dnf_join_ex
#print axioms Found.Pnp119.dnf_join_of
#print axioms Found.Pnp119.cnf_join_of
#print axioms Found.Pnp119.cnf_join_ex
#print axioms Found.Pnp119.dnf_cm_ex
#print axioms Found.Pnp119.dnf_cm_of
#print axioms Found.Pnp119.cnf_cm_all
#print axioms Found.Pnp119.cnf_cm_of
#print axioms Found.Pnp119.tr_prefix_cm
#print axioms Found.Pnp119.KL_sub
#print axioms Found.Pnp119.KR_sub
#print axioms Found.Pnp119.pair_in_Md
#print axioms Found.Pnp119.pair_in_Ma
#print axioms Found.Pnp119.stepA
#print axioms Found.Pnp119.stepB
