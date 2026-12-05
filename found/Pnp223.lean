/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 223. found/Pnp223 -- what a node of the restriction levels computes (O1 route,
  towards Andreev's bound).

    * mem_app, mem_bindL, mem_expand: membership in the levels;
    * mix_del: fixing a free variable i to c moves it from the free list into the fixed part;
    * lvl_sem: every node x on level t below e0 is a restriction of e0: for some fixed values b0,
        evG a x.1 = evG (mix x.2 b0 a) e0.1   for every assignment a.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp222

namespace Found.Pnp223

open Found.Owf2 (bv)
open Found.Pnp212 (G evG rst)
open Found.Pnp213 (cl)
open Found.Pnp215 (cntL)
open Found.Pnp216 (evG_congr ev_rst_gen upd mix del cntL_del_ne cntL_del_self cnt_of_mem ne_of_beq_false)
open Found.Pnp218 (Nd cln expand lvl bindL Inv AllP lvl_inv)
open Found.Pnp222 (allP_of_mem)

theorem mem_app {α : Type} (x : α) (B : List α) : forall A : List α, x ∈ A ++ B -> x ∈ A \/ x ∈ B
  | [], h => Or.inr h
  | y :: A, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ h2 =>
      cases mem_app x B A h2 with
      | inl h3 => exact Or.inl (List.Mem.tail y h3)
      | inr h3 => exact Or.inr h3

theorem mem_bindL {α β : Type} (f : α -> List β) (x : β) : forall l : List α, x ∈ bindL f l ->
    Exists fun y => y ∈ l /\ x ∈ f y
  | [], h => by cases h
  | y :: l, h => by
    cases mem_app x (bindL f l) (f y) h with
    | inl h2 => exact Exists.intro y (And.intro (List.Mem.head l) h2)
    | inr h2 =>
      cases mem_bindL f x l h2 with
      | intro z hz => exact Exists.intro z (And.intro (List.Mem.tail y hz.1) hz.2)

theorem mem_expand (x e : Nd) (h : x ∈ expand e) :
    Exists fun i => i ∈ e.2 /\ Exists fun c : Bool => x = (cln (rst i c e.1), del i e.2) := by
  cases mem_bindL _ x e.2 h with
  | intro i hi =>
    refine Exists.intro i (And.intro hi.1 ?_)
    cases hi.2 with
    | head => exact Exists.intro false rfl
    | tail _ h2 =>
      cases h2 with
      | head => exact Exists.intro true rfl
      | tail _ h3 => cases h3

theorem mix_del (V : List Nat) (b0 a : Nat -> Bool) (i : Nat) (c : Bool) (hi : cntL i V = 1) (k : Nat) :
    mix V b0 (upd a i c) k = mix (del i V) (upd b0 i c) a k := by
  show cond (Nat.beq (cntL k V) 0) (b0 k) (upd a i c k) = cond (Nat.beq (cntL k (del i V)) 0) (upd b0 i c k) (a k)
  cases e : Nat.beq k i with
  | true =>
    have ki : k = i := Found.Pnp2.beq_eq k i e
    rw [ki, hi, cntL_del_self]
    show upd a i c i = upd b0 i c i
    show cond (Nat.beq i i) c (a i) = cond (Nat.beq i i) c (b0 i)
    rw [Found.Pnp213.beq_self]
    rfl
  | false =>
    rw [cntL_del_ne i k (ne_of_beq_false k i e)]
    show cond (Nat.beq (cntL k V) 0) (b0 k) (cond (Nat.beq k i) c (a k)) =
      cond (Nat.beq (cntL k V) 0) (cond (Nat.beq k i) c (b0 k)) (a k)
    rw [e]
    rfl

/-- Every node on a level is a restriction of the root. -/
theorem lvl_sem (e0 : Nd) : forall (t q : Nat), Inv (q + t) e0 -> forall x, x ∈ lvl e0 t ->
    Exists fun b0 : Nat -> Bool => forall a, evG a x.1 = evG (mix x.2 b0 a) e0.1
  | 0, q, h, x, hx => by
    have h0 : Found.Pnp213.Cl e0.1 /\ e0.2.length = q + 0 /\ (forall j, cntL j e0.2 <= 1) /\
        (forall j, Found.Pnp212.men j e0.1 = true -> cntL j e0.2 = 1) := h
    cases hx with
    | head =>
      refine Exists.intro (fun _ => false) (fun a => Found.Pnp216.evG_congr_men _ _ _ (fun k hk => ?_))
      exact (Found.Pnp216.mix_free e0.2 (fun _ => false) a k (h0.2.2.2 k hk)).symm
    | tail _ h2 => cases h2
  | t + 1, q, h, x, hx => by
    have h' : Inv ((q + 1) + t) e0 := by rw [Nat.add_right_comm]; exact h
    have hall := lvl_inv e0 t (q + 1) h'
    cases mem_bindL expand x (lvl e0 t) hx with
    | intro y hy =>
      have hyI := allP_of_mem (Inv (q + 1)) (lvl e0 t) hall y hy.1
      have hy0 : Found.Pnp213.Cl y.1 /\ y.2.length = q + 1 /\ (forall j, cntL j y.2 <= 1) /\
          (forall j, Found.Pnp212.men j y.1 = true -> cntL j y.2 = 1) := hyI
      cases lvl_sem e0 t (q + 1) h' y hy.1 with
      | intro b0 hb =>
        cases mem_expand x y hy.2 with
        | intro i hi =>
          cases hi.2 with
          | intro c hc =>
            have hiV : cntL i y.2 = 1 := Nat.le_antisymm (hy0.2.2.1 i) (cnt_of_mem i _ hi.1)
            refine Exists.intro (upd b0 i c) (fun a => ?_)
            rw [hc]
            show evG a (cl (Found.Pnp213.sz (rst i c y.1)) (rst i c y.1)) = evG (mix (del i y.2) (upd b0 i c) a) e0.1
            rw [Found.Pnp213.cl_ev, ev_rst_gen, hb]
            exact evG_congr _ _ (mix_del y.2 b0 a i c hiV) _

end Found.Pnp223

#print axioms Found.Pnp223.mem_bindL
#print axioms Found.Pnp223.mem_expand
#print axioms Found.Pnp223.mix_del
#print axioms Found.Pnp223.lvl_sem
