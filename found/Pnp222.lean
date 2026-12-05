/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 222. found/Pnp222 -- a good restriction exists (O1 route, towards Andreev's bound).

    * avg_exists: averaging on a list -- some x with c x >= 1 has w x * (sum c) <= sum (c w);
    * sG_swap, sG_add, sG_mulR, sG_const, sG_zero_mem, allP_of_mem: list-sum tools;
    * cnt_pos: every level is nonempty;
    * good_node: if e0 has q + u free variables (u = r + a fixing steps), every block of Bs has
      r >= 1 free variables, and 2 k u <= u + r q (k blocks), then some node x on level u
      keeps a free variable in every block, satisfies Inv q, and
        lv x <= 2 + E,  E^2 (q+u)^3 <= 4 lv(e0)^2 q^3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp221

namespace Found.Pnp222

open Found.Owf2 (bv)
open Found.Owf10 (mul_cancel_le exists_add)
open Found.Pnp212 (G lv)
open Found.Pnp215 (cntL add_cancel_r)
open Found.Pnp216 (cb)
open Found.Pnp218 (Nd lvl Inv sG AllP sG_le lvl_inv)
open Found.Pnp219 (avg_shrink)
open Found.Pnp220 (ff cntB dead cnt_lvl)
open Found.Pnp221 (pos_pow ff_pos dead_frac)

/-! ## List-sum tools -/

theorem sG_add {α : Type} (g h : α -> Nat) : forall l : List α, sG (fun x => g x + h x) l = sG g l + sG h l
  | [] => rfl
  | x :: l => by
    show g x + h x + sG (fun x => g x + h x) l = g x + sG g l + (h x + sG h l)
    rw [sG_add g h l]
    lib_nat

theorem sG_swap {α β : Type} (f : β -> α -> Nat) (Bs : List β) : forall l : List α,
    sG (fun x => sG (fun B => f B x) Bs) l = sG (fun B => sG (f B) l) Bs
  | [] => by
    show 0 = sG (fun B => 0) Bs
    induction Bs with
    | nil => rfl
    | cons B Bs ih => show 0 = 0 + sG (fun B => 0) Bs; rw [← ih]
  | x :: l => by
    show sG (fun B => f B x) Bs + sG (fun x => sG (fun B => f B x) Bs) l = sG (fun B => f B x + sG (f B) l) Bs
    rw [sG_swap f Bs l, sG_add]

theorem sG_mulR {α : Type} (g : α -> Nat) (c : Nat) : forall l : List α, sG (fun x => g x * c) l = sG g l * c
  | [] => (Nat.zero_mul c).symm
  | x :: l => by
    show g x * c + sG (fun x => g x * c) l = (g x + sG g l) * c
    rw [sG_mulR g c l, Found.Owf3.add_mul']

theorem sG_const {α : Type} (c : Nat) : forall l : List α, sG (fun _ => c) l = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: l => by
    show c + sG (fun _ => c) l = (l.length + 1) * c
    rw [sG_const c l]
    lib_nat

theorem sG_le_mem {α : Type} (g h : α -> Nat) : forall l : List α, (forall x, x ∈ l -> g x <= h x) -> sG g l <= sG h l
  | [], _ => Nat.le_refl 0
  | x :: l, hh => Nat.add_le_add (hh x (List.Mem.head l)) (sG_le_mem g h l (fun y hy => hh y (List.Mem.tail x hy)))

theorem sG_zero_mem {α : Type} (g : α -> Nat) : forall l : List α, sG g l = 0 -> forall x, x ∈ l -> g x = 0
  | [], _, _, hx => by cases hx
  | y :: l, h, x, hx => by
    have z := Found.Pnp217.add_eq_zero _ _ h
    cases hx with
    | head => exact z.1
    | tail _ h2 => exact sG_zero_mem g l z.2 x h2

theorem allP_of_mem {α : Type} (P : α -> Prop) : forall l : List α, AllP P l -> forall x, x ∈ l -> P x
  | [], _, _, hx => by cases hx
  | y :: l, h, x, hx => by
    have h0 : P y /\ AllP P l := h
    cases hx with
    | head => exact h0.1
    | tail _ h2 => exact allP_of_mem P l h0.2 x h2

/-- Averaging: some x with c x >= 1 has w x * (sum of c) <= sum of c * w. -/
theorem avg_exists {α : Type} (c w : α -> Nat) : forall l : List α, 1 <= sG c l ->
    Exists fun x => x ∈ l /\ 1 <= c x /\ w x * sG c l <= sG (fun y => c y * w y) l
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | a :: l, h => by
    have h' : 1 <= c a + sG c l := h
    cases e : sG c l with
    | zero =>
      rw [e] at h'
      refine Exists.intro a (And.intro (List.Mem.head l) (And.intro h' ?_))
      show w a * (c a + sG c l) <= c a * w a + sG (fun y => c y * w y) l
      rw [e]
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_add_right _ _)
    | succ C =>
      cases avg_exists c w l (by rw [e]; exact Nat.succ_le_succ (Nat.zero_le C)) with
      | intro x hx =>
        have hx3 := hx.2.2
        rw [e] at hx3
        have tl : w x * (c a + sG c l) <= c a * w a + sG (fun y => c y * w y) l ->
            Exists fun z => z ∈ a :: l /\ 1 <= c z /\ w z * sG c (a :: l) <= sG (fun y => c y * w y) (a :: l) :=
          fun hh => Exists.intro x (And.intro (List.Mem.tail a hx.1) (And.intro hx.2.1 hh))
        cases Nat.lt_or_ge (w a) (w x) with
        | inl hlt =>
          cases ca : c a with
          | zero =>
            refine tl ?_
            rw [ca, e]
            exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans hx3 (Nat.le_of_eq (by lib_nat)))
          | succ c' =>
            refine Exists.intro a (And.intro (List.Mem.head l) (And.intro (by rw [ca]; exact Nat.succ_le_succ (Nat.zero_le c')) ?_))
            show w a * (c a + sG c l) <= c a * w a + sG (fun y => c y * w y) l
            rw [e]
            have t1 : w a * (C + 1) <= w x * (C + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
            have t2 := Nat.le_trans t1 hx3
            have e1 : w a * (c a + (C + 1)) = c a * w a + w a * (C + 1) := by lib_nat
            rw [e1]
            exact Nat.add_le_add_left t2 _
        | inr hge =>
          refine tl ?_
          rw [e]
          have t1 : w x * c a <= c a * w a := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hge
          have e1 : w x * (c a + (C + 1)) = w x * c a + w x * (C + 1) := by lib_nat
          rw [e1]
          exact Nat.add_le_add t1 hx3

/-! ## Levels are nonempty -/

theorem cnt_pos (e : Nd) (q t : Nat) (h : Inv (q + t) e) : 1 <= sG (fun _ => 1) (lvl e t) := by
  have h0 : Found.Pnp213.Cl e.1 /\ e.2.length = q + t /\ (forall j, cntL j e.2 <= 1) /\
      (forall j, Found.Pnp212.men j e.1 = true -> cntL j e.2 = 1) := h
  rw [cnt_lvl t e h0.2.2.1, h0.2.1, Nat.add_comm q t]
  exact Nat.mul_le_mul (pos_pow 2 (Nat.le_succ 1) t) (ff_pos t q)

/-! ## The good node -/

def deadAll (Bs : List (List Nat)) (x : Nd) : Nat := sG (fun B => dead B x) Bs

theorem dead_le1 (B : List Nat) (x : Nd) : dead B x <= 1 := by
  show bv (Nat.beq (cntB B x.2) 0) <= 1
  cases Nat.beq (cntB B x.2) 0 with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem good_node (e0 : Nd) (Bs : List (List Nat)) (r a q : Nat) (hr : 1 <= r)
    (h : Inv (q + (r + a)) e0) (hB : forall B, B ∈ Bs -> cntB B e0.2 = r)
    (hk : Bs.length * 2 * (r + a) <= (r + a) + r * q) :
    Exists fun x => x ∈ lvl e0 (r + a) /\ Inv q x /\ (forall B, B ∈ Bs -> dead B x = 0) /\
      Exists fun E => lv x.1 <= 2 + E /\ E * E * cb (q + (r + a)) <= 4 * (lv e0.1 * lv e0.1 * cb q) := by
  have h0 : Found.Pnp213.Cl e0.1 /\ e0.2.length = q + (r + a) /\ (forall j, cntL j e0.2 <= 1) /\
      (forall j, Found.Pnp212.men j e0.1 = true -> cntL j e0.2 = 1) := h
  have hlen : e0.2.length = r + a + q := by rw [h0.2.1]; lib_nat
  have hu : 1 <= r + a := Nat.le_trans hr (Nat.le_add_right r a)
  generalize hl : lvl e0 (r + a) = l
  generalize hN : sG (fun _ => 1) l = N
  have hN1 : 1 <= N := by rw [← hN, ← hl]; exact cnt_pos e0 q (r + a) h
  -- every block is dead in at most N / (2k) nodes
  have hblk : forall B, B ∈ Bs -> sG (dead B) l * (Bs.length * 2) <= N := fun B hb => by
    have t := dead_frac B e0 r a q hr h0.2.2.1 hlen (hB B hb)
    rw [hl, hN] at t
    have t2 := Nat.mul_le_mul_left (sG (dead B) l) hk
    have t3 := Nat.le_trans t2 t
    have e1 : sG (dead B) l * (Bs.length * 2 * (r + a)) = (r + a) * (sG (dead B) l * (Bs.length * 2)) := by lib_nat
    have e2 : N * (r + a) = (r + a) * N := Nat.mul_comm _ _
    rw [e1, e2] at t3
    exact mul_cancel_le (r + a) _ _ hu t3
  -- the dead total is at most N / 2
  have hdead : sG (deadAll Bs) l * 2 <= N := by
    cases hk0 : Bs.length with
    | zero =>
      cases Bs with
      | nil =>
        have z : sG (deadAll []) l = 0 := by
          have t := sG_swap (fun B x => dead B x) [] l
          exact t
        rw [z]
        exact Nat.zero_le N
      | cons _ _ => exact Nat.noConfusion hk0
    | succ k =>
      have t1 : sG (fun B => sG (dead B) l * (Bs.length * 2)) Bs <= sG (fun _ => N) Bs := sG_le_mem _ _ Bs hblk
      rw [sG_mulR, sG_const, hk0] at t1
      have t2 : sG (deadAll Bs) l = sG (fun B => sG (dead B) l) Bs := sG_swap (fun B x => dead B x) Bs l
      rw [t2]
      have e1 : sG (fun B => sG (dead B) l) Bs * ((k + 1) * 2) = (k + 1) * (sG (fun B => sG (dead B) l) Bs * 2) := by lib_nat
      rw [e1] at t1
      exact mul_cancel_le (k + 1) _ _ (Nat.succ_le_succ (Nat.zero_le k)) t1
  -- good nodes
  let c : Nd -> Nat := fun x => bv (Nat.beq (deadAll Bs x) 0)
  have hcov : N <= sG c l + sG (deadAll Bs) l := by
    rw [← hN, ← sG_add]
    refine sG_le_mem _ _ l (fun x _ => ?_)
    show 1 <= bv (Nat.beq (deadAll Bs x) 0) + deadAll Bs x
    cases deadAll Bs x with
    | zero => exact Nat.le_refl 1
    | succ d => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le d)) (Nat.le_add_left _ _)
  have hC : N <= 2 * sG c l := by
    have t : N + N <= (sG c l + sG c l) + N := by
      have t1 := Nat.add_le_add hcov hcov
      have e1 : sG c l + sG (deadAll Bs) l + (sG c l + sG (deadAll Bs) l) = (sG c l + sG c l) + sG (deadAll Bs) l * 2 := by lib_nat
      rw [e1] at t1
      exact Nat.le_trans t1 (Nat.add_le_add_left hdead _)
    have t2 := add_cancel_r N (sG c l + sG c l) N t
    exact Nat.le_trans t2 (Nat.le_of_eq (by lib_nat))
  have hC1 : 1 <= sG c l := by
    cases e : sG c l with
    | zero => rw [e] at hC; exact absurd (Nat.le_trans hN1 hC) (Nat.not_succ_le_zero 0)
    | succ C => exact Nat.succ_le_succ (Nat.zero_le C)
  -- shrinkage
  have hq : Inv (q + (r + a)) e0 := h
  cases avg_shrink e0 (r + a) q hq with
  | intro D hD =>
    have hS : sG (fun x => lv x.1) l <= N + D := by
      have t : sG (fun x => lv x.1) (lvl e0 (r + a)) <= sG (fun _ => 1) (lvl e0 (r + a)) + D := hD.1
      rw [hl, hN] at t
      exact t
    have hD2 : D * D * cb (q + (r + a)) <= lv e0.1 * lv e0.1 * cb q * (N * N) := by
      have t : D * D * cb (q + (r + a)) <= lv e0.1 * lv e0.1 * cb q *
          (sG (fun _ => 1) (lvl e0 (r + a)) * sG (fun _ => 1) (lvl e0 (r + a))) := hD.2
      rw [hl, hN] at t
      exact t
    cases avg_exists c (fun x => lv x.1) l hC1 with
    | intro x hx =>
      have hcl : sG (fun y => c y * lv y.1) l <= sG (fun x => lv x.1) l :=
        sG_le_mem _ _ l (fun y _ => by
          show bv (Nat.beq (deadAll Bs y) 0) * lv y.1 <= lv y.1
          cases Nat.beq (deadAll Bs y) 0 with
          | true => exact Nat.le_of_eq (Nat.one_mul _)
          | false => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _))
      have hav : lv x.1 * sG c l <= N + D := Nat.le_trans hx.2.2 (Nat.le_trans hcl hS)
      have hxN : lv x.1 * N <= 2 * N + 2 * D := by
        have t1 := Nat.mul_le_mul_left (lv x.1) hC
        have t2 := Nat.mul_le_mul_left 2 hav
        have e1 : lv x.1 * (2 * sG c l) = 2 * (lv x.1 * sG c l) := by lib_nat
        have e2 : 2 * (N + D) = 2 * N + 2 * D := by lib_nat
        rw [e1] at t1
        rw [e2] at t2
        exact Nat.le_trans t1 t2
      have hdx : deadAll Bs x = 0 := by
        have t : 1 <= bv (Nat.beq (deadAll Bs x) 0) := hx.2.1
        cases e : deadAll Bs x with
        | zero => rfl
        | succ d =>
          rw [e] at t
          exact absurd t (Nat.not_succ_le_zero 0)
      have ai := lvl_inv e0 (r + a) q hq
      rw [hl] at ai
      refine Exists.intro x (And.intro hx.1 (And.intro ?_ (And.intro ?_ ?_)))
      · exact allP_of_mem (Inv q) l ai x hx.1
      · exact fun B hb => sG_zero_mem (fun B => dead B x) Bs hdx B hb
      · cases Nat.lt_or_ge (lv x.1) 2 with
        | inl hlt =>
          refine Exists.intro 0 (And.intro (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_refl 2)) ?_)
          exact Nat.le_trans (Nat.le_of_eq (by show 0 * 0 * cb (q + (r + a)) = 0; lib_nat)) (Nat.zero_le _)
        | inr hge =>
          cases exists_add 2 (lv x.1) hge with
          | intro E hE =>
            refine Exists.intro E (And.intro (Nat.le_of_eq hE.symm) ?_)
            rw [← hE] at hxN
            have t1 : E * N <= 2 * D := by
              have e1 : (2 + E) * N = E * N + 2 * N := by lib_nat
              have e2 : 2 * N + 2 * D = 2 * D + 2 * N := by lib_nat
              rw [e1, e2] at hxN
              exact add_cancel_r _ _ _ hxN
            have t2 := Nat.mul_le_mul t1 t1
            have t3 := Nat.mul_le_mul_right (cb (q + (r + a))) t2
            have t4 := Nat.mul_le_mul_left 4 hD2
            have e3 : 2 * D * (2 * D) * cb (q + (r + a)) = 4 * (D * D * cb (q + (r + a))) := by lib_nat
            rw [e3] at t3
            have t5 := Nat.le_trans t3 t4
            have e4 : E * N * (E * N) * cb (q + (r + a)) = (N * N) * (E * E * cb (q + (r + a))) := by lib_nat
            have e5 : 4 * (lv e0.1 * lv e0.1 * cb q * (N * N)) = (N * N) * (4 * (lv e0.1 * lv e0.1 * cb q)) := by lib_nat
            rw [e4, e5] at t5
            exact mul_cancel_le (N * N) _ _ (Nat.mul_le_mul hN1 hN1) t5

end Found.Pnp222

#print axioms Found.Pnp222.sG_swap
#print axioms Found.Pnp222.avg_exists
#print axioms Found.Pnp222.cnt_pos
#print axioms Found.Pnp222.good_node
