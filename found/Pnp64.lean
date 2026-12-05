/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 64. found/Pnp64 -- the Prover--Delayer lower bound for tree resolution
  (Pudlak--Impagliazzo 2000), in general form.

  A Delayer is a set S of partial assignments with a potential phi (the points the Delayer is
  still sure to score). If (D1) a state in S falsifying a clause of F has potential 0, and
  (D2) at every state and unassigned variable the Delayer either fixes the variable without
  losing potential or offers both values losing at most one point, then every tree
  resolution proof (Pnp62) of a clause falsified by a state rho in S has at least
  2^(phi rho) nodes. Proved:
    * fals_ext: extending a partial assignment at an unassigned variable keeps every
      falsified clause falsified;
    * side_true, side_false: if rho falsifies the resolvent and sets v, it falsifies the
      premise whose literal on v is false;
    * pd_bound: size >= 2^(phi rho);
    * pd_refute: every tree resolution refutation of F has at least 2^(phi rho0) nodes for
      every rho0 in S.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp62
import found.Pnp9

namespace Found.Pnp64

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit beqLit_eq memL memC ResOK RProof)
open Found.Pnp9 (pow2)

abbrev PA := Nat -> Option Bool

/-- rho falsifies C: every literal of C is set to its false value. -/
def Fals (rho : PA) (C : Clause) : Prop := forall l, memL l C = true -> rho l.2 = some (!l.1)

def selO : Bool -> Option Bool -> Option Bool -> Option Bool
  | true, x, _ => x
  | false, _, y => y

def ext (rho : PA) (v : Nat) (b : Bool) : PA := fun w => selO (Nat.beq w v) (some b) (rho w)

theorem pow2_mono : forall m n, m <= n -> pow2 m <= pow2 n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem ext_same (rho : PA) (v : Nat) (b : Bool) : ext rho v b v = some b := by
  show selO (Nat.beq v v) (some b) (rho v) = some b
  rw [Found.Pnp62.beq_refl v]
  rfl

theorem fals_ext (rho : PA) (v : Nat) (b : Bool) (hv : rho v = none) (C : Clause) (h : Fals rho C) :
    Fals (ext rho v b) C := by
  intro l hl
  show selO (Nat.beq l.2 v) (some b) (rho l.2) = some (!l.1)
  cases e : Nat.beq l.2 v with
  | false => exact h l hl
  | true =>
    have ev : l.2 = v := Found.Pnp2.beq_eq _ _ e
    have t := h l hl
    rw [ev, hv] at t
    cases t

theorem side_true (rho : PA) (C1 C2 R : Clause) (v : Nat) (hr : ResOK C1 C2 v R) (hR : Fals rho R)
    (hv : rho v = some true) : Fals rho C2 := by
  intro l hl
  cases e : beqLit l (false, v) with
  | false => exact hR l (hr.keep2 l hl e)
  | true =>
    rw [beqLit_eq l (false, v) e]
    exact hv

theorem side_false (rho : PA) (C1 C2 R : Clause) (v : Nat) (hr : ResOK C1 C2 v R) (hR : Fals rho R)
    (hv : rho v = some false) : Fals rho C1 := by
  intro l hl
  cases e : beqLit l (true, v) with
  | false => exact hR l (hr.keep1 l hl e)
  | true =>
    rw [beqLit_eq l (true, v) e]
    exact hv

/-- The Delayer's two rules. -/
structure Delayer (F : CNF) (S : PA -> Prop) (phi : PA -> Nat) : Prop where
  lose : forall rho, S rho -> forall C, memC C F = true -> Fals rho C -> phi rho = 0
  move : forall rho v, S rho -> rho v = none ->
    Or (Exists fun b => S (ext rho v b) /\ phi rho <= phi (ext rho v b))
       (S (ext rho v false) /\ S (ext rho v true) /\
         phi rho <= phi (ext rho v false) + 1 /\ phi rho <= phi (ext rho v true) + 1)

theorem both_le (k a b : Nat) (ha : pow2 k <= a) (hb : pow2 k <= b) : pow2 (k + 1) <= a + b + 1 :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_add_right _ 1)

theorem pd_bound (F : CNF) (S : PA -> Prop) (phi : PA -> Nat) (hd : Delayer F S phi) :
    forall (C : Clause) (p : RProof F C) (rho : PA), S rho -> Fals rho C -> pow2 (phi rho) <= p.size := by
  intro C p
  induction p with
  | ax C h =>
    intro rho hs hf
    rw [hd.lose rho hs C h hf]
    exact Nat.le_refl 1
  | res C1 C2 R v p1 p2 hr ih1 ih2 =>
    intro rho hs hf
    show pow2 (phi rho) <= p1.size + p2.size + 1
    have up1 : p1.size <= p1.size + p2.size + 1 :=
      Nat.le_trans (Nat.le_add_right p1.size p2.size) (Nat.le_add_right _ 1)
    have up2 : p2.size <= p1.size + p2.size + 1 :=
      Nat.le_trans (Nat.le_add_left p2.size p1.size) (Nat.le_add_right _ 1)
    -- a state that sets v and falsifies R
    have setv : forall rho', S rho' -> Fals rho' R -> forall b, rho' v = some b ->
        pow2 (phi rho') <= p1.size + p2.size + 1 := by
      intro rho' hs' hf' b hb
      cases b with
      | true => exact Nat.le_trans (ih2 rho' hs' (side_true rho' C1 C2 R v hr hf' hb)) up2
      | false => exact Nat.le_trans (ih1 rho' hs' (side_false rho' C1 C2 R v hr hf' hb)) up1
    cases ev : rho v with
    | some b => exact setv rho hs hf b ev
    | none =>
      cases hd.move rho v hs ev with
      | inl hf1 =>
        cases hf1 with
        | intro b hb =>
          exact Nat.le_trans (pow2_mono _ _ hb.2)
            (setv (ext rho v b) hb.1 (fals_ext rho v b ev R hf) b (ext_same rho v b))
      | inr h2 =>
        have a0 := ih1 (ext rho v false) h2.1
          (side_false _ C1 C2 R v hr (fals_ext rho v false ev R hf) (ext_same rho v false))
        have a1 := ih2 (ext rho v true) h2.2.1
          (side_true _ C1 C2 R v hr (fals_ext rho v true ev R hf) (ext_same rho v true))
        cases ep : phi rho with
        | zero => exact Nat.le_add_left 1 _
        | succ k =>
          have k0 : k <= phi (ext rho v false) := by
            have t := h2.2.2.1
            rw [ep] at t
            exact Nat.le_of_succ_le_succ t
          have k1 : k <= phi (ext rho v true) := by
            have t := h2.2.2.2
            rw [ep] at t
            exact Nat.le_of_succ_le_succ t
          exact both_le k _ _ (Nat.le_trans (pow2_mono _ _ k0) a0) (Nat.le_trans (pow2_mono _ _ k1) a1)

theorem pd_refute (F : CNF) (S : PA -> Prop) (phi : PA -> Nat) (hd : Delayer F S phi)
    (p : RProof F []) (rho0 : PA) (h0 : S rho0) : pow2 (phi rho0) <= p.size :=
  pd_bound F S phi hd [] p rho0 h0 (fun _ hl => Bool.noConfusion hl)

end Found.Pnp64

#print axioms Found.Pnp64.pow2_mono
#print axioms Found.Pnp64.ext_same
#print axioms Found.Pnp64.fals_ext
#print axioms Found.Pnp64.side_true
#print axioms Found.Pnp64.side_false
#print axioms Found.Pnp64.both_le
#print axioms Found.Pnp64.pd_bound
#print axioms Found.Pnp64.pd_refute
