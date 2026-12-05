/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 59. found/Owf59 -- the all-length seeded function Freg of a regular strong one-way f
  is strong one-way (StrongOWa, the form used by Goldreich--Levin in piece 27).

    * RegLaw: from an inverter A for Freg, an inverter A' for F_n (piece 57) that reads the extra
      seed bits s1 from its advice, rebuilds the input 1^n 0 ++ s0 s1 ++ y v, calls A and keeps the
      first n bits of the answer (for every time bound above eP);
    * NlB, Nl_bound: with kf n <= n, Nl kf (n+1) <= NlB n (a polynomial);
    * pt_bound: one input w = x s0 s1: if A inverts Freg on w then A' (advice s1) inverts F_n on
      (s0, x);
    * reg_strong: StrongOWa f, regularity, InvLaw and RegLaw give StrongOWa (Freg f kf).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf58

namespace Found.Owf59

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (sumL_mono)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf21 (sumL_split)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp len_app)
open Found.Owf39 (sum_le)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf nOf_le nOf_max nOf_ge)
open Found.Owf52 (Reg)
open Found.Owf57 (okO InvLaw reg_owf)
open Found.Owf58 (ones ones_cancel Nl Freg Freg_dec rT_app)

def RegLaw (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encR : List Bool -> List Bool -> List Bool) (kf : Nat -> Nat) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun A' : M.Prog => Exists fun eP : PE =>
    forall e' : PE, (forall n, pe eP n <= pe e' n) -> forall (n : Nat) (s1 adv z : List Bool),
      M.run A' (pe e' n) (encA (encR s1 adv) z) =
        Option.map (tk n) (M.run A (pe b (Nl kf n + s1.length))
          (encA adv (ones n ++ false :: ((tk ((kf n + 1) * n) z ++ s1) ++ dp ((kf n + 1) * n) z))))

def NlB : PE :=
  let X : PE := .add .x (.c 1)
  .add X (.mul (.add X (.c 1)) X)

theorem Nl_bound (kf : Nat -> Nat) (hk : forall n, kf n <= n) (n : Nat) : Nl kf (n + 1) <= pe NlB n := by
  show (n + 1) + (kf (n + 1) + 1) * (n + 1) <= (n + 1) + ((n + 1) + 1) * (n + 1)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hk (n + 1)) 1)) _

theorem Nl_ge (kf : Nat -> Nat) (n : Nat) : n <= Nl kf n := Nat.le_add_right n _

/-- One input: inverting Freg on x s0 s1 inverts F_n on (s0, x). -/
theorem pt_bound (f : List Bool -> List Bool) (kf Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (n r1 : Nat) (x s0 s1 : List Bool) (hx : x.length = n) (hs0 : s0.length = (kf n + 1) * n)
    (hs1 : s1.length = r1) (hn : nOf (Nl kf) (Nl kf n + r1) = n) (o : Option (List Bool)) :
    bv (invOut (Freg f kf) (x ++ (s0 ++ s1)) o) <=
      bv (okO f (kf n + 1) s0 (f x) (rT (kf n + 1) x s0) (Option.map (tk n) o)) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some w' =>
    show bv (beqL (Freg f kf w') (Freg f kf (x ++ (s0 ++ s1)))) <=
      bv (beqL (f (tk n w')) (f x) && beqL (rT (kf n + 1) (tk n w') s0) (rT (kf n + 1) x s0))
    cases e : beqL (Freg f kf w') (Freg f kf (x ++ (s0 ++ s1))) with
    | false => exact Nat.zero_le _
    | true =>
      have he := Found.Owf2.beqL_eq _ _ e
      have hw : (x ++ (s0 ++ s1)).length = n + ((kf n + 1) * n + r1) := by
        rw [len_app, len_app, hx, hs0, hs1]
      have hNw : (x ++ (s0 ++ s1)).length = Nl kf n + r1 := by
        rw [hw]
        show n + ((kf n + 1) * n + r1) = n + (kf n + 1) * n + r1
        exact (Nat.add_assoc _ _ _).symm
      have hnw : nOf (Nl kf) (x ++ (s0 ++ s1)).length = n := by rw [hNw]; exact hn
      -- the marker gives the index of w'
      have hnw' : nOf (Nl kf) w'.length = n := by
        have he2 := he
        unfold Freg at he2
        rw [hnw] at he2
        exact (ones_cancel _ _ _ _ he2).1
      have hle := nOf_le (Nl kf) w'.length (Nat.zero_le _)
      rw [hnw'] at hle
      have ⟨r', hr'⟩ := Found.Owf10.exists_add _ _ hle
      have hw' : w'.length = n + ((kf n + 1) * n + r') := by
        rw [← hr']
        exact Nat.add_assoc _ _ _
      have ⟨es, ef, eh⟩ := Freg_dec f kf Lf hlf (x ++ (s0 ++ s1)) w' n _ _ hw hw' hnw hnw'
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) he
      rw [tk_app' n x _ hx] at ef
      rw [dp_app' n x _ hx] at es
      rw [tk_app' n x _ hx, dp_app' n x _ hx, es] at eh
      have htk' : (tk n w').length = n := Found.Owf37.len_tk n _ w' hw'
      rw [rT_app _ (tk n w') s0 s1 (by rw [hs0, htk']), rT_app _ x s0 s1 (by rw [hs0, hx])] at eh
      rw [ef, Found.Owf2.beqL_refl]
      show 1 <= bv (beqL (rT (kf n + 1) (tk n w') s0) (rT (kf n + 1) x s0))
      rw [eh, Found.Owf2.beqL_refl]
      exact Nat.le_refl 1

end Found.Owf59

#print axioms Found.Owf59.Nl_bound
#print axioms Found.Owf59.Nl_ge
#print axioms Found.Owf59.pt_bound
