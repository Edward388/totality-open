/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 60. found/Owf60 -- the all-length seeded function Freg of a regular strong one-way f
  is strong one-way (StrongOWa, the form used by Goldreich--Levin in piece 27).

    * Freg_eq: on x ++ (s ++ s1) with |x| = n, |s| = (kf n + 1) n and the right index n, Freg
      outputs 1^n 0 ++ (s ++ s1) ++ f x ++ h_s(x);
    * split3: the success count over all N-bit inputs as a triple sum over s1, s and x;
    * reg_strong: StrongOWa f, regularity (kf n <= n), InvLaw and RegLaw give StrongOWa (Freg f kf).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf59

namespace Found.Owf60

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits allBits_len InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp len_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf nOf_le nOf_max nOf_ge)
open Found.Owf52 (Reg)
open Found.Owf57 (okO InvLaw reg_owf)
open Found.Owf58 (ones Nl Freg rT_app)
open Found.Owf59 (RegLaw NlB Nl_bound Nl_ge pt_bound)

theorem Freg_eq (f : List Bool -> List Bool) (kf : Nat -> Nat) (n r1 : Nat) (x s s1 : List Bool)
    (hx : x.length = n) (hs : s.length = (kf n + 1) * n) (hs1 : s1.length = r1)
    (hn : nOf (Nl kf) (Nl kf n + r1) = n) :
    Freg f kf (x ++ (s ++ s1)) = ones n ++ false :: ((s ++ s1) ++ (f x ++ rT (kf n + 1) x s)) := by
  have hnw : nOf (Nl kf) (x ++ (s ++ s1)).length = n := by
    rw [len_app, len_app, hx, hs, hs1]
    show nOf (Nl kf) (n + ((kf n + 1) * n + r1)) = n
    rw [← Nat.add_assoc]
    exact hn
  unfold Freg
  rw [hnw, tk_app' n x _ hx, dp_app' n x _ hx, rT_app _ x s s1 (by rw [hs, hx])]

theorem split3 (P : List Bool -> Bool) (n m r : Nat) :
    count P (allBits (n + m + r)) =
      sumL (fun s1 => sumL (fun s => sumL (fun x => bv (P (x ++ (s ++ s1)))) (allBits n)) (allBits m)) (allBits r) := by
  rw [Nat.add_assoc, count_split (m + r) n]
  have e1 : forall x, count (fun t => P (x ++ t)) (allBits (m + r)) =
      sumL (fun s1 => sumL (fun s => bv (P (x ++ (s ++ s1)))) (allBits m)) (allBits r) := by
    intro x
    rw [count_split r m]
    rw [sumL_congr _ _ (fun s => (sumL_bv (fun s1 => P (x ++ (s ++ s1))) (allBits r)).symm) _]
    exact sumL_swap (fun s s1 => bv (P (x ++ (s ++ s1)))) (allBits r) (allBits m)
  rw [sumL_congr _ _ e1 _]
  rw [sumL_swap (fun x s1 => sumL (fun s => bv (P (x ++ (s ++ s1)))) (allBits m)) (allBits r) (allBits n)]
  refine sumL_congr _ _ (fun s1 => ?_) _
  exact sumL_swap (fun x s => bv (P (x ++ (s ++ s1)))) (allBits m) (allBits n)

/-- A regular strong one-way function gives the strong one-way function Freg on every length. -/
theorem reg_strong (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (kf Lf : Nat -> Nat) (hk : forall n, kf n <= n)
    (hr : forall n, Reg f n (kf n)) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kf) :
    StrongOWa M encA (Freg f kf) := by
  intro A eA
  cases hrl A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e2 : PE := .add eP (comp eA NlB)
      have hmono : forall n, pe eP n <= pe e2 n := fun n => Nat.le_add_right _ _
      cases reg_owf M encA encSV f kf Lf hr hlf hw hil A' e2 with
      | intro n0 hn0 =>
        refine Exists.intro (Nl kf n0 + n0 + Nl kf 0) (fun N hN adv => ?_)
        have h0 : Nl kf 0 <= N := Nat.le_trans (Nat.le_add_left _ _) hN
        have hN1 : Nl kf n0 <= N := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ n0) (Nat.le_add_right _ _)) hN
        have hN2 : n0 <= N := Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 _) (Nat.le_add_right _ _)) hN
        have hge := nOf_ge (Nl kf) N n0 hN1 hN2
        have hle := nOf_le (Nl kf) N h0
        have hmax := nOf_max (Nl kf) (Nl_ge kf) N
        generalize hn : nOf (Nl kf) N = n at hge hle hmax
        have ⟨r1, hr1⟩ := Found.Owf10.exists_add _ _ hle
        subst hr1
        have hE : pe eA (Nl kf n + r1) + 2 <= pe e2 n + 2 := by
          refine Nat.add_le_add_right ?_ 2
          show pe eA (Nl kf n + r1) <= pe eP n + pe (comp eA NlB) n
          rw [pe_comp]
          exact Nat.le_trans (pe_mono _ _ (Nat.le_trans (Nat.le_of_lt hmax) (Nl_bound kf hk n)) eA)
            (Nat.le_add_left _ _)
        let k := kf n + 1
        -- per extra seed s1: the inner double sum is bounded by reg_owf
        have hs1 : forall s1, InL s1 (allBits r1) ->
            sumL (fun s => sumL (fun x => bv (invOut (Freg f kf) (x ++ (s ++ s1))
                (M.run A (pe eA (Nl kf n + r1)) (encA adv (Freg f kf (x ++ (s ++ s1))))))) (allBits n))
                (allBits (k * n)) * (pe eA (Nl kf n + r1) + 2) <= pow2 n * pow2 (k * n) := by
          intro s1 hm
          have hl1 := allBits_len r1 s1 hm
          refine Nat.le_trans (Nat.mul_le_mul ?_ hE) (hn0 n hge (encR s1 adv))
          refine sumL_mono _ _ _ (fun s hsm => ?_)
          refine sumL_mono _ _ _ (fun x hxm => ?_)
          have hx := allBits_len n x hxm
          have hs := allBits_len (k * n) s hsm
          have hz := hA' e2 hmono n s1 adv (s ++ (f x ++ rT k x s))
          rw [tk_app' _ s _ hs, dp_app' _ s _ hs, hl1] at hz
          rw [← Freg_eq f kf n r1 x s s1 hx hs hl1 hn] at hz
          rw [hz]
          exact pt_bound f kf Lf hlf n r1 x s s1 hx hs hl1 hn _
        show count (fun w => invOut (Freg f kf) w (M.run A (pe eA (Nl kf n + r1)) (encA adv (Freg f kf w))))
            (allBits (n + k * n + r1)) * (pe eA (Nl kf n + r1) + 2) <= pow2 (n + k * n + r1)
        rw [split3 _ n (k * n) r1, ← sumL_mulR]
        refine Nat.le_trans (sumL_mono _ (fun _ => pow2 n * pow2 (k * n)) _ hs1) (Nat.le_of_eq ?_)
        rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
        show 1 * pow2 r1 * (pow2 n * pow2 (k * n)) = pow2 (n + k * n + r1)
        rw [Nat.one_mul]
        show pow2 r1 * (pow2 n * pow2 (k * n)) = pow2 (n + k * n + r1)
        rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
        exact Nat.mul_comm _ _

end Found.Owf60

#print axioms Found.Owf60.Freg_eq
#print axioms Found.Owf60.split3
#print axioms Found.Owf60.reg_strong
