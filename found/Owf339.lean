/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 339. found/Owf339 -- tools for the forward direction of Liu--Pass in average form:
  a staged program as the decoder, and the two sides of the description threshold (T332, 1).

  The one-stage form CompN As e (Owf132) of a staged program As runs As with clock pe e m on
  enc d (1^m) (Owf132.compN_eq); with the clock polynomial QN |As| e x (Owf311) it is a decoder
  in the sense of Owf301.Rdec for every description d of length at most m.  The shortest
  description length kOf (Owf292) is at most the length of any description of length <= N, and
  kOf x <= N gives a description of length <= N.
    * lor: a <= b or b + 1 <= a;
    * kmin_none: kmin finds nothing only when no length in its range has a hit;
    * kOf_le: hit R x d, |d| <= N -> kOf R N x <= |d|;
    * kOf_desc: kOf R N x <= N -> some d with |d| <= N and hit R x d;
    * rdec_compN, rdec_iff: the clocked one-stage form as a decoder.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf338

namespace Found.Owf339

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_complete)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf4 (resRM)
open Found.Owf125 (frun)
open Found.Owf132 (CompN compN_eq)
open Found.Owf170 (optL)
open Found.Owf292 (hit firstH kmin kOf kmin_spec)
open Found.Owf301 (Rdec mark mark_opt)

theorem lor : forall a b : Nat, a <= b \/ b + 1 <= a
  | 0, _ => Or.inl (Nat.zero_le _)
  | a + 1, 0 => Or.inr (Nat.succ_le_succ (Nat.zero_le a))
  | a + 1, b + 1 => (lor a b).elim (fun h => Or.inl (Nat.succ_le_succ h)) (fun h => Or.inr (Nat.succ_le_succ h))

section
variable (R : List Bool -> Option (List Bool))

theorem kmin_none (x : List Bool) : forall (c i : Nat), kmin R x i c = none ->
    forall l, i <= l -> l + 1 <= i + c -> firstH R x (allBits l) = none
  | 0, i, _, l, hil, hl => absurd (Nat.le_trans hl (Nat.le_of_eq (Nat.add_zero i))) (fun h =>
      Found.Owf293.not_succ_le l (Nat.le_trans h hil))
  | c + 1, i, h, l, hil, hl => by
    cases hf : firstH R x (allBits i) with
    | some d' =>
      have e : kmin R x i (c + 1) = some (i, d') := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      cases h
    | none =>
      have e : kmin R x i (c + 1) = kmin R x (i + 1) c := by
        show (match firstH R x (allBits i) with | some d => some (i, d) | none => kmin R x (i + 1) c) = _
        rw [hf]
      rw [e] at h
      cases Found.Owf293.le_cases hil with
      | inl he =>
        rw [<- he]
        exact hf
      | inr hlt =>
        exact kmin_none x c (i + 1) h l hlt (Nat.le_trans hl (Nat.le_of_eq (Nat.succ_add i c).symm))

theorem kOf_le (N : Nat) (x d : List Bool) (h : hit R x d = true) (hd : d.length <= N) :
    kOf R N x <= d.length := by
  unfold kOf
  cases hk : kmin R x 0 (N + 1) with
  | none =>
    have hn := kmin_none R x (N + 1) 0 hk d.length (Nat.zero_le _)
      (Nat.le_trans (Nat.succ_le_succ hd) (Nat.le_of_eq (Nat.zero_add (N + 1)).symm))
    have hf := Found.Owf293.firstH_none R x (allBits d.length) hn d (allBits_complete d)
    rw [hf] at h
    cases h
  | some p =>
    cases p with
    | mk k d' =>
      show k <= d.length
      cases lor k d.length with
      | inl hle => exact hle
      | inr hgt =>
        have hn := Found.Owf293.kmin_min R x (N + 1) 0 k d' hk d.length (Nat.zero_le _) hgt
        have hf := Found.Owf293.firstH_none R x (allBits d.length) hn d (allBits_complete d)
        rw [hf] at h
        cases h

theorem kOf_desc (N : Nat) (x : List Bool) (h : kOf R N x <= N) :
    Exists fun d : List Bool => d.length <= N /\ hit R x d = true := by
  unfold kOf at h
  cases hk : kmin R x 0 (N + 1) with
  | none =>
    rw [hk] at h
    exact absurd h (Found.Owf293.not_succ_le N)
  | some p =>
    cases p with
    | mk k d' =>
      rw [hk] at h
      have ⟨hh, hl, _⟩ := kmin_spec R x (N + 1) 0 k d' hk
      refine Exists.intro d' (And.intro ?_ hh)
      rw [hl]
      exact h

end

theorem rdec_compN (As : List (List Ins)) (e : PE) (m : Nat) (d : List Bool) (hd : d.length <= m) :
    optL (resRM (CompN As e) (pe (Found.Owf311.QN As.length e .x) m) (enc d (tr m))) = optL (frun As (pe e m) d) := by
  rw [compN_eq As e m d _ (Found.Owf311.qn_bnd As.length e .x m d.length hd)]

theorem rdec_iff (As : List (List Ins)) (e : PE) (m : Nat) (d x : List Bool) (hd : d.length <= m) :
    Rdec (CompN As e) (Found.Owf311.QN As.length e .x) m d = some x <-> mark (optL (frun As (pe e m) d)) = true :: x := by
  have h := mark_opt (CompN As e) (Found.Owf311.QN As.length e .x) m d x
  rw [rdec_compN As e m d hd] at h
  exact h

end Found.Owf339

#print axioms Found.Owf339.lor
#print axioms Found.Owf339.kmin_none
#print axioms Found.Owf339.kOf_le
#print axioms Found.Owf339.kOf_desc
#print axioms Found.Owf339.rdec_compN
#print axioms Found.Owf339.rdec_iff
