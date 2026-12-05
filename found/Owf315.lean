/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 315. found/Owf315 -- the decider's inverter dominates the candidate's inverter
  (T332L, Liu--Pass backward, 24).

  The decider of Owf313 runs the staged inverter at fuel pe eA n' (n' >= m) and reads a timeout
  as the empty answer (invP); the weak one-wayness bound of Owf299 speaks of invA over invW at
  fuel pe eA m.  A run that halts at the smaller fuel halts at the larger one with the same
  output (RMN.fuel_mono), and the value search firstV l (allBits B) returns binB B l, so every
  success of invA is a success of invP:
    * q_bin: firstV l (allBits B) = some q -> q = binB B l (when l + 1 <= 2^B);
    * inv_mono: invA B (invW RMN A eA adv m) l x = some d -> invP (A.1 :: A.2) eA B n' m adv l x = some d;
    * succ_mono: succI for invA true -> succI for invP true;
    * bad_mono, count_bad: bad for invP -> bad for invA, so the count of bad strings for invP
      is at most the count for invA (when N + 1 <= 2^B).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf314

namespace Found.Owf315

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count)
open Found.Owf2 (count_mono)
open Found.Owf37 (tk dp)
open Found.Owf125 (frun)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf212 (encN)
open Found.Owf292 (hit succI bad kmin kmin_spec)
open Found.Owf296 (firstV firstV_spec invA val_inj)
open Found.Owf298 (invW)
open Found.Owf308 (binB binB_len binB_val)
open Found.Owf313 (invP)

theorem q_bin (B l : Nat) (q : List Bool) (hl : l + 1 <= pow2 B) (h : firstV l (allBits B) = some q) :
    q = binB B l := by
  have ⟨hin, hv⟩ := firstV_spec l (allBits B) q h
  exact val_inj q (binB B l) ((allBits_len B q hin).trans (binB_len B l).symm)
    (hv.trans (binB_val B l hl).symm)

theorem inv_mono (A : RMN.Prog) (eA : PE) (B n' m : Nat) (adv : List Bool) (hm : m <= n')
    (l : Nat) (x d : List Bool) (hl : l + 1 <= pow2 B)
    (h : invA B (invW RMN A eA adv m) l x = some d) :
    invP (A.1 :: A.2) eA B n' m adv l x = some d := by
  cases hq : firstV l (allBits B) with
  | none =>
    have e : invA B (invW RMN A eA adv m) l x = none := by
      show (match firstV l (allBits B) with
        | none => none
        | some q =>
          match invW RMN A eA adv m (enc q (true :: x)) with
          | none => none
          | some w' => some (tk l (dp B w'))) = none
      rw [hq]
    rw [e] at h
    cases h
  | some q =>
    cases hw : invW RMN A eA adv m (enc q (true :: x)) with
    | none =>
      have e : invA B (invW RMN A eA adv m) l x = none := by
        show (match firstV l (allBits B) with
          | none => none
          | some q =>
            match invW RMN A eA adv m (enc q (true :: x)) with
            | none => none
            | some w' => some (tk l (dp B w'))) = none
        rw [hq]
        show (match invW RMN A eA adv m (enc q (true :: x)) with
            | none => none
            | some w' => some (tk l (dp B w'))) = none
        rw [hw]
      rw [e] at h
      cases h
    | some w' =>
      have e : invA B (invW RMN A eA adv m) l x = some (tk l (dp B w')) := by
        show (match firstV l (allBits B) with
          | none => none
          | some q =>
            match invW RMN A eA adv m (enc q (true :: x)) with
            | none => none
            | some w' => some (tk l (dp B w'))) = _
        rw [hq]
        show (match invW RMN A eA adv m (enc q (true :: x)) with
            | none => none
            | some w' => some (tk l (dp B w'))) = _
        rw [hw]
      rw [e] at h
      have hqb := q_bin B l q hl hq
      have hw2 : RMN.run A (pe eA m) (encN adv (enc (tr m) (enc q (true :: x)))) = some w' := hw
      have hr : RMN.run A (pe eA n') (encN adv (enc (tr m) (enc q (true :: x)))) = some w' :=
        RMN.fuel_mono A (pe eA m) (pe eA n') _ w' hw2 (pe_mono m n' hm eA)
      have hr2 : frun (A.1 :: A.2) (pe eA n') (enc (enc (tr m) (enc q (true :: x))) adv) = some w' := hr
      show some (tk l (dp B (optL (frun (A.1 :: A.2) (pe eA n')
        (enc (enc (tr m) (enc (binB B l) (true :: x))) adv))))) = some d
      rw [<- hqb, hr2]
      exact h

section
variable (R : List Bool -> Option (List Bool)) (A : RMN.Prog) (eA : PE) (B n' m : Nat) (adv : List Bool)

theorem succ_mono (hm : m <= n') (l : Nat) (x : List Bool) (hl : l + 1 <= pow2 B)
    (h : succI R (invA B (invW RMN A eA adv m)) l x = true) :
    succI R (invP (A.1 :: A.2) eA B n' m adv) l x = true := by
  cases hi : invA B (invW RMN A eA adv m) l x with
  | none =>
    have e : succI R (invA B (invW RMN A eA adv m)) l x = false := by
      show (match invA B (invW RMN A eA adv m) l x with
        | none => false
        | some d => Nat.beq d.length l && hit R x d) = false
      rw [hi]
    rw [e] at h
    exact Bool.noConfusion h
  | some d =>
    have e : succI R (invA B (invW RMN A eA adv m)) l x = (Nat.beq d.length l && hit R x d) := by
      show (match invA B (invW RMN A eA adv m) l x with
        | none => false
        | some d => Nat.beq d.length l && hit R x d) = _
      rw [hi]
    have e2 : succI R (invP (A.1 :: A.2) eA B n' m adv) l x = (Nat.beq d.length l && hit R x d) := by
      show (match invP (A.1 :: A.2) eA B n' m adv l x with
        | none => false
        | some d => Nat.beq d.length l && hit R x d) = _
      rw [inv_mono A eA B n' m adv hm l x d hl hi]
    rw [e2, <- e]
    exact h

theorem bad_mono (hm : m <= n') (N : Nat) (hN : N + 1 <= pow2 B) (x : List Bool)
    (h : bad R N (invP (A.1 :: A.2) eA B n' m adv) x = true) :
    bad R N (invA B (invW RMN A eA adv m)) x = true := by
  cases hk : kmin R x 0 (N + 1) with
  | none =>
    have e : bad R N (invP (A.1 :: A.2) eA B n' m adv) x = false := by
      show (match kmin R x 0 (N + 1) with
        | none => false
        | some p => !(succI R (invP (A.1 :: A.2) eA B n' m adv) p.1 x)) = false
      rw [hk]
    rw [e] at h
    exact Bool.noConfusion h
  | some p =>
    have hs := kmin_spec R x (N + 1) 0 p.1 p.2 hk
    have hl : p.1 + 1 <= pow2 B := Nat.le_trans (Nat.le_trans hs.2.2 (Nat.le_of_eq (Nat.zero_add _))) hN
    have e1 : bad R N (invP (A.1 :: A.2) eA B n' m adv) x = !(succI R (invP (A.1 :: A.2) eA B n' m adv) p.1 x) := by
      show (match kmin R x 0 (N + 1) with
        | none => false
        | some p => !(succI R (invP (A.1 :: A.2) eA B n' m adv) p.1 x)) = _
      rw [hk]
    have e2 : bad R N (invA B (invW RMN A eA adv m)) x = !(succI R (invA B (invW RMN A eA adv m)) p.1 x) := by
      show (match kmin R x 0 (N + 1) with
        | none => false
        | some p => !(succI R (invA B (invW RMN A eA adv m)) p.1 x)) = _
      rw [hk]
    rw [e2]
    rw [e1] at h
    cases hs2 : succI R (invA B (invW RMN A eA adv m)) p.1 x with
    | false => rfl
    | true =>
      rw [succ_mono R A eA B n' m adv hm p.1 x hl hs2] at h
      have h' : false = true := h
      exact Bool.noConfusion h'

theorem count_bad (hm : m <= n') (N : Nat) (hN : N + 1 <= pow2 B) (L : List (List Bool)) :
    count (bad R N (invP (A.1 :: A.2) eA B n' m adv)) L <= count (bad R N (invA B (invW RMN A eA adv m))) L :=
  count_mono _ _ (fun x h => bad_mono R A eA B n' m adv hm N hN x h) L

end

end Found.Owf315

#print axioms Found.Owf315.q_bin
#print axioms Found.Owf315.inv_mono
#print axioms Found.Owf315.succ_mono
#print axioms Found.Owf315.bad_mono
#print axioms Found.Owf315.count_bad
