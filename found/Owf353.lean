/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 353. found/Owf353 -- the clocked decoder of the padded generator (T332, Liu--Pass
  forward in average form, 13).

  From a staged computation Fs of d |-> true :: Gp f d (Owf352.comp_gp), I = CompN Fs cf with
  clock QN decodes every d with |d| <= m to Gp f d at parameter m (Owf132.compN_eq, fuel
  monotonicity).  So the (N + 1)-bit strings it hits from descriptions of length at most N are
  exactly the Gp f d with |d| = N, and every Gp f s with |s| = N is hit by s.
    * opt_mono: more fuel keeps a halting run;
    * dec_gp: Exists I Q, forall m d, |d| <= m -> Rdec I Q m d = some (Gp f d);
    * dec_hR, dec_hG: the two decoder hypotheses of Owf351.fwd_coreT at N = (spl m).2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf352

namespace Found.Owf353

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf125 (frun)
open Found.Owf185 (Comp)
open Found.Owf29 (Gp)
open Found.Owf292 (hit)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)

theorem opt_mono (Fs : List (List Ins)) (t t' : Nat) (x z : List Bool) (h : frun Fs t x = some z) (ht : t <= t') :
    frun Fs t' x = some z := by
  have ⟨k, hk⟩ := Found.Owf10.exists_add _ _ ht
  rw [<- hk]
  exact Found.Owf125.frun_mono_add Fs t x z h k

theorem dec_gp (f : List Bool -> List Bool) (hf : Comp f) :
    Exists fun I : List Ins => Exists fun Q : PE => forall m d, d.length <= m -> Rdec I Q m d = some (Gp f d) := by
  have ⟨Fs, cf, hF⟩ := Found.Owf352.comp_gp f hf
  refine Exists.intro (Found.Owf132.CompN Fs cf) (Exists.intro (Found.Owf311.QN Fs.length cf .x) ?_)
  intro m d hd
  have hb := Found.Owf311.qn_bnd Fs.length cf .x m d.length hd
  have e := Found.Owf132.compN_eq Fs cf m d _ hb
  have hr : frun Fs (pe cf m) d = some (true :: Gp f d) := opt_mono Fs _ _ d _ (hF d) (pe_mono _ _ hd cf)
  show (match Found.Owf170.optL (Found.Owf4.resRM (Found.Owf132.CompN Fs cf) (pe (Found.Owf311.QN Fs.length cf .x) m)
      (enc d (tr m))) with
    | [] => none
    | false :: _ => none
    | true :: x => some x) = some (Gp f d)
  rw [e, hr]
  rfl

theorem N_le (m : Nat) : (spl m).2 <= m := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (spl_inv m).1)

section
variable (f : List Bool -> List Bool) (hf : forall u, (f u).length = u.length) (I : List Ins) (Q : PE)
  (hI : forall m d, d.length <= m -> Rdec I Q m d = some (Gp f d))
include hI

theorem dec_hG (m : Nat) (s : List Bool) (hs : s.length = (spl m).2) : hit (Rdec I Q m) (Gp f s) s = true := by
  unfold hit
  rw [hI m s (Nat.le_trans (Nat.le_of_eq hs) (N_le m))]
  exact Found.Owf2.beqL_refl _

include hf

theorem dec_hR (m : Nat) (x d : List Bool) (hx : x.length = (spl m).2 + 1) (hd : d.length <= (spl m).2)
    (h : hit (Rdec I Q m) x d = true) : d.length = (spl m).2 /\ Gp f d = x := by
  unfold hit at h
  rw [hI m d (Nat.le_trans hd (N_le m))] at h
  have e := Found.Owf2.beqL_eq _ _ h
  refine And.intro ?_ e
  have hl := Found.Owf29.len_Gp f hf d
  rw [e, hx] at hl
  exact (Nat.succ.inj hl).symm

end

end Found.Owf353

#print axioms Found.Owf353.opt_mono
#print axioms Found.Owf353.dec_gp
#print axioms Found.Owf353.N_le
#print axioms Found.Owf353.dec_hG
#print axioms Found.Owf353.dec_hR
