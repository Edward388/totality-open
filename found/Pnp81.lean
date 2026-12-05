/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 81. found/Pnp81 -- placing fragments inside a loop, and a
  monotone bound for one decider call (toward search-to-decision on the register machine,
  open lemma O5rm).

  A loop jumps back to its own start, so its glue instructions carry targets relative to the
  loop start, while the fragments inside it are shifted to their places (mapI (shift off)).
  FragAbs prog o base R: the instructions of R stand at base + i, shifted by o. Proved:
    * fa_frag, fa_app_l, fa_app_r, fa_map, fa_ins: reading fragments and glue instructions
      of appI chains;
    * callP_len: |callP D| = 44 + |D| + 4 + nB D;
    * dbl_len, q_len_le: |enc z (enc p (tr k))| <= Bn (S + S) when k + |p| + |z| <= S;
    * calld_bnd: the steps of one decider call (Pnp80) are at most callB D eD S.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp80

namespace Found.Pnp81

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins nthI revApp move)
open Found.Pnp21 (Frag shift)
open Found.Pnp23 (appI mapI nthI_app_r nthI_app_l nthI_mapI shift_shift tr tr_len)
open Found.Pnp4 (dbl enc)
open Found.Pnp67 (relocP)
open Found.Pnp69 (relocP_len)
open Found.Pnp74 (seqI seqI_len Bn)
open Found.Pnp77 (clrAll)
open Found.Pnp79 (bldP)
open Found.Pnp80 (callP rdP nB)

def FragAbs (prog : List Ins) (o base : Nat) (R : List Ins) : Prop :=
  forall i ins, nthI R i = some ins -> nthI prog (base + i) = some (shift o ins)

theorem fa_frag (prog : List Ins) (o : Nat) (R : List Ins) (h : Frag prog o R) : FragAbs prog o o R := h

theorem fa_app_l (prog : List Ins) (o base : Nat) (A B : List Ins) (h : FragAbs prog o base (appI A B)) :
    FragAbs prog o base A :=
  fun i ins hi => h i ins (nthI_app_l A B i ins hi)

theorem fa_app_r (prog : List Ins) (o base : Nat) (A B : List Ins) (h : FragAbs prog o base (appI A B)) :
    FragAbs prog o (base + A.length) B := by
  intro i ins hi
  have e := h (A.length + i) ins ((nthI_app_r A B i).trans hi)
  rw [← Nat.add_assoc] at e
  exact e

theorem fa_map (prog : List Ins) (o base off : Nat) (P : List Ins) (h : FragAbs prog o base (mapI (shift off) P))
    (hb : base = o + off) : Frag prog (o + off) P := by
  intro i ins hi
  have e := h i (shift off ins) (nthI_mapI (shift off) P i ins hi)
  rw [shift_shift, hb] at e
  exact e

theorem fa_ins (prog : List Ins) (o base : Nat) (R : List Ins) (h : FragAbs prog o base R) (i : Nat) (ins : Ins)
    (hi : nthI R i = some ins) : nthI prog (base + i) = some (shift o ins) := h i ins hi

theorem callP_len (D : List Ins) : (callP D).length = 44 + D.length + 4 + nB D := by
  show (seqI bldP (seqI (relocP 32 D) (seqI rdP (clrAll 32 (nB D))))).length = _
  rw [seqI_len, seqI_len, seqI_len, relocP_len]
  have cl : forall n b, (clrAll b n).length = n := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      show (seqI (Found.Pnp77.clr b) (clrAll (b + 1) n)).length = n + 1
      rw [seqI_len, ih]
      exact Nat.add_comm 1 n
  rw [cl]
  show 44 + (D.length + (4 + nB D)) = 44 + D.length + 4 + nB D
  rw [Nat.add_assoc 44 D.length 4, Nat.add_assoc 44 (D.length + 4) (nB D), Nat.add_assoc D.length 4 (nB D)]

theorem dbl_len : forall x : List Bool, (dbl x).length = x.length + x.length
  | [] => rfl
  | _ :: x => by
    show (dbl x).length + 1 + 1 = x.length + 1 + (x.length + 1)
    rw [dbl_len x]
    rw [Nat.add_assoc x.length 1 (x.length + 1), Nat.add_comm 1 (x.length + 1)]
    rfl

theorem enc_len (x w : List Bool) : (enc x w).length = (x.length + x.length) + (w.length + 2) := by
  show (dbl x ++ (true :: true :: w)).length = _
  rw [Found.Pnp76.app_len, dbl_len]
  rfl

theorem q_len_le (k : Nat) (p z : List Bool) (S : Nat) (hS : k + p.length + z.length <= S) :
    (enc z (enc p (tr k))).length <= Bn (S + S) := by
  have hk : k <= S := Nat.le_trans (Nat.le_trans (Nat.le_add_right k p.length) (Nat.le_add_right _ _)) hS
  have hp : p.length <= S := Nat.le_trans (Nat.le_trans (Nat.le_add_left p.length k) (Nat.le_add_right _ _)) hS
  have hz : z.length <= S := Nat.le_trans (Nat.le_add_left _ _) hS
  rw [enc_len, enc_len, tr_len]
  have b : (z.length + z.length) + ((p.length + p.length) + (k + 2) + 2) <= (S + S) + ((S + S) + (S + 2) + 2) :=
    Nat.add_le_add (Nat.add_le_add hz hz)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hp hp) (Nat.add_le_add_right hk 2)) 2)
  refine Nat.le_trans b ?_
  show (S + S) + ((S + S) + S) + 4 <= (S + S) + (S + S) + (S + S) + (S + S) + 4
  refine Nat.add_le_add_right ?_ 4
  rw [← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right S S) _) (Nat.le_add_right _ _)

/-- A bound for one call, monotone in S. -/
def callB (D : List Ins) (eD : PE) (S : Nat) : Nat :=
  8 * Bn (S + S) + 0 + pe eD (Bn (S + S)) + 3 + nB D * (Bn (S + S) + pe eD (Bn (S + S)) + 1)

theorem Bn_mono (m n : Nat) (h : m <= n) : Bn m <= Bn n :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h h) h) h) 4

theorem calld_bnd (D : List Ins) (eD : PE) (k : Nat) (p z : List Bool) (S : Nat) (hS : k + p.length + z.length <= S)
    (N : Nat) (hN : N <= 8 * Bn ((k + p.length + z.length) + (k + p.length + z.length)) + 0 +
        pe eD (enc z (enc p (tr k))).length + 3 +
        nB D * ((enc z (enc p (tr k))).length + pe eD (enc z (enc p (tr k))).length + 1)) :
    N <= callB D eD S := by
  have hq := q_len_le k p z S hS
  have hpe := pe_mono _ _ hq eD
  refine Nat.le_trans hN ?_
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 8 (Bn_mono _ _ (Nat.add_le_add hS hS))) 0) hpe) 3) ?_
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add hq hpe) 1)

theorem callB_mono (D : List Ins) (eD : PE) (m n : Nat) (h : m <= n) : callB D eD m <= callB D eD n := by
  have h2 : Bn (m + m) <= Bn (n + n) := Bn_mono _ _ (Nat.add_le_add h h)
  have hpe := pe_mono _ _ h2 eD
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 8 h2) 0) hpe) 3) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add h2 hpe) 1))

end Found.Pnp81

#print axioms Found.Pnp81.fa_frag
#print axioms Found.Pnp81.fa_app_l
#print axioms Found.Pnp81.fa_app_r
#print axioms Found.Pnp81.fa_map
#print axioms Found.Pnp81.fa_ins
#print axioms Found.Pnp81.callP_len
#print axioms Found.Pnp81.dbl_len
#print axioms Found.Pnp81.enc_len
#print axioms Found.Pnp81.q_len_le
#print axioms Found.Pnp81.Bn_mono
#print axioms Found.Pnp81.calld_bnd
#print axioms Found.Pnp81.callB_mono
