/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 188. found/Owf188 -- calling a computable function in a context (T332L, computing
  FG, 4).

  For g computed by Fs within pe cf |u|, three stages send enc u (enc u' p) to
  enc u' (enc (g u) p): Ref (Owf137) puts 1^|u| in front, EvalO (Owf186) runs CompN Fs cf on
  enc u (1^|u|) at the clock bP |Fs| cf x (which covers bndN, Owf139.bnd_ok), and Drop
  (Owf187) removes 1^|u|.
    * compR_mono, enc_le_l, enc_le_r: helpers;
    * CtxR, ref_R, evo_R, ctx_comp: the context call is a staged computation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf187

namespace Found.Owf188

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf125 (frun)
open Found.Owf132 (CompN compN_eq bP)
open Found.Owf137 (Ref ref_res refB)
open Found.Owf139 (bnd_ok)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf186 (EvalO evo_res evOB)
open Found.Owf187 (CompR compR_comp compR_stage compR_drop)

theorem compR_mono (R R' : List Bool -> List Bool -> Prop) (h : CompR R) (hR : forall z w, R' z w -> R z w) :
    CompR R' := by
  have ⟨Fs, cf, hF⟩ := h
  exact Exists.intro Fs (Exists.intro cf (fun z w hzw => hF z w (hR z w hzw)))

theorem enc_le_l (a b : List Bool) : a.length <= (enc a b).length := by
  rw [enc_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem enc_le_r (a b : List Bool) : b.length <= (enc a b).length := by
  rw [enc_len]
  exact Nat.le_add_left _ _

def CtxR (g : List Bool -> List Bool) (z w : List Bool) : Prop :=
  Exists fun u => Exists fun u' => Exists fun p => z = enc u (enc u' p) /\ w = enc u' (enc (g u) p)

def R1 (z y : List Bool) : Prop := Exists fun u => Exists fun r => z = enc u r /\ y = enc (tr u.length) (enc u r)

def R2 (g : List Bool -> List Bool) (z y : List Bool) : Prop :=
  Exists fun u => Exists fun u' => Exists fun p =>
    z = enc (tr u.length) (enc u (enc u' p)) /\ y = enc (tr u.length) (enc u' (enc (g u) p))

theorem ref_R : CompR R1 := by
  refine compR_stage Ref (.add (.mul (.c 20) .x) (.c 12)) R1 ?_
  intro z y hzy t ht
  have ⟨u, r, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  refine ref_res u r t (Nat.le_trans ?_ ht)
  rw [enc_len]
  show 4 * u.length + 2 + (u.length * (2 + 2) + 1) + (3 * u.length + 1) + (3 * r.length + 1) + (3 * r.length + 1) + 2 +
    (u.length * (2 + 2) + 1) + 2 + (u.length * (2 + 2) + 1) <= 20 * (u.length + u.length + 2 + r.length) + 12
  exact Nat.le.intro (k := 21 * u.length + 14 * r.length + 40) (by
    generalize u.length = a
    generalize r.length = b
    lib_nat)

theorem evOB_eq (n U U' P m E : Nat) :
    evOB n U U' P m E = 12 * n + 8 * U + 8 * U' + 6 * P + 9 * m + E + 26 := by
  show (4 * n + 2) + (4 * U + 2) + (4 * U' + 2) + (3 * P + 1) + E + (n * (2 + 2) + 1) + 2 + (U * (2 + 2) + 1) +
    (5 * m + 5) + (3 * P + 1) + 2 + (m * (2 + 2) + 1) + 2 + (U' * (2 + 2) + 1) + 2 + (n * (2 + 2) + 1) = _
  lib_nat

def QOf (Fs : List (List Ins)) (cf : PE) : PE := bP Fs.length cf .x

def cEOf (Q : PE) : PE := .add (.add (.mul (.c 34) .x) (.mul (.c 9) Q)) (.add (Found.Pnp42.ecP Q) (.c 26))

theorem evo_R (g : List Bool -> List Bool) (Fs : List (List Ins)) (cf : PE)
    (hF : forall z, frun Fs (pe cf z.length) z = some (g z)) : CompR (R2 g) := by
  refine compR_stage (EvalO (QOf Fs cf) (CompN Fs cf)) (cEOf (QOf Fs cf)) (R2 g) ?_
  intro z y hzy t ht
  have ⟨u, u', p, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  let L := (enc (tr u.length) (enc u (enc u' p))).length
  have hn : u.length <= L := by
    have a := enc_le_l (tr u.length) (enc u (enc u' p))
    rw [tr_len] at a
    exact a
  have hU : u.length <= L := Nat.le_trans (enc_le_l u (enc u' p)) (enc_le_r _ _)
  have hU' : u'.length <= L :=
    Nat.le_trans (enc_le_l u' p) (Nat.le_trans (enc_le_r u _) (enc_le_r _ _))
  have hP : p.length <= L :=
    Nat.le_trans (enc_le_r u' p) (Nat.le_trans (enc_le_r u _) (enc_le_r _ _))
  have hb : evOB u.length u.length u'.length p.length (pe (QOf Fs cf) u.length) (Found.Pnp36.ecost (QOf Fs cf) u.length) <= t := by
    refine Nat.le_trans ?_ ht
    rw [evOB_eq, <- Found.Pnp42.ecP_pe]
    show _ <= 34 * L + 9 * pe (QOf Fs cf) L + (pe (Found.Pnp42.ecP (QOf Fs cf)) L + 26)
    have a1 : 12 * u.length + 8 * u.length + 8 * u'.length + 6 * p.length <= 34 * L := by
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 hn)
        (Nat.mul_le_mul_left 8 hU)) (Nat.mul_le_mul_left 8 hU')) (Nat.mul_le_mul_left 6 hP)) (Nat.le_of_eq ?_)
      lib_nat
    have a2 : 9 * pe (QOf Fs cf) u.length <= 9 * pe (QOf Fs cf) L := Nat.mul_le_mul_left 9 (pe_mono _ _ hn _)
    have a3 : pe (Found.Pnp42.ecP (QOf Fs cf)) u.length <= pe (Found.Pnp42.ecP (QOf Fs cf)) L := pe_mono _ _ hn _
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a1 a2) a3) 26) (Nat.le_of_eq ?_)
    generalize 34 * L = A
    generalize 9 * pe (QOf Fs cf) L = B
    generalize pe (Found.Pnp42.ecP (QOf Fs cf)) L = C
    lib_nat
  rw [evo_res (QOf Fs cf) (CompN Fs cf) u.length u u' p t hb]
  have hc : Found.Owf132.bndN Fs.length cf u.length u.length <= pe (QOf Fs cf) u.length :=
    bnd_ok Fs.length cf .x u.length u.length (Nat.le_refl _)
  rw [compN_eq Fs cf u.length u _ hc, hF u]
  rfl

theorem ctx_comp (g : List Bool -> List Bool) (hg : Comp g) : CompR (CtxR g) := by
  have ⟨Fs, cf, hF⟩ := hg
  refine compR_mono _ _ (compR_comp _ _ (compR_comp _ _ ref_R (evo_R g Fs cf hF)) compR_drop) ?_
  intro z w hzw
  have ⟨u, u', p, hz, hw⟩ := hzw
  refine Exists.intro (enc (tr u.length) (enc u' (enc (g u) p))) (And.intro ?_ ?_)
  · refine Exists.intro (enc (tr u.length) (enc u (enc u' p))) (And.intro ?_ ?_)
    · exact Exists.intro u (Exists.intro (enc u' p) (And.intro hz rfl))
    · exact Exists.intro u (Exists.intro u' (Exists.intro p (And.intro rfl rfl)))
  · exact Exists.intro (tr u.length) (by rw [hw])

end Found.Owf188

#print axioms Found.Owf188.compR_mono
#print axioms Found.Owf188.enc_le_l
#print axioms Found.Owf188.enc_le_r
#print axioms Found.Owf188.ref_R
#print axioms Found.Owf188.evOB_eq
#print axioms Found.Owf188.evo_R
#print axioms Found.Owf188.ctx_comp
