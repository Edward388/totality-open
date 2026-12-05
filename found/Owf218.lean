/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 218. found/Owf218 -- the context call for computable relations, and pairs
  (T332L, the general generator, P5b 4).

  Owf188 calls a computable function in a context; here the same three stages call a computable
  relation S: enc u (enc u' p) goes to enc u' (enc v p) whenever S u v (ctx_compR).  With the
  duplication stage (Owf217) this gives pairs: if S z a and T z b then z goes to
  enc a (enc b []) (pair_comp).  The tuple projections come from Fst and Drop.
    * R2S, CtxS, evo_RR, ctx_compR;
    * pair_comp, snd_comp, compR_id.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf217

namespace Found.Owf218

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf125 (frun)
open Found.Owf132 (CompN compN_eq bP)
open Found.Owf139 (bnd_ok)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf186 (EvalO evo_res evOB)
open Found.Owf187 (CompR compR_comp compR_stage compR_drop)
open Found.Owf188 (compR_mono enc_le_l enc_le_r ref_R evOB_eq QOf cEOf)
open Found.Owf217 (compR_fst compR_dup)

def R2S (S : List Bool -> List Bool -> Prop) (z y : List Bool) : Prop :=
  Exists fun u => Exists fun u' => Exists fun p => Exists fun v => S u v /\
    z = enc (tr u.length) (enc u (enc u' p)) /\ y = enc (tr u.length) (enc u' (enc v p))

def CtxS (S : List Bool -> List Bool -> Prop) (z w : List Bool) : Prop :=
  Exists fun u => Exists fun u' => Exists fun p => Exists fun v => S u v /\ z = enc u (enc u' p) /\ w = enc u' (enc v p)

theorem evo_RR (S : List Bool -> List Bool -> Prop) (Fs : List (List Ins)) (cf : PE)
    (hF : forall z y, S z y -> frun Fs (pe cf z.length) z = some y) : CompR (R2S S) := by
  refine compR_stage (EvalO (QOf Fs cf) (CompN Fs cf)) (cEOf (QOf Fs cf)) (R2S S) ?_
  intro z y hzy t ht
  have ⟨u, u', p, v, hS, hz, hy⟩ := hzy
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
  rw [compN_eq Fs cf u.length u _ hc, hF u v hS]
  rfl


theorem ctx_compR (S : List Bool -> List Bool -> Prop) (hS : CompR S) : CompR (CtxS S) := by
  have ⟨Fs, cf, hF⟩ := hS
  refine compR_mono _ _ (compR_comp _ _ (compR_comp _ _ ref_R (evo_RR S Fs cf hF)) compR_drop) ?_
  intro z w hzw
  have ⟨u, u', p, v, hv, hz, hw⟩ := hzw
  refine Exists.intro (enc (tr u.length) (enc u' (enc v p))) (And.intro ?_ ?_)
  · refine Exists.intro (enc (tr u.length) (enc u (enc u' p))) (And.intro ?_ ?_)
    · exact Exists.intro u (Exists.intro (enc u' p) (And.intro hz rfl))
    · exact Exists.intro u (Exists.intro u' (Exists.intro p (Exists.intro v (And.intro hv (And.intro rfl rfl)))))
  · exact Exists.intro (tr u.length) (by rw [hw])


/-- Pairs of two computable relations of the same input. -/
theorem pair_comp (S T : List Bool -> List Bool -> Prop) (hS : CompR S) (hT : CompR T) :
    CompR (fun z w => Exists fun a => Exists fun b => S z a /\ T z b /\ w = enc a (enc b [])) := by
  refine compR_mono _ _ (compR_comp _ _ (compR_comp _ _ compR_dup (ctx_compR S hS)) (ctx_compR T hT)) ?_
  intro z w hzw
  have ⟨a, b, ha, hb, hw⟩ := hzw
  refine Exists.intro (enc z (enc a [])) (And.intro ?_ ?_)
  · refine Exists.intro (enc z (enc z [])) (And.intro rfl ?_)
    exact Exists.intro z (Exists.intro z (Exists.intro [] (Exists.intro a (And.intro ha (And.intro rfl rfl)))))
  · exact Exists.intro z (Exists.intro a (Exists.intro [] (Exists.intro b (And.intro hb (And.intro rfl hw)))))

/-- The second component. -/
theorem snd_comp : CompR (fun z y => Exists fun a => Exists fun r => z = enc a (enc y r)) := by
  refine compR_mono _ _ (compR_comp _ _ compR_drop compR_fst) ?_
  intro z y hzy
  have ⟨a, r, hz⟩ := hzy
  exact Exists.intro (enc y r) (And.intro (Exists.intro a hz) (Exists.intro r rfl))

theorem compR_id : CompR (fun z y => y = z) :=
  Exists.intro [] (Exists.intro (.c 0) (fun z y h => by rw [h]; rfl))

end Found.Owf218

#print axioms Found.Owf218.evo_RR
#print axioms Found.Owf218.ctx_compR
#print axioms Found.Owf218.pair_comp
#print axioms Found.Owf218.snd_comp
#print axioms Found.Owf218.compR_id
