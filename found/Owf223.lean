/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 223. found/Owf223 -- the block map Gt is computed (T332L, the general generator,
  P5b 9).

  From z = enc (1^n) (enc (1^t) (enc w [])) the stages build the iteration input
  enc (1^N) (enc (1^t) (st n [] w)) with N = pe (cB cG) |z| (cf_len, cf_poly, cf_nil, pairs and
  Cons), run t steps of gB G (Owf216.iter_comp, Owf221) and read the accumulator.  Every
  iterate is a state and is at most N long once |G n u| <= pe cG n for |u| <= n + n.
    * gt_le, dpI_le, st_len: lengths;
    * gtF, cf_Gt: CompF of (n, t, w) to Gt (G n) (n + n) t w.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf222

namespace Found.Owf223

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp len_app)
open Found.Owf94 (Gt)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf187 (CompR compR_comp)
open Found.Owf188 (compR_mono enc_le_l enc_le_r)
open Found.Owf215 (iterL)
open Found.Owf216 (IterR iter_comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (cf_snd IsE3 cf_third st Pst sndF gB gB_st IsG cf_gB dpI iter_gB kAcc)
open Found.Owf222 (IsP cf_cons cf_len cf_nil)

theorem gt_le (G : List Bool -> List Bool) (K C : Nat) (hG : forall u : List Bool, u.length <= K -> (G u).length <= C) :
    forall (t : Nat) (w : List Bool), (Gt G K t w).length <= t * C
  | 0, _ => Nat.zero_le _
  | t + 1, w => by
    show (G (tk K w) ++ Gt G K t (dp K w)).length <= (t + 1) * C
    rw [len_app]
    refine Nat.le_trans (Nat.add_le_add (hG _ (Found.Owf197.len_tk_n K w)) (gt_le G K C hG t (dp K w))) (Nat.le_of_eq ?_)
    lib_nat

theorem dpI_le (K : Nat) : forall (t : Nat) (w : List Bool), (dpI K t w).length <= w.length
  | 0, _ => Nat.le_refl _
  | t + 1, w => Nat.le_trans (dpI_le K t (dp K w)) (Found.Owf192.len_dp_le K w)

theorem st_len (n : Nat) (acc rest : List Bool) :
    (st n acc rest).length = 2 * n + 4 * acc.length + 4 * rest.length + 12 := by
  show (enc (tr n) (enc (enc acc (enc rest [])) [])).length = _
  rw [enc_len, enc_len, enc_len, enc_len, tr_len]
  show n + n + 2 + (acc.length + acc.length + 2 + (rest.length + rest.length + 2 + 0) +
    (acc.length + acc.length + 2 + (rest.length + rest.length + 2 + 0)) + 2 + 0) = _
  generalize acc.length = a
  generalize rest.length = r
  lib_nat

def IsGt (z : List Bool) : Prop :=
  Exists fun n => Exists fun t => Exists fun w => z = enc (tr n) (enc (tr t) (enc w []))

/-- The bound on the states. -/
def cB (cG : PE) : PE := .add (.add (.mul (.c 6) .x) (.mul (.c 4) (.mul .x cG))) (.c 12)

def gtF (G : Nat -> List Bool -> List Bool) (z : List Bool) : List Bool :=
  Gt (G (fE z).length) ((fE z).length + (fE z).length) (sndF z).length (fE (sE (sE z)))

/-- The parts of the iteration input. -/
def jW (z : List Bool) : List Bool := fE (sE (sE z))
def jX (z : List Bool) : List Bool := enc ((fun _ => ([] : List Bool)) z) (enc (jW z) [])
def jS (z : List Bool) : List Bool := enc (fE z) (enc (jX z) [])
def jIn (z : List Bool) : List Bool :=
  enc (fE (enc (sndF z) (enc (jS z) []))) (fE (sE (enc (sndF z) (enc (jS z) []))))
def jN (cG : PE) (z : List Bool) : List Bool := tr (pe (cB cG) (tr z.length).length)
def jAll (cG : PE) (z : List Bool) : List Bool :=
  enc (fE (enc (jN cG z) (enc (jIn z) []))) (fE (sE (enc (jN cG z) (enc (jIn z) []))))

theorem cf_jAll (cG : PE) : CompF IsGt (jAll cG) := by
  have pE : forall z, IsGt z -> IsE z := fun z h => by
    have ⟨n, t, w, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, IsGt z -> IsE2 z := fun z h => by
    have ⟨n, t, w, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hz))
  have pE3 : forall z, IsGt z -> IsE3 z := fun z h => by
    have ⟨n, t, w, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] hz)))
  have cN : CompF IsGt fE := cf_mono IsE IsGt fE cf_fst pE
  have cT : CompF IsGt sndF := cf_mono IsE2 IsGt _ cf_snd pE2
  have cW : CompF IsGt jW := cf_mono IsE3 IsGt _ cf_third pE3
  have cX : CompF IsGt jX := cf_pair IsGt _ jW (cf_nil IsGt) cW
  have cS : CompF IsGt jS := cf_pair IsGt fE jX cN cX
  have cIn : CompF IsGt jIn := cf_comp IsGt IsP (fun z => enc (sndF z) (enc (jS z) [])) _ (cf_pair IsGt sndF jS cT cS)
    cf_cons (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cNN : CompF IsGt (jN cG) := cf_comp IsGt IsU (fun z => tr z.length) _ (cf_len IsGt) (cf_poly (cB cG))
    (fun z _ => Exists.intro _ rfl)
  exact cf_comp IsGt IsP (fun z => enc (jN cG z) (enc (jIn z) [])) _ (cf_pair IsGt (jN cG) jIn cNN cIn) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))

theorem jAll_val (cG : PE) (n t : Nat) (w : List Bool) :
    jAll cG (enc (tr n) (enc (tr t) (enc w []))) =
      enc (tr (pe (cB cG) (enc (tr n) (enc (tr t) (enc w []))).length)) (enc (tr t) (st n [] w)) := by
  let z := enc (tr n) (enc (tr t) (enc w []))
  have hN : fE z = tr n := fE_enc _ _
  have hT : sndF z = tr t := by
    show fE (sE (enc (tr n) (enc (tr t) (enc w [])))) = _
    rw [sE_enc, fE_enc]
  have hW : jW z = w := by
    show fE (sE (sE (enc (tr n) (enc (tr t) (enc w []))))) = _
    rw [sE_enc, sE_enc, fE_enc]
  have hS : jS z = st n [] w := by
    show enc (fE z) (enc (enc [] (enc (jW z) [])) []) = _
    rw [hN, hW]
    rfl
  have hIn : jIn z = enc (tr t) (st n [] w) := by
    show enc (fE (enc (sndF z) (enc (jS z) []))) (fE (sE (enc (sndF z) (enc (jS z) [])))) = _
    rw [fE_enc, sE_enc, fE_enc, hT, hS]
  have hNN : jN cG z = tr (pe (cB cG) z.length) := by
    show tr (pe (cB cG) (tr z.length).length) = _
    rw [tr_len]
  show enc (fE (enc (jN cG z) (enc (jIn z) []))) (fE (sE (enc (jN cG z) (enc (jIn z) [])))) = _
  rw [fE_enc, sE_enc, fE_enc, hNN, hIn]
  all_goals rfl

theorem kAcc_st (n : Nat) (acc rest : List Bool) : kAcc (st n acc rest) = acc := by
  show fE (fE (sE (enc (tr n) (enc (enc acc (enc rest [])) [])))) = acc
  rw [sE_enc, fE_enc, fE_enc]

theorem cf_Gt (G : Nat -> List Bool -> List Bool) (hG : CompF IsG (fun z => G (fE z).length (sndF z))) (cG : PE)
    (hGl : forall (n : Nat) (u : List Bool), u.length <= n + n -> (G n u).length <= pe cG n) :
    CompF IsGt (gtF G) := by
  have c1 := cf_jAll cG
  have c2 := iter_comp (gB G) Pst (cf_gB G hG)
  have c3 : CompF Pst kAcc := by
    have pX : forall z, Pst z -> IsE (Found.Owf221.kX z) := fun z h => by
      have ⟨n, acc, rest, hz⟩ := h
      refine Exists.intro acc (Exists.intro (enc rest []) ?_)
      rw [hz]
      show fE (sE (enc (tr n) (enc (enc acc (enc rest [])) []))) = _
      rw [sE_enc, fE_enc]
    exact cf_comp Pst IsE Found.Owf221.kX fE
      (cf_mono IsE2 Pst _ cf_snd (fun z h => by
        have ⟨n, acc, rest, hz⟩ := h
        exact Exists.intro _ (Exists.intro _ (Exists.intro [] hz)))) cf_fst pX
  refine compR_mono _ _ (compR_comp _ _ (compR_comp _ _ c1 c2) c3) ?_
  intro z y hzy
  have ⟨⟨n, t, w, hz⟩, hy0⟩ := hzy
  have hy : y = gtF G z := hy0
  let L := z.length
  let N := pe (cB cG) L
  have e1 : jAll cG z = enc (tr N) (enc (tr t) (st n [] w)) := by
    show jAll cG z = enc (tr (pe (cB cG) z.length)) (enc (tr t) (st n [] w))
    rw [hz]
    exact jAll_val cG n t w
  have hn : n <= L := by
    have a := enc_le_l (tr n) (enc (tr t) (enc w []))
    rw [tr_len, <- hz] at a
    exact a
  have ht : t <= L := by
    have a := Nat.le_trans (enc_le_l (tr t) (enc w [])) (enc_le_r (tr n) (enc (tr t) (enc w [])))
    rw [tr_len, <- hz] at a
    exact a
  have hw : w.length <= L := by
    have a := Nat.le_trans (enc_le_l w []) (Nat.le_trans (enc_le_r (tr t) (enc w [])) (enc_le_r (tr n) (enc (tr t) (enc w []))))
    rw [<- hz] at a
    exact a
  have it : forall i, iterL (gB G) i (st n [] w) = st n (Gt (G n) (n + n) i w) (dpI (n + n) i w) :=
    fun i => iter_gB G n i [] w
  refine Exists.intro (iterL (gB G) t (st n [] w)) (And.intro ?_ ?_)
  · refine Exists.intro (enc (tr N) (enc (tr t) (st n [] w))) (And.intro (And.intro (Exists.intro n (Exists.intro t
      (Exists.intro w hz))) e1.symm) ?_)
    refine Exists.intro N (Exists.intro t (Exists.intro (st n [] w) (And.intro ?_ (And.intro rfl rfl))))
    intro i hi
    rw [it i]
    refine And.intro (Exists.intro n (Exists.intro _ (Exists.intro _ rfl))) ?_
    rw [st_len]
    have g1 : (Gt (G n) (n + n) i w).length <= L * pe cG L :=
      Nat.le_trans (gt_le (G n) (n + n) (pe cG n) (hGl n) i w)
        (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hi) ht) (pe_mono _ _ hn cG))
    have g2 : (dpI (n + n) i w).length <= L := Nat.le_trans (dpI_le (n + n) i w) hw
    show _ <= 6 * L + 4 * (L * pe cG L) + 12
    refine Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hn)
      (Nat.mul_le_mul_left 4 g1)) (Nat.mul_le_mul_left 4 g2)) (Nat.le_of_eq ?_)) 12
    generalize L * pe cG L = M
    lib_nat
  · refine And.intro (Exists.intro n (Exists.intro _ (Exists.intro _ (it t)))) ?_
    rw [hy, it t, hz, kAcc_st]
    show Gt (G (fE (enc (tr n) (enc (tr t) (enc w [])))).length)
      ((fE (enc (tr n) (enc (tr t) (enc w [])))).length + (fE (enc (tr n) (enc (tr t) (enc w [])))).length)
      (fE (sE (enc (tr n) (enc (tr t) (enc w []))))).length (fE (sE (sE (enc (tr n) (enc (tr t) (enc w [])))))) = _
    rw [fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, tr_len, tr_len]

end Found.Owf223

#print axioms Found.Owf223.gt_le
#print axioms Found.Owf223.dpI_le
#print axioms Found.Owf223.st_len
#print axioms Found.Owf223.cf_jAll
#print axioms Found.Owf223.jAll_val
#print axioms Found.Owf223.kAcc_st
#print axioms Found.Owf223.cf_Gt
