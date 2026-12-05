/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 314. found/Owf314 -- the decider, computed (T332L, Liu--Pass backward, 23).

  On z = enc x (enc (1^m) adv) the decider starts the loop of Owf312 at lst z (0^B) 1 0 0
  (B, N from the split of m) and runs N + 1 steps with the test of Owf313; the count is
  decL of the clocked decoder at length m and the inverter invP (fuel pe eA |z|).
    * IsZ, x0F, decF; lst_len;
    * traj: the states along the way (shape and length <= 8 |z| + 12);
    * cf_decF: the decider is computed on its inputs;
    * decF_val: decF z = 1^(decL (Rdec I Q m) invP (N + 1) x 0 (N + 1)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf313

namespace Found.Owf314

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf20 (zs)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF IsE2 cf_comp cf_ext cf_mono cf_id)
open Found.Owf221 (cf_snd)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf293 (decL)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)
open Found.Owf302 (sst IsS p0_s p1_s)
open Found.Owf305 (bitv)
open Found.Owf308 (binB binB_len)
open Found.Owf312 (scan scan_le scan_decL lst lstep it_alive cf_lstep p3_l)
open Found.Owf313 (zIn IsLS invP tst cf_tst tst_val m_le)

def IsZ (z : List Bool) : Prop := Exists fun x => Exists fun m => Exists fun adv => z = zIn x m adv

def Mz (z : List Bool) : List Bool := fE (sE z)
def Sz (z : List Bool) : List Bool := sst (spl (Mz z).length).1 (spl (Mz z).length).2 (pow2 (spl (Mz z).length).1)

def x0F (z : List Bool) : List Bool :=
  enc z (enc (zs (pk 0 (Sz z)).length) (enc (tr 1) (enc [] (enc [] []))))

def jF (z : List Bool) : List Bool := pk 1 (Sz z) ++ tr 1

theorem mz_val (x : List Bool) (m : Nat) (adv : List Bool) : Mz (zIn x m adv) = tr m := by
  unfold Mz zIn
  rw [sE_enc, fE_enc]

theorem x0_val (x : List Bool) (m : Nat) (adv : List Bool) :
    x0F (zIn x m adv) = lst (zIn x m adv) (binB (spl m).1 0) 1 0 0 := by
  unfold x0F Sz
  rw [mz_val, tr_len, p0_s, tr_len]
  rfl

theorem jF_val (x : List Bool) (m : Nat) (adv : List Bool) : jF (zIn x m adv) = tr ((spl m).2 + 1) := by
  unfold jF Sz
  rw [mz_val, tr_len, p1_s, Found.Owf195.tr_app]

theorem lst_len (z0 q : List Bool) (a c i : Nat) :
    (lst z0 q a c i).length =
      (z0.length + z0.length + 2) + ((q.length + q.length + 2) + ((a + a + 2) + ((c + c + 2) + ((i + i + 2) + 0)))) := by
  unfold lst
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len]
  try rfl

section
variable (As : List (List Ins)) (eA : PE) (I : List Ins) (Q : PE)

def Tf (x : List Bool) (m : Nat) (adv : List Bool) (l : Nat) : Bool :=
  Found.Owf292.succI (Rdec I Q m) (invP As eA (spl m).1 (zIn x m adv).length m adv) l x

theorem hT (x : List Bool) (m : Nat) (adv : List Bool) :
    forall a c i, tst As eA I Q (lst (zIn x m adv) (binB (spl m).1 i) a c i) = tr (bitv (Tf As eA I Q x m adv i)) :=
  fun a c i => tst_val As eA I Q x m adv a c i

theorem traj (x : List Bool) (m : Nat) (adv : List Bool) (i : Nat) (hi : i <= m) :
    IsLS (iterL (lstep (tst As eA I Q)) i (lst (zIn x m adv) (binB (spl m).1 0) 1 0 0)) /\
    (iterL (lstep (tst As eA I Q)) i (lst (zIn x m adv) (binB (spl m).1 0) 1 0 0)).length <=
      8 * (zIn x m adv).length + 12 := by
  have ⟨a', c', h1, h2, h3⟩ := it_alive (tst As eA I Q) (zIn x m adv) (spl m).1 (Tf As eA I Q x m adv)
    (hT As eA I Q x m adv) i i 0 0 (Nat.zero_add i)
  rw [Nat.zero_add] at h1
  rw [h1]
  refine And.intro (Exists.intro x (Exists.intro m (Exists.intro adv (Exists.intro a' (Exists.intro c' (Exists.intro i rfl)))))) ?_
  have hc : c' <= i := by
    have e : c' + 0 = 0 + scan (Tf As eA I Q x m adv) i 0 i := h2
    rw [Nat.add_zero, Nat.zero_add] at e
    rw [e]
    exact scan_le _ i i 0 (Nat.zero_add i)
  have hz := m_le x m adv
  have hB : (binB (spl m).1 i).length <= m :=
    Nat.le_trans (Nat.le_of_eq (binB_len _ i)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (spl_inv m).1))
  rw [lst_len]
  generalize (zIn x m adv).length = Z at hz
  generalize (binB (spl m).1 i).length = L at hB
  have bL := Nat.le_trans hB hz
  have bI := Nat.le_trans hi hz
  have bC := Nat.le_trans hc bI
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add bL bL) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h3 h3) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add bC bC) 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add bI bI) 2) 0)))) _) ?_
  refine Nat.le.intro (k := 0) ?_
  lib_nat

def decF (z : List Bool) : List Bool := pk 3 (iterL (lstep (tst As eA I Q)) ((spl (Mz z).length).2 + 1) (x0F z))

set_option maxHeartbeats 0 in
theorem cf_decF : CompF IsZ (decF As eA I Q) := by
  have cM : CompF IsZ Mz := cf_mono IsE2 IsZ _ cf_snd (fun z h => by
    have ⟨x, m, adv, e⟩ := h
    rw [e]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cS : CompF IsZ Sz := cf_comp IsZ (fun _ => True) Mz _ cM Found.Owf303.cf_spl (fun _ _ => True.intro)
  have cpk : forall k d, (k + 1) + d = 3 -> CompF IsZ (fun z => pk k (Sz z)) := fun k d hkd =>
    cf_comp IsZ IsS Sz (pk k) cS (Found.Owf302.cf_pkS k d hkd)
      (fun _ _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cZs : CompF IsZ (fun z => zs (pk 0 (Sz z)).length) :=
    cf_comp IsZ Found.Owf220.IsU _ (fun y => zs y.length) (cpk 0 2 rfl) Found.Owf280.cf_zsU (fun z _ => by
      unfold Sz
      rw [p0_s]
      exact Exists.intro _ rfl)
  have cx0 : CompF IsZ x0F := cf_cons2 IsZ _ _ (cf_id IsZ) (cf_cons2 IsZ _ _ cZs (cf_cons2 IsZ _ _ (cf_one IsZ)
    (cf_cons2 IsZ _ _ (Found.Owf222.cf_nil IsZ) (cf_cons2 IsZ _ _ (Found.Owf222.cf_nil IsZ) (Found.Owf222.cf_nil IsZ)))))
  have cj : CompF IsZ jF := cf_app2 IsZ _ _ (cpk 1 1 rfl) (cf_one IsZ)
  have cg : CompF IsLS (lstep (tst As eA I Q)) :=
    cf_lstep (tst As eA I Q) IsLS (fun st h => by
      have ⟨x, m, adv, a, c, i, e⟩ := h
      exact Exists.intro _ (Exists.intro _ (Exists.intro a (Exists.intro c (Exists.intro i e)))))
      (cf_tst As eA I Q) (fun st _ => by unfold tst; rw [tr_len])
  have c := Found.Owf229.cf_iterG IsZ IsLS (lstep (tst As eA I Q)) x0F jF (fun z => (spl (Mz z).length).2 + 1)
    cg cx0 cj (fun z h => by
      have ⟨x, m, adv, e⟩ := h
      rw [e, jF_val, mz_val, tr_len])
    (.add (.mul (.c 8) .x) (.c 12))
    (fun z h i hi => by
      have ⟨x, m, adv, e⟩ := h
      rw [e] at hi
      rw [e, x0_val]
      rw [mz_val, tr_len] at hi
      have hm : i <= m := Nat.le_trans (Nat.le_of_succ_le_succ hi)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (spl_inv m).1))
      exact traj As eA I Q x m adv i hm)
  have c2 := cf_comp IsZ IsLS _ (pk 3) c (cf_mono _ IsLS _ (Found.Owf312.cf_pkL 3 1 rfl) (fun st h => by
      have ⟨x, m, adv, a, c, i, e⟩ := h
      exact Exists.intro _ (Exists.intro _ (Exists.intro a (Exists.intro c (Exists.intro i e))))))
    (fun z h => by
      have ⟨x, m, adv, e⟩ := h
      rw [e, x0_val, mz_val, tr_len]
      have ⟨a', c', h1, _, _⟩ := it_alive (tst As eA I Q) (zIn x m adv) (spl m).1 (Tf As eA I Q x m adv)
        (hT As eA I Q x m adv) ((spl m).2 + 1) ((spl m).2 + 1) 0 0 (Nat.zero_add _)
      rw [Nat.zero_add] at h1
      rw [h1]
      exact Exists.intro x (Exists.intro m (Exists.intro adv (Exists.intro a' (Exists.intro c' (Exists.intro _ rfl))))))
  exact c2

theorem decF_val (x : List Bool) (m : Nat) (adv : List Bool) :
    decF As eA I Q (zIn x m adv) =
      tr (decL (Rdec I Q m) (invP As eA (spl m).1 (zIn x m adv).length m adv) ((spl m).2 + 1) x 0 ((spl m).2 + 1)) := by
  unfold decF
  rw [mz_val, tr_len, x0_val]
  rw [Found.Owf312.it_scan (tst As eA I Q) (zIn x m adv) (spl m).1 (Tf As eA I Q x m adv) (hT As eA I Q x m adv)]
  rw [scan_decL]
  try rfl

end

end Found.Owf314

#print axioms Found.Owf314.mz_val
#print axioms Found.Owf314.x0_val
#print axioms Found.Owf314.jF_val
#print axioms Found.Owf314.lst_len
#print axioms Found.Owf314.hT
#print axioms Found.Owf314.traj
#print axioms Found.Owf314.cf_decF
#print axioms Found.Owf314.decF_val
