/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 354. found/Owf354 -- the distinguisher built from a decider, computed (T332,
  Liu--Pass forward in average form, 14).

  On the inputs dIn u w m adv = <u, w, 1^m, adv> the map tD rebuilds z = zIn (u ++ w) m adv,
  runs D on z with fuel pe b |z| (Owf311.cf_runS), computes N = (spl m).2 (Owf303.cf_spl) and
  answers 1 exactly when the output (or [] if D does not halt) has length at most N
  (dp N y = [], Owf310.cf_eq2).  Owf310.comp_runP gives a program for it.
    * dIn, IsDIn, d0-d3, cf_pkD; zB, zB_val; NB, NB_val;
    * testT: the test on v = u ++ w; tD, tD_val, cf_tD;
    * dist_prog: a program D' and budget b' with acc D' at fuel >= pe b' |dIn u w m adv| equal
      to testT D b m adv (u ++ w).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf353

namespace Found.Owf354

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf3 (acc)
open Found.Owf37 (dp)
open Found.Owf125 (frun)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf276 (tup_enc)
open Found.Owf300 (spl)
open Found.Owf302 (sst IsS p1_s)
open Found.Owf305 (bitv)
open Found.Owf313 (zIn)
open Found.Owf325 (pk0 pkS)

def dIn (u w : List Bool) (m : Nat) (adv : List Bool) : List Bool := enc u (enc w (enc (tr m) (enc adv [])))

def IsDIn (z : List Bool) : Prop :=
  Exists fun u => Exists fun w => Exists fun m => Exists fun adv => z = dIn u w m adv

theorem d0 (u w : List Bool) (m : Nat) (adv : List Bool) : pk 0 (dIn u w m adv) = u := pk0 _ _
theorem d1 (u w : List Bool) (m : Nat) (adv : List Bool) : pk 1 (dIn u w m adv) = w := by
  unfold dIn
  rw [pkS, pk0]
theorem d2 (u w : List Bool) (m : Nat) (adv : List Bool) : pk 2 (dIn u w m adv) = tr m := by
  unfold dIn
  rw [pkS, pkS, pk0]
theorem d3 (u w : List Bool) (m : Nat) (adv : List Bool) : pk 3 (dIn u w m adv) = adv := by
  unfold dIn
  rw [pkS, pkS, pkS, pk0]

theorem cf_pkD (k d : Nat) (hkd : (k + 1) + d = 4) : CompF IsDIn (pk k) :=
  cf_mono (IsTupF (k + 1)) IsDIn (pk k) (cf_proj k) (fun z h => by
    have ⟨u, w, m, adv, hz⟩ := h
    have h4 : IsTupF 4 (dIn u w m adv) := tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro)))
    rw [<- hz, <- hkd] at h4
    exact Found.Owf227.tup_down d (k + 1) z h4)

def zB (z : List Bool) : List Bool := enc (pk 0 z ++ pk 1 z) (enc (pk 2 z) (pk 3 z))

theorem zB_val (u w : List Bool) (m : Nat) (adv : List Bool) : zB (dIn u w m adv) = zIn (u ++ w) m adv := by
  unfold zB
  rw [d0, d1, d2, d3]
  rfl

def NB (z : List Bool) : List Bool :=
  pk 1 (sst (spl (pk 2 z).length).1 (spl (pk 2 z).length).2 (pow2 (spl (pk 2 z).length).1))

theorem NB_val (u w : List Bool) (m : Nat) (adv : List Bool) : NB (dIn u w m adv) = tr (spl m).2 := by
  unfold NB
  rw [d2, tr_len, p1_s]

section
variable (D : RMN.Prog) (b : PE)

def testT (m : Nat) (adv v : List Bool) : Bool :=
  beqL (dp (spl m).2 (optL (RMN.run D (pe b (zIn v m adv).length) (zIn v m adv)))) []

def oB (z : List Bool) : List Bool := optL (frun (D.1 :: D.2) (pe b (zB z).length) (zB z))

def tD (z : List Bool) : List Bool := tr (bitv (beqL (dp (NB z).length (oB D b z)) []))

theorem tD_val (u w : List Bool) (m : Nat) (adv : List Bool) :
    tD D b (dIn u w m adv) = tr (bitv (testT D b m adv (u ++ w))) := by
  unfold tD oB
  rw [NB_val, tr_len, zB_val]
  rfl

theorem cf_tD : CompF IsDIn (tD D b) := by
  have c0 := cf_pkD 0 3 rfl
  have c1 := cf_pkD 1 2 rfl
  have c2 := cf_pkD 2 1 rfl
  have c3 := cf_pkD 3 0 rfl
  have cZ : CompF IsDIn zB := cf_cons2 IsDIn _ _ (cf_app2 IsDIn _ _ c0 c1) (cf_cons2 IsDIn _ _ c2 c3)
  have cL : CompF IsDIn (fun z => tr (zB z).length) :=
    cf_comp IsDIn (fun _ => True) zB _ cZ (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cO : CompF IsDIn (oB D b) :=
    Found.Owf311.cf_runS (D.1 :: D.2) b .x IsDIn _ zB cL cZ (fun z => (zB z).length) (fun _ _ => rfl)
      (fun _ _ => Nat.le_refl _)
  have cSp : CompF IsDIn (fun z => sst (spl (pk 2 z).length).1 (spl (pk 2 z).length).2 (pow2 (spl (pk 2 z).length).1)) :=
    cf_comp IsDIn (fun _ => True) (pk 2) _ c2 Found.Owf303.cf_spl (fun _ _ => True.intro)
  have cN : CompF IsDIn NB :=
    cf_comp IsDIn IsS _ (pk 1) cSp (Found.Owf302.cf_pkS 1 1 rfl)
      (fun _ _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cD := Found.Owf275.cf_dp2 IsDIn NB (oB D b) cN cO (fun z => (NB z).length) (fun z h => by
    have ⟨u, w, m, adv, hz⟩ := h
    rw [hz, NB_val, tr_len])
  exact Found.Owf310.cf_eq2 IsDIn _ (fun _ => []) cD (Found.Owf222.cf_nil IsDIn)

theorem bit_tr (x : Bool) : Found.Owf3.bitOut (some (tr (bitv x))) = x := by
  cases x <;> rfl

theorem dist_prog : Exists fun D' : RMN.Prog => Exists fun b' : PE =>
    forall (u w : List Bool) (m : Nat) (adv : List Bool) (t : Nat), pe b' (dIn u w m adv).length <= t ->
      acc RMN D' t (dIn u w m adv) = testT D b m adv (u ++ w) := by
  have ⟨D', b', h⟩ := Found.Owf310.comp_runP IsDIn (tD D b) (cf_tD D b)
  refine Exists.intro D' (Exists.intro b' (fun u w m adv t ht => ?_))
  have hr := RMN.fuel_mono D' _ t _ _ (h (dIn u w m adv) (Exists.intro u (Exists.intro w (Exists.intro m
    (Exists.intro adv rfl))))) ht
  show Found.Owf3.bitOut (RMN.run D' t (dIn u w m adv)) = _
  rw [hr, tD_val]
  exact bit_tr _

end

end Found.Owf354

#print axioms Found.Owf354.d0
#print axioms Found.Owf354.d1
#print axioms Found.Owf354.d2
#print axioms Found.Owf354.d3
#print axioms Found.Owf354.cf_pkD
#print axioms Found.Owf354.zB_val
#print axioms Found.Owf354.NB_val
#print axioms Found.Owf354.tD_val
#print axioms Found.Owf354.cf_tD
#print axioms Found.Owf354.bit_tr
#print axioms Found.Owf354.dist_prog
