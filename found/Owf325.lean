/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 325. found/Owf325 -- one step of the Yao search loop is computed (T332L, weak to
  strong, 8; YaoLawB in RMN, Y2).

  The loop state is the flat tuple ys n y aB ans R = <1^n, y, aB, ans, R>, where R lists the
  remaining triples as <q, pre, suf, R'> (yc).  On states whose first triple has a unary q and
  whose inverter input enc (pre ++ (y ++ suf)) aB has length at most pe c n (IsYs c), the step
  ystep runs B with budget pe e n (Owf311.cf_runS), reads the answer block with dp and tk
  (Owf275), tests its image with f (Owf225.comp_cf, Owf310.cf_eq2), selects the new answer
  without branching (Owf283.cf_selS) and drops the triple (Owf226.cf_sEk).
    * ys, yc, IsYs, the projections p0_ys .. p6_ys, s7_ys;
    * yA, ystep, cf_ystep: the step is a computed map;
    * ystep_val: ystep (ys n y aB ans (yc (1^k) pre suf R)) = ys n y aB (yAns ...) R (Owf324).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf324

namespace Found.Owf325

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf185 (Comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF sEk cf_sEk cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf276 (tup_enc)
open Found.Owf305 (bitv)
open Found.Owf324 (yAns)

def ys (n : Nat) (y aB ans R : List Bool) : List Bool := enc (tr n) (enc y (enc aB (enc ans R)))

def yc (q pre suf R : List Bool) : List Bool := enc q (enc pre (enc suf R))

def IsYs (c : PE) (z : List Bool) : Prop :=
  Exists fun n => Exists fun y => Exists fun aB => Exists fun ans => Exists fun k => Exists fun pre =>
    Exists fun suf => Exists fun R => z = ys n y aB ans (yc (tr k) pre suf R) /\
      (enc (pre ++ (y ++ suf)) aB).length <= pe c n

theorem pk0 (a r : List Bool) : pk 0 (enc a r) = a := fE_enc a r

theorem pkS (k : Nat) (a r : List Bool) : pk (k + 1) (enc a r) = pk k r := by
  show fE (sEk k (sE (enc a r))) = fE (sEk k r)
  rw [sE_enc]

theorem sEkS (k : Nat) (a r : List Bool) : sEk (k + 1) (enc a r) = sEk k r := by
  show sEk k (sE (enc a r)) = sEk k r
  rw [sE_enc]

section
variable (n k : Nat) (y aB ans pre suf R : List Bool)

theorem p0_ys : pk 0 (ys n y aB ans (yc (tr k) pre suf R)) = tr n := pk0 _ _
theorem p1_ys : pk 1 (ys n y aB ans (yc (tr k) pre suf R)) = y := by
  unfold ys
  rw [pkS, pk0]
theorem p2_ys : pk 2 (ys n y aB ans (yc (tr k) pre suf R)) = aB := by
  unfold ys
  rw [pkS, pkS, pk0]
theorem p3_ys : pk 3 (ys n y aB ans (yc (tr k) pre suf R)) = ans := by
  unfold ys
  rw [pkS, pkS, pkS, pk0]
theorem p4_ys : pk 4 (ys n y aB ans (yc (tr k) pre suf R)) = tr k := by
  unfold ys yc
  rw [pkS, pkS, pkS, pkS, pk0]
theorem p5_ys : pk 5 (ys n y aB ans (yc (tr k) pre suf R)) = pre := by
  unfold ys yc
  rw [pkS, pkS, pkS, pkS, pkS, pk0]
theorem p6_ys : pk 6 (ys n y aB ans (yc (tr k) pre suf R)) = suf := by
  unfold ys yc
  rw [pkS, pkS, pkS, pkS, pkS, pkS, pk0]
theorem s7_ys : sEk 7 (ys n y aB ans (yc (tr k) pre suf R)) = R := by
  unfold ys yc
  rw [sEkS, sEkS, sEkS, sEkS, sEkS, sEkS, sEkS]
  rfl

theorem tup_ys : IsTupF 7 (ys n y aB ans (yc (tr k) pre suf R)) :=
  tup_enc 6 _ _ (tup_enc 5 _ _ (tup_enc 4 _ _ (tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _
    (tup_enc 0 _ _ True.intro))))))

end

theorem tupY (c : PE) (z : List Bool) (h : IsYs c z) : IsTupF 7 z := by
  have ⟨n, y, aB, ans, k, pre, suf, R, hz, _⟩ := h
  rw [hz]
  exact tup_ys n k y aB ans pre suf R

theorem cf_pkY (c : PE) (k d : Nat) (hkd : (k + 1) + d = 7) : CompF (IsYs c) (pk k) :=
  cf_mono (IsTupF (k + 1)) (IsYs c) (pk k) (cf_proj k) (fun z h => by
    have h7 := tupY c z h
    rw [<- hkd] at h7
    exact Found.Owf227.tup_down d (k + 1) z h7)

section
variable (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE)

/-- The answer block of the first triple. -/
def yA (z : List Bool) : List Bool :=
  tk (pk 0 z).length (dp (pk 4 z).length
    (optL (RMN.run B (pe e (pk 0 z).length) (enc (pk 5 z ++ (pk 1 z ++ pk 6 z)) (pk 2 z)))))

def ystep (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (pk 1 z) (enc (pk 2 z) (enc
    (tk ((yA B e z).length * (tk 1 (dp 1 (true :: tr (bitv (beqL (f (yA B e z)) (pk 1 z)))))).length) (yA B e z) ++
      tk ((pk 3 z).length * (tk 1 (dp (bitv (beqL (f (yA B e z)) (pk 1 z))) (tr 1))).length) (pk 3 z))
    (sEk 7 z))))

end

theorem cf_ystep (f : List Bool -> List Bool) (hf : Comp f) (B : RMN.Prog) (e c : PE) :
    CompF (IsYs c) (ystep f B e) := by
  let P := IsYs c
  have c0 := cf_pkY c 0 6 rfl
  have c1 := cf_pkY c 1 5 rfl
  have c2 := cf_pkY c 2 4 rfl
  have c3 := cf_pkY c 3 3 rfl
  have c4 := cf_pkY c 4 2 rfl
  have c5 := cf_pkY c 5 1 rfl
  have c6 := cf_pkY c 6 0 rfl
  have c7 : CompF P (sEk 7) := cf_mono (IsTupF 7) P (sEk 7) (cf_sEk 7) (fun z h => tupY c z h)
  have h0 : forall z, P z -> pk 0 z = tr (pk 0 z).length := fun z h => by
    have ⟨n, y, aB, ans, k, pre, suf, R, hz, _⟩ := h
    rw [hz, p0_ys, tr_len]
  have h4 : forall z, P z -> pk 4 z = tr (pk 4 z).length := fun z h => by
    have ⟨n, y, aB, ans, k, pre, suf, R, hz, _⟩ := h
    rw [hz, p4_ys, tr_len]
  have cU : CompF P (fun z => enc (pk 5 z ++ (pk 1 z ++ pk 6 z)) (pk 2 z)) :=
    cf_cons2 P _ _ (cf_app2 P _ _ c5 (cf_app2 P _ _ c1 c6)) c2
  have cR0 := Found.Owf311.cf_runS (B.1 :: B.2) e c P (pk 0) (fun z => enc (pk 5 z ++ (pk 1 z ++ pk 6 z)) (pk 2 z))
    c0 cU (fun z => (pk 0 z).length) h0 (fun z h => by
      have ⟨n, y, aB, ans, k, pre, suf, R, hz, hb⟩ := h
      rw [hz, p0_ys, p1_ys, p2_ys, p5_ys, p6_ys, tr_len]
      exact hb)
  have cR : CompF P (fun z => optL (RMN.run B (pe e (pk 0 z).length) (enc (pk 5 z ++ (pk 1 z ++ pk 6 z)) (pk 2 z)))) :=
    cf_ext P _ _ cR0 (fun _ _ => rfl)
  have cD := cf_dp2 P (pk 4) _ c4 cR (fun z => (pk 4 z).length) h4
  have cA : CompF P (yA B e) := cf_tk2 P (pk 0) _ c0 cD (fun z => (pk 0 z).length) h0
  have cF : CompF P (fun z => f (yA B e z)) :=
    cf_comp P (fun _ => True) (yA B e) f cA (Found.Owf225.comp_cf _ f hf) (fun _ _ => True.intro)
  have cK := Found.Owf310.cf_eq2 P (fun z => f (yA B e z)) (pk 1) cF c1
  have cSel := Found.Owf283.cf_selS P (yA B e) (pk 3) (fun _ => 1)
    (fun z => bitv (beqL (f (yA B e z)) (pk 1 z))) cA c3 (cf_one P) cK
  have cT := cf_cons2 P _ _ c0 (cf_cons2 P _ _ c1 (cf_cons2 P _ _ c2 (cf_cons2 P _ _ cSel c7)))
  exact cf_ext P _ _ cT (fun _ _ => rfl)

theorem sel_bit (X Y : List Bool) : forall b : Bool,
    (match Nat.ble 1 (bitv b) with | true => X | false => Y) = (match b with | true => X | false => Y)
  | true => rfl
  | false => rfl

theorem ystep_val (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE) (n k : Nat)
    (y aB ans pre suf R : List Bool) :
    ystep f B e (ys n y aB ans (yc (tr k) pre suf R)) = ys n y aB (yAns f B e n y aB (tr k) pre suf ans) R := by
  unfold ystep yA
  rw [p0_ys, p1_ys, p2_ys, p3_ys, p4_ys, p5_ys, p6_ys, s7_ys, tr_len n,
    Found.Owf283.selS_val 1 _ _ ans]
  unfold yAns
  generalize beqL (f (tk n (dp (tr k).length (optL (RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB)))))) y = b
  cases b with
  | true => rfl
  | false => rfl

end Found.Owf325

#print axioms Found.Owf325.pk0
#print axioms Found.Owf325.pkS
#print axioms Found.Owf325.sEkS
#print axioms Found.Owf325.p0_ys
#print axioms Found.Owf325.p1_ys
#print axioms Found.Owf325.p2_ys
#print axioms Found.Owf325.p3_ys
#print axioms Found.Owf325.p4_ys
#print axioms Found.Owf325.p5_ys
#print axioms Found.Owf325.p6_ys
#print axioms Found.Owf325.s7_ys
#print axioms Found.Owf325.tup_ys
#print axioms Found.Owf325.tupY
#print axioms Found.Owf325.cf_pkY
#print axioms Found.Owf325.cf_ystep
#print axioms Found.Owf325.sel_bit
#print axioms Found.Owf325.ystep_val
