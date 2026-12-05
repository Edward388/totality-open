/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 338. found/Owf338 -- the decoder law holds in RMN, so the forward direction of
  Liu--Pass needs no law premise (T332L, 21).

  For a computed G with |G s| = |s| + 1, the map s |-> Gk G (pe L |s|) s is computed
  (Owf230.cf_Gk on <1^(pe L |s|), s>), so an RMN program U prints it from the description d = s
  within a polynomial budget pe b |s| (Owf310.comp_run): UnivLawL RMN U (pe b) 0 G L.  With
  Owf291.owf_kt_hard this removes the decoder premise.
    * univ_law: Comp G, stretch -> exists U b, UnivLawL RMN U (pe b) 0 G L;
    * owf_kt_hard0: a strongly one-way f with regular output length gives, for every L with
      n + 2 <= pe L n for large n, a decoder U and a polynomial t such that no RMN program halting
      within a polynomial budget decides "KtD U (t n) n u" on all u of length pe L n for all
      large n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf337

namespace Found.Owf338

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf3 (acc)
open Found.Owf5 (KtD)
open Found.Owf9 (Gk)
open Found.Owf11 (UnivLawL)
open Found.Owf27 (StrongOWa)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf219 (CompF cf_comp cf_ext fE_enc sE_enc)
open Found.Owf220 (IsU cf_poly)
open Found.Owf222 (cf_len cf_wrap)
open Found.Owf274 (cf_cons2)

theorem cf_GkL (G : List Bool -> List Bool) (hG : Comp G) (h1 : forall s : List Bool, (G s).length = s.length + 1)
    (L : PE) : CompF (fun _ => True) (fun s => Gk G (pe L s.length) s) := by
  let P : List Bool -> Prop := fun _ => True
  have cK : CompF P (fun s => tr (pe L s.length)) :=
    cf_ext P _ _ (cf_comp P IsU (fun s => tr s.length) (fun z => tr (pe L z.length)) (cf_len P)
      (cf_poly L) (fun s _ => Exists.intro _ rfl)) (fun s _ => by
        show tr (pe L s.length) = tr (pe L (tr s.length).length)
        rw [tr_len])
  have cI : CompF P (fun s => enc (tr (pe L s.length)) (enc s [])) :=
    cf_cons2 P _ _ cK (cf_wrap P)
  have cG := cf_comp P Found.Owf230.IsJS _ (fun z => Gk G (Found.Owf219.fE z).length (Found.Owf221.sndF z)) cI
    (Found.Owf230.cf_Gk G hG h1) (fun s _ => Exists.intro _ (Exists.intro _ rfl))
  exact cf_ext P _ _ cG (fun s _ => by
    show Gk G (pe L s.length) s = Gk G (Found.Owf219.fE (enc (tr (pe L s.length)) (enc s []))).length
      (Found.Owf219.fE (Found.Owf219.sE (enc (tr (pe L s.length)) (enc s []))))
    rw [fE_enc, sE_enc, fE_enc, tr_len])

theorem univ_law (G : List Bool -> List Bool) (hG : Comp G) (h1 : forall s : List Bool, (G s).length = s.length + 1)
    (L : PE) : Exists fun U : RMN.Prog => Exists fun b : PE => UnivLawL RMN U (fun n => pe b n) 0 G L := by
  have ⟨U, b, hU⟩ := Found.Owf310.comp_run _ (Found.Owf307.comp_of_cf _ (cf_GkL G hG h1 L))
  exact Exists.intro U (Exists.intro b (fun s => Exists.intro s (And.intro rfl (hU s))))

theorem owf_kt_hard0 (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (L : PE) (n1 : Nat) (hL : forall n, n1 <= n -> n + 0 + 2 <= pe L n) :
    Exists fun U : RMN.Prog => Exists fun tb : PE => forall (A : RMN.Prog) (b : PE) (n0 : Nat),
      Not (forall n, n0 <= n -> forall u, u.length = pe L n ->
        (Exists fun z => RMN.run A (pe b n) u = some z) /\
        (acc RMN A (pe b n) u = true <-> KtD RMN U (pe tb n) n u)) := by
  have hp := Found.Owf285.owf_prg f hf Lf hlf cf hLf hw
  have hG := Found.Owf284.comp_Gpad f hf Lf hlf cf hLf
  have ⟨U, tb, hu⟩ := univ_law (Found.Owf267.Gpad f) hG hp.stretch L
  exact Exists.intro U (Exists.intro tb (fun A b n0 hA =>
    Found.Owf291.owf_kt_hard f hf Lf hlf cf hLf hw L U (fun n => pe tb n) 0 hu n1 hL A b n0 hA))

end Found.Owf338

#print axioms Found.Owf338.cf_GkL
#print axioms Found.Owf338.univ_law
#print axioms Found.Owf338.owf_kt_hard0
