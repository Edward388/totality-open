/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 447. found/Owf447 -- the RMN chain meets P differs from NP on the register machine.

  A one-way function in the sense of Owf290.OWFr (computed by a staged program, regular
  polynomial output length, strongly one-way against advice-taking staged inverters) is one-way
  in the sense of Owf4.OneWayRM: it is computed by one register program (Owf446.comp_rm'), and an
  inverter I for OneWayRM becomes the staged inverter (strip the advice, then I), which by the
  advice bound of Owf125.strip_run and fuel monotonicity (Owf444.res_mono) succeeds wherever I
  does.  With the search-to-decision theorem Pnp86 this gives, with no assumptions besides the
  hypothesis named:
    * owfr_rm: OWFr f -> OneWayRM f;
    * owf_p_ne_np_rmn: a one-way function gives that NP_RM is not inside P_RM;
    * kt_p_ne_np: average-case hardness KtAvgHardB I Q q gives the same (Owf443);
    * prg_p_ne_np: a pseudorandom generator in RMN gives the same (Owf290).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf446
import found.Owf443
import found.Pnp86

namespace Found.Owf447

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp20 (Ins move)
open Found.Owf1 (count)
open Found.Owf4 (resRM OneWayRM succRM invOK InPrm InNPrm)
open Found.Owf125 (frun unS stripP strip_run)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf290 (OWFr)
open Found.Owf343 (KtAvgHardB)

theorem count_mono_in (f g : List Bool -> Bool) : forall A : List (List Bool),
    (forall u, InL u A -> f u = true -> g u = true) -> count f A <= count g A := by
  intro A
  induction A with
  | nil => intro _; exact Nat.le_refl 0
  | cons x xs ih =>
    intro h
    show count f xs + _ <= count g xs + _
    apply Nat.add_le_add (ih (fun u hu => h u (Or.inr hu)))
    cases hfx : f x with
    | false => exact Nat.zero_le _
    | true => rw [h x (Or.inl rfl) hfx]; exact Nat.le_refl _

def invA (I : List Ins) : RMN.Prog := (unS, [move 13 16, I])

def eInv (e cg : PE) : PE := .add e (.add (.mul (.c 7) cg) (.c 3))

theorem owfr_rm (f : List Bool -> List Bool) (h : OWFr f) : OneWayRM f := by
  have ⟨hc, ⟨Lf, cg, hlf, hLf⟩, hw⟩ := h
  refine OneWayRM.mk (Found.Owf446.comp_rm' f hc) ?_
  intro I e
  have ⟨n0, hn⟩ := hw (invA I) (eInv e cg)
  refine Exists.intro n0 (fun n hn0 => ?_)
  have hb := hn n hn0 []
  have hcnt : succRM f I e n <=
      count (fun x => Found.Owf1.invOut f x (RMN.run (invA I) (pe (eInv e cg) n) (encN [] (f x)))) (allBits n) := by
    refine count_mono_in _ _ (allBits n) (fun x hx hs => ?_)
    cases hres : resRM I (pe e n) (f x) with
    | none =>
      have hs' : invOK f x (resRM I (pe e n) (f x)) = true := hs
      rw [hres] at hs'; cases hs'
    | some y =>
      have hs' : invOK f x (resRM I (pe e n) (f x)) = true := hs
      rw [hres] at hs'
      have hl : (f x).length <= pe cg n := by rw [hlf n x (allBits_len n x hx)]; exact hLf n
      have ht : 7 * (f x).length + 3 <= pe (eInv e cg) n :=
        Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hl) 3) (Nat.le_add_left _ _)
      have hrun : RMN.run (invA I) (pe (eInv e cg) n) (encN [] (f x)) = some y := by
        show frun (stripP ++ [I]) (pe (eInv e cg) n) (Found.Pnp4.enc (f x) []) = some y
        rw [strip_run [I] _ (f x) [] ht]
        show Found.Owf124.pick (resRM I (pe (eInv e cg) n) (f x)) (frun [] (pe (eInv e cg) n)) none = some y
        rw [Found.Owf444.res_mono I (pe e n) (pe (eInv e cg) n) (f x) y hres (Nat.le_add_right _ _)]
        rfl
      show Found.Owf1.invOut f x (RMN.run (invA I) (pe (eInv e cg) n) (encN [] (f x))) = true
      rw [hrun]
      exact hs'
  exact Nat.le_trans (Nat.mul_le_mul_right _ hcnt)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right (pe e n) _) 2)) hb)

theorem owf_p_ne_np_rmn (h : Exists fun f => OWFr f) : (forall L, InNPrm L -> InPrm L) -> False :=
  match h with
  | Exists.intro f hf => Found.Pnp86.owf_p_ne_np f (owfr_rm f hf)

theorem kt_p_ne_np (I : List Ins) (Q q : PE) (hK : KtAvgHardB I Q q) : (forall L, InNPrm L -> InPrm L) -> False :=
  owf_p_ne_np_rmn (Found.Owf443.owf_iff_kt.2 (Exists.intro I (Exists.intro Q (Exists.intro q hK))))

theorem prg_p_ne_np (G : List Bool -> List Bool) (hp : Found.Owf9.PRGa RMN encN G) :
    (forall L, InNPrm L -> InPrm L) -> False :=
  owf_p_ne_np_rmn (Found.Owf290.owf_iff_prg.2 (Exists.intro G hp))

end Found.Owf447

#print axioms Found.Owf447.count_mono_in
#print axioms Found.Owf447.owfr_rm
#print axioms Found.Owf447.owf_p_ne_np_rmn
#print axioms Found.Owf447.kt_p_ne_np
#print axioms Found.Owf447.prg_p_ne_np
