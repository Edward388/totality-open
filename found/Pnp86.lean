/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece (T330 file series) 86. found/Pnp86 -- search-to-decision on the register
  machine, and one-way functions give NP not inside P there (closes open lemma O5rm).

  The bound of the inverter (Pnp85 invB) is a polynomial expression in |x| (Pnp3 PE, with
  pe_comp for the decider's bound). Proved:
    * callBE_eq, invBE_eq: the bounds as PE values;
    * search_rm: if L_f (Pnp76) is decided in polynomial time and f is computed in polynomial
      time, the inverter invP inverts f on every input within pe (invBE ..) |x| steps
      (Owf4.SearchRM);
    * s2drm: Owf4.S2DRM holds (O5rm);
    * owf_p_ne_np: for every register-machine one-way function f (Owf4.OneWayRM),
      NP_RM is not inside P_RM -- the hypothesis S2DRM of Owf4.owf_p_ne_np_rm is removed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp85

namespace Found.Pnp86

open Found.Pnp3 (PE pe pe_comp comp)
open Found.Pnp20 (Ins Cfg run)
open Found.Pnp59 (inpR)
open Found.Pnp76 (Lf lf_inNP)
open Found.Pnp80 (nB)
open Found.Pnp81 (callB)
open Found.Pnp84 (It)
open Found.Pnp85 (invP invB inv_run run_stay)
open Found.Owf1 (beqL)
open Found.Owf2 (beqL_refl beqL_eq)
open Found.Owf4 (DecRM CompRM InPrm InNPrm SearchRM S2DRM OneWayRM resRM invOK owf_p_ne_np_rm)

def BnE (s : PE) : PE := .add (.add (.add (.add s s) s) s) (.c 4)

def B2 (eF : PE) : PE := BnE (.add (.add .x eF) (.add .x eF))

def callBE (D : List Ins) (eD eF : PE) : PE :=
  .add (.add (.add (.add (.mul (.c 8) (B2 eF)) (.c 0)) (comp eD (B2 eF))) (.c 3))
    (.mul (.c (nB D)) (.add (.add (B2 eF) (comp eD (B2 eF))) (.c 1)))

def invBE (D : List Ins) (eD eF : PE) : PE :=
  .add (.add (.add (.add (.mul (.c 3) eF) (.c 1)) (.mul (.add .x (.c 1)) (.add (callBE D eD eF) (.c 3))))
    (.mul (.add .x (.c 1)) (.add (.add (.add (.add (.mul (.c 3) .x) (.c 1)) (callBE D eD eF))
      (.add (.mul (.c 3) .x) (.c 1))) (.add (callBE D eD eF) (.c 8)))))
    (.add (.mul (.c 3) .x) (.c 1))

theorem callBE_eq (D : List Ins) (eD eF : PE) (n : Nat) :
    pe (callBE D eD eF) n = callB D eD (n + pe eF n) := by
  show 8 * pe (B2 eF) n + 0 + pe (comp eD (B2 eF)) n + 3 + nB D * (pe (B2 eF) n + pe (comp eD (B2 eF)) n + 1) = _
  rw [pe_comp]
  rfl

theorem invBE_eq (D : List Ins) (eD eF : PE) (n : Nat) :
    pe (invBE D eD eF) n = invB D eD n (pe eF n) := by
  show (3 * pe eF n + 1) + (n + 1) * (pe (callBE D eD eF) n + 3) +
    (n + 1) * ((3 * n + 1) + pe (callBE D eD eF) n + (3 * n + 1) + (pe (callBE D eD eF) n + 8)) + (3 * n + 1) = _
  rw [callBE_eq]
  rfl

theorem search_rm (F : List Ins) (eF : PE) (f : List Bool -> List Bool) (hF : CompRM F eF f)
    (D : List Ins) (eD : PE) (hD : DecRM D eD (Lf f)) : SearchRM f := by
  refine Exists.intro (invP D) (Exists.intro (invBE D eD eF) (fun x => ?_))
  cases inv_run D eD F eF f hD hF x with
  | intro N hN =>
  cases hN with
  | intro y hy =>
  cases hy with
  | intro p' hp =>
  have hle : N <= pe (invBE D eD eF) x.length := by rw [invBE_eq]; exact hp.1
  have st := run_stay (invP D) N _ hle _ y hp.2.1
  show invOK f x (Found.Owf4.selOL (Nat.beq (run (invP D) (pe (invBE D eD eF) x.length) (Cfg.mk 0 (inpR (f x)))).pc
    (invP D).length) (some ((run (invP D) (pe (invBE D eD eF) x.length) (Cfg.mk 0 (inpR (f x)))).regs 16)) none) = true
  rw [st.1, Found.Pnp20.beq_refl', st.2 16, hp.2.2.1]
  show beqL (f p') (f x) = true
  rw [beqL_eq _ _ hp.2.2.2]
  exact beqL_refl _

/-- Search-to-decision on the register machine (open lemma O5rm). -/
theorem s2drm : S2DRM :=
  fun hnp f hc =>
    match hc with
    | Exists.intro F (Exists.intro eF hF) =>
      match hnp (Lf f) (lf_inNP F eF f hF) with
      | Exists.intro D (Exists.intro eD hD) => search_rm F eF f hF D eD hD

/-- A register-machine one-way function gives NP_RM not inside P_RM. -/
theorem owf_p_ne_np (f : List Bool -> List Bool) (ho : OneWayRM f) :
    (forall L, InNPrm L -> InPrm L) -> False :=
  owf_p_ne_np_rm s2drm f ho

end Found.Pnp86

#print axioms Found.Pnp86.callBE_eq
#print axioms Found.Pnp86.invBE_eq
#print axioms Found.Pnp86.search_rm
#print axioms Found.Pnp86.s2drm
#print axioms Found.Pnp86.owf_p_ne_np
