/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 334. found/Owf334 -- average-case hardness of the description threshold gives a
  strongly one-way function in RMN (T332L, weak to strong, 17; the Liu--Pass backward direction
  with Yao's amplification).

  For the padded Liu--Pass candidate f = padF (cLP Q) fAll (Owf321): f is computed (Owf307,
  Owf333), its output length is 2 pe (cLP Q) n + 2 on inputs of length n (Owf318), and it is
  weakly one-way under KtAvgHard (Owf321).  Yao's amplification in RMN (Owf328.yaoN with
  Owf329.yao_law_rmn) makes its direct product strongly hard, and the padding to every length
  (Owf330.strong_fp with Owf332.dp_law_rmn) gives a strongly one-way function FP q f.
    * fLPd, comp_fLPd, len_fLPd;
    * kt_strong: KtAvgHard I Q q -> StrongOWa RMN encN (FP q fLPd).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf333

namespace Found.Owf334

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf298 (fAll)
open Found.Owf300 (spl)
open Found.Owf301 (Rdec)
open Found.Owf318 (padF len_padF)
open Found.Owf321 (cLP fall_len)
open Found.Owf330 (FP)

section
variable (I : List Ins) (Q : PE)

/-- The padded Liu--Pass candidate. -/
def fLPd : List Bool -> List Bool :=
  padF (cLP Q) (fAll (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2))

theorem hb_lp (w : List Bool) :
    (fAll (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2) w).length <= pe (cLP Q) w.length :=
  fall_len I Q _ _ w

theorem comp_fLPd : Comp (fLPd I Q) :=
  Found.Owf333.comp_padF (cLP Q) _ (Found.Owf307.comp_fAll I Q) (hb_lp I Q)

theorem len_fLPd (u : List Bool) :
    (fLPd I Q u).length = pe (Found.Owf333.ccP (cLP Q)) u.length :=
  len_padF (cLP Q) _ (hb_lp I Q) u

theorem kt_strong (q : PE) (hK : Found.Owf317.KtAvgHard I Q q) :
    StrongOWa RMN encN (FP q (fLPd I Q)) := by
  have hc := comp_fLPd I Q
  have hl : forall u, (fLPd I Q u).length = pe (Found.Owf333.ccP (cLP Q)) u.length := len_fLPd I Q
  have hw := Found.Owf321.weak_pad_lp I Q q hK
  have hs := Found.Owf328.yaoN RMN encN (fLPd I Q) q (pe (Found.Owf333.ccP (cLP Q))) hl hw
    (Found.Owf329.yao_law_rmn (fLPd I Q) hc (Found.Owf333.ccP (cLP Q))
      (fun w => Nat.le_of_eq (hl w)) q)
  exact Found.Owf330.strong_fp RMN encN (fLPd I Q) q hs
    (Found.Owf332.dp_law_rmn (fLPd I Q) hc (pe (Found.Owf333.ccP (cLP Q))) hl
      (Found.Owf333.ccP (cLP Q)) (fun _ => Nat.le_refl _) q)

end

end Found.Owf334

#print axioms Found.Owf334.hb_lp
#print axioms Found.Owf334.comp_fLPd
#print axioms Found.Owf334.len_fLPd
#print axioms Found.Owf334.kt_strong
