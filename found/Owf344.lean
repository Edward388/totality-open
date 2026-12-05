/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 344. found/Owf344 -- average-case hardness with polynomial advice gives a one-way
  function and a generator in RMN (T332, the corrected backward direction of Liu--Pass).

  The chain of Owf321, Owf334 and Owf337 with Owf343.lp_backwardB in place of
  Owf317.lp_backward: the padded candidate is weakly one-way, Yao's amplification and the padding
  to every length make FP q fLPd strongly one-way, it is computed with regular output length,
  and Owf290.owf_iff_prg gives a generator.
    * weak_pad_lpB, kt_strongB, kt_owfB, kt_prgB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf343

namespace Found.Owf344

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf18 (WeakOWa)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf298 (fAll)
open Found.Owf300 (spl)
open Found.Owf301 (Rdec)
open Found.Owf318 (padF)
open Found.Owf321 (cLP fall_len)
open Found.Owf330 (FP)
open Found.Owf343 (KtAvgHardB lp_backwardB)

section
variable (I : List Ins) (Q : PE)

theorem weak_pad_lpB (q : PE) (hK : KtAvgHardB I Q q) :
    WeakOWa RMN encN (padF (cLP Q) (fAll (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2))) q :=
  Found.Owf320.weak_padF (cLP Q) _ (fall_len I Q _ _) q (lp_backwardB I Q q hK)

theorem kt_strongB (q : PE) (hK : KtAvgHardB I Q q) :
    StrongOWa RMN encN (FP q (Found.Owf334.fLPd I Q)) := by
  have hc := Found.Owf334.comp_fLPd I Q
  have hl : forall u, (Found.Owf334.fLPd I Q u).length = pe (Found.Owf333.ccP (cLP Q)) u.length :=
    Found.Owf334.len_fLPd I Q
  have hw := weak_pad_lpB I Q q hK
  have hs := Found.Owf328.yaoN RMN encN (Found.Owf334.fLPd I Q) q (pe (Found.Owf333.ccP (cLP Q))) hl hw
    (Found.Owf329.yao_law_rmn (Found.Owf334.fLPd I Q) hc (Found.Owf333.ccP (cLP Q))
      (fun w => Nat.le_of_eq (hl w)) q)
  exact Found.Owf330.strong_fp RMN encN (Found.Owf334.fLPd I Q) q hs
    (Found.Owf332.dp_law_rmn (Found.Owf334.fLPd I Q) hc (pe (Found.Owf333.ccP (cLP Q))) hl
      (Found.Owf333.ccP (cLP Q)) (fun _ => Nat.le_refl _) q)

theorem kt_owfB (q : PE) (hK : KtAvgHardB I Q q) : Found.Owf290.OWFr (FP q (Found.Owf334.fLPd I Q)) := by
  let cc := Found.Owf333.ccP (cLP Q)
  have hc := Found.Owf334.comp_fLPd I Q
  have hl : forall u, (Found.Owf334.fLPd I Q u).length = pe cc u.length := Found.Owf334.len_fLPd I Q
  refine And.intro (Found.Owf337.comp_FP q _ hc cc (fun w => Nat.le_of_eq (hl w)))
    (And.intro ?_ (kt_strongB I Q q hK))
  refine Exists.intro (fun N => (FP q (Found.Owf334.fLPd I Q) (tr N)).length)
    (Exists.intro (Found.Owf337.cP cc) (And.intro ?_ ?_))
  · intro n x hx
    exact Found.Owf337.fp_len_eq q _ (pe cc) hl x (tr n) (hx.trans (Found.Owf147.tr_len n).symm)
  · intro n
    have := Found.Owf337.fp_len_le q _ (pe cc) hl cc (fun _ => Nat.le_refl _) (tr n)
    rw [Found.Owf147.tr_len] at this
    exact this

theorem kt_prgB (q : PE) (hK : KtAvgHardB I Q q) :
    Exists fun G => Found.Owf9.PRGa RMN encN G :=
  (Found.Owf290.owf_iff_prg).mp (Exists.intro _ (kt_owfB I Q q hK))

end

end Found.Owf344

#print axioms Found.Owf344.weak_pad_lpB
#print axioms Found.Owf344.kt_strongB
#print axioms Found.Owf344.kt_owfB
#print axioms Found.Owf344.kt_prgB
