/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 337. found/Owf337 -- average-case hardness of the description threshold gives a
  one-way function in the sense of Owf290 (T332L, weak to strong, 20; Liu--Pass backward
  direction closed in RMN).

  FP q f (Owf330) is assembled from computed maps: the length 1^N, the block count
  n = nOf (Ld q) N (Owf336), the polynomials Ld q n and mlen q n (Owf220.cf_poly), take and drop,
  and the direct product (Owf335.cf_Fimg).  Its output length depends only on the input length
  and is at most 3N + 2 + N cl(N).  With Owf334.kt_strong this gives OWFr (FP q fLPd), and with
  Owf290.owf_iff_prg a generator.
    * dp_len_eq, fp_len_eq, fp_len_le;
    * cf_FP, comp_FP: Comp f with |f w| <= cl(|w|) gives Comp (FP q f);
    * kt_owf: KtAvgHard I Q q -> OWFr (FP q (fLPd I Q));
    * kt_prg: KtAvgHard I Q q -> a pseudorandom generator in RMN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf336

namespace Found.Owf337

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf13 (Fimg)
open Found.Owf18 (mlen)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf nOf_le)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU cf_poly)
open Found.Owf222 (cf_len cf_nil)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf330 (Ld FP ld_zero)
open Found.Owf331 (fimg_len tk_len_ge)
open Found.Owf335 (fIn IsFIn g0 g1 g2 cf_Fimg)
open Found.Owf336 (LdP cf_nOfU)

theorem dp_len_eq : forall (L : Nat) (x y : List Bool), x.length = y.length -> (dp L x).length = (dp L y).length
  | 0, x, y, h => by rw [Found.Owf302.dp0, Found.Owf302.dp0]; exact h
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by cases h
  | _ + 1, _ :: _, [], h => by cases h
  | L + 1, _ :: x, _ :: y, h => dp_len_eq L x y (Nat.succ.inj h)

theorem ld_le (q : PE) (N : Nat) : Ld q (nOf (Ld q) N) <= N :=
  nOf_le (Ld q) N (Nat.le_trans (Nat.le_of_eq (ld_zero q)) (Nat.zero_le N))

theorem fp_len_eq (q : PE) (f : List Bool -> List Bool) (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length)
    (x y : List Bool) (h : x.length = y.length) : (FP q f x).length = (FP q f y).length := by
  unfold FP
  rw [enc_len, enc_len, lenB_app, lenB_app, h]
  have hL := ld_le q y.length
  generalize nOf (Ld q) y.length = n at hL
  have tx : (tk (Ld q n) x).length = n * mlen q n := tk_len_ge _ x (by rw [h]; exact hL)
  have ty : (tk (Ld q n) y).length = n * mlen q n := tk_len_ge _ y hL
  rw [fimg_len f lf hf n (mlen q n) _ tx, fimg_len f lf hf n (mlen q n) _ ty, dp_len_eq (Ld q n) x y h]

theorem dp_le : forall (L : Nat) (x : List Bool), (dp L x).length <= x.length
  | 0, x => by rw [Found.Owf302.dp0]; exact Nat.le_refl _
  | _ + 1, [] => Nat.le_refl 0
  | L + 1, _ :: x => Nat.le_succ_of_le (dp_le L x)

def cP (cl : PE) : PE := .add (.add (.mul (.c 3) .x) (.c 2)) (.mul .x cl)

theorem m_le (q : PE) (n : Nat) : mlen q n <= Ld q n := Found.Owf332.m_le_ld q n

theorem fp_len_le (q : PE) (f : List Bool -> List Bool) (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length)
    (cl : PE) (hcl : forall n, lf n <= pe cl n) (x : List Bool) : (FP q f x).length <= pe (cP cl) x.length := by
  unfold FP
  rw [enc_len, lenB_app, tr_len]
  have hL := ld_le q x.length
  generalize nOf (Ld q) x.length = n at hL
  have tx : (tk (Ld q n) x).length = n * mlen q n := tk_len_ge _ x hL
  rw [fimg_len f lf hf n (mlen q n) _ tx]
  have h1 : mlen q n * lf n <= x.length * pe cl x.length :=
    Nat.mul_le_mul (Nat.le_trans (m_le q n) hL)
      (Nat.le_trans (hcl n) (pe_mono _ _ (Nat.le_trans (Found.Owf330.ld_ge q n) hL) cl))
  have h2 := dp_le (Ld q n) x
  show _ <= (3 * x.length + 2) + x.length * pe cl x.length
  generalize x.length * pe cl x.length = Y at h1
  generalize (dp (Ld q n) x).length = D at h2
  generalize mlen q n * lf n = F at h1
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h1 h2) _) (Nat.le_of_eq ?_)
  lib_nat

def MP (q : PE) : PE := .mul (.add q (.c 1)) .x

set_option maxHeartbeats 1000000 in
theorem cf_FP (q : PE) (f : List Bool -> List Bool) (hf : Comp f) (cl : PE)
    (hl : forall w, (f w).length <= pe cl w.length) : CompF (fun _ => True) (FP q f) := by
  let P : List Bool -> Prop := fun _ => True
  have cN : CompF P (fun w => tr w.length) := cf_len P
  have cn : CompF P (fun w => tr (nOf (Ld q) w.length)) :=
    cf_ext P _ _ (cf_comp P IsU (fun w => tr w.length) (fun z => tr (nOf (Ld q) z.length)) cN (cf_nOfU q)
      (fun w _ => Exists.intro _ rfl)) (fun w _ => by
        show tr (nOf (Ld q) w.length) = tr (nOf (Ld q) (tr w.length).length)
        rw [tr_len])
  have cpol : forall Q : PE, CompF P (fun w => tr (pe Q (nOf (Ld q) w.length))) := fun Q =>
    cf_ext P _ _ (cf_comp P IsU (fun w => tr (nOf (Ld q) w.length)) (fun z => tr (pe Q z.length)) cn (cf_poly Q)
      (fun w _ => Exists.intro _ rfl)) (fun w _ => by
        show tr (pe Q (nOf (Ld q) w.length)) = tr (pe Q (tr (nOf (Ld q) w.length)).length)
        rw [tr_len])
  have cL := cpol (LdP q)
  have cm := cpol (MP q)
  have cT := cf_tk2 P _ (fun w => w) cL (Found.Owf219.cf_id P) (fun w => pe (LdP q) (nOf (Ld q) w.length))
    (fun _ _ => rfl)
  have cD := cf_dp2 P _ (fun w => w) cL (Found.Owf219.cf_id P) (fun w => pe (LdP q) (nOf (Ld q) w.length))
    (fun _ _ => rfl)
  have cI : CompF P (fun w => fIn (nOf (Ld q) w.length) (pe (MP q) (nOf (Ld q) w.length))
      (tk (pe (LdP q) (nOf (Ld q) w.length)) w)) :=
    cf_cons2 P _ _ cn (cf_cons2 P _ _ cm (cf_cons2 P _ _ cT (cf_nil P)))
  have cF := cf_comp P IsFIn _ (fun z => Fimg (Found.Owf272.pk 0 z).length f (Found.Owf272.pk 1 z).length
    (Found.Owf272.pk 2 z)) cI (cf_Fimg f hf cl hl) (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cF' : CompF P (fun w => Fimg (nOf (Ld q) w.length) f (mlen q (nOf (Ld q) w.length))
      (tk (Ld q (nOf (Ld q) w.length)) w)) :=
    cf_ext P _ _ cF (fun w _ => by
      rw [g0, g1, g2, tr_len, tr_len]
      try rfl)
  have cR := cf_cons2 P _ _ cN (cf_app2 P _ _ cF' cD)
  exact cf_ext P _ _ cR (fun _ _ => rfl)

theorem comp_FP (q : PE) (f : List Bool -> List Bool) (hf : Comp f) (cl : PE)
    (hl : forall w, (f w).length <= pe cl w.length) : Comp (FP q f) :=
  Found.Owf307.comp_of_cf _ (cf_FP q f hf cl hl)

section
variable (I : List Ins) (Q : PE)

theorem kt_owf (q : PE) (hK : Found.Owf317.KtAvgHard I Q q) : Found.Owf290.OWFr (FP q (Found.Owf334.fLPd I Q)) := by
  let cc := Found.Owf333.ccP (Found.Owf321.cLP Q)
  have hc := Found.Owf334.comp_fLPd I Q
  have hl : forall u, (Found.Owf334.fLPd I Q u).length = pe cc u.length := Found.Owf334.len_fLPd I Q
  refine And.intro (comp_FP q _ hc cc (fun w => Nat.le_of_eq (hl w))) (And.intro ?_ (Found.Owf334.kt_strong I Q q hK))
  refine Exists.intro (fun N => (FP q (Found.Owf334.fLPd I Q) (tr N)).length) (Exists.intro (cP cc) (And.intro ?_ ?_))
  · intro n x hx
    exact fp_len_eq q _ (pe cc) hl x (tr n) (hx.trans (tr_len n).symm)
  · intro n
    have := fp_len_le q _ (pe cc) hl cc (fun _ => Nat.le_refl _) (tr n)
    rw [tr_len] at this
    exact this

theorem kt_prg (q : PE) (hK : Found.Owf317.KtAvgHard I Q q) :
    Exists fun G => Found.Owf9.PRGa Found.Owf155.RMN Found.Owf212.encN G :=
  (Found.Owf290.owf_iff_prg).mp (Exists.intro _ (kt_owf I Q q hK))

end

end Found.Owf337

#print axioms Found.Owf337.dp_len_eq
#print axioms Found.Owf337.ld_le
#print axioms Found.Owf337.fp_len_eq
#print axioms Found.Owf337.dp_le
#print axioms Found.Owf337.m_le
#print axioms Found.Owf337.fp_len_le
#print axioms Found.Owf337.cf_FP
#print axioms Found.Owf337.comp_FP
#print axioms Found.Owf337.kt_owf
#print axioms Found.Owf337.kt_prg
