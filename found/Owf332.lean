/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 332. found/Owf332 -- the direct-product law holds in RMN (T332L, weak to strong, 15).

  Given an inverter A for FP (Owf330) with budget pe eA N, the direct-product inverter B reads
  on Fimg u its advice <1^N, w, 1^L, aA> (L = Ld n, N = L + |w|, aA = advA cut to pe eA N + 1
  bits), builds FP (u ++ w) = <1^N, Fimg u ++ w> (Owf331.fp_app), runs A with budget pe eA N
  (Owf311.cf_runS) and answers the first L bits.  B is a computed map turned into an RMN program
  (Owf310.comp_runP); since N < Ld (n + 1) (Owf48.nOf_max) its budget is a polynomial in n.
  When A inverts FP on u ++ w, the answer of B passes the direct-product test (Owf331.fp_inv).
    * bIn, IsBIn, bOut, cf_bOut: the program as a computed map;
    * m_le_ld, n_lt, the polynomials;
    * dp_law_rmn: DPLaw RMN encN f q for computed f with |f u| = lf |u| <= pe cl |u|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf331

namespace Found.Owf332

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL invOut)
open Found.Owf2 (beqL_refl beqL_eq)
open Found.Owf13 (Fimg)
open Found.Owf18 (mlen succS)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf nOf_max)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf219 (CompF cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2)
open Found.Owf276 (tup_enc)
open Found.Owf325 (pk0 pkS)
open Found.Owf326 (tk_le_n)
open Found.Owf330 (Ld FP DPLaw ld_ge)
open Found.Owf331 (fp_app fp_inv fimg_len)

def bIn (y0 : List Bool) (N : Nat) (w : List Bool) (L : Nat) (aA : List Bool) : List Bool :=
  enc y0 (enc (tr N) (enc w (enc (tr L) (enc aA []))))

def IsBIn (cl eA : PE) (z : List Bool) : Prop :=
  Exists fun y0 => Exists fun N => Exists fun w => Exists fun L => Exists fun aA =>
    z = bIn y0 N w L aA /\ w.length <= N /\ y0.length <= N * pe cl N /\ aA.length <= pe eA N + 1

section
variable (y0 : List Bool) (N : Nat) (w : List Bool) (L : Nat) (aA : List Bool)
theorem b0 : pk 0 (bIn y0 N w L aA) = y0 := pk0 _ _
theorem b1 : pk 1 (bIn y0 N w L aA) = tr N := by
  unfold bIn
  rw [pkS, pk0]
theorem b2 : pk 2 (bIn y0 N w L aA) = w := by
  unfold bIn
  rw [pkS, pkS, pk0]
theorem b3 : pk 3 (bIn y0 N w L aA) = tr L := by
  unfold bIn
  rw [pkS, pkS, pkS, pk0]
theorem b4 : pk 4 (bIn y0 N w L aA) = aA := by
  unfold bIn
  rw [pkS, pkS, pkS, pkS, pk0]
theorem tup_bIn : IsTupF 5 (bIn y0 N w L aA) :=
  tup_enc 4 _ _ (tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))))
end

theorem cf_pkB (cl eA : PE) (k d : Nat) (hkd : (k + 1) + d = 5) : CompF (IsBIn cl eA) (pk k) :=
  cf_mono (IsTupF (k + 1)) (IsBIn cl eA) (pk k) (cf_proj k) (fun z h => by
    have ⟨y0, N, w, L, aA, hz, _⟩ := h
    have h5 := tup_bIn y0 N w L aA
    rw [<- hz, <- hkd] at h5
    exact Found.Owf227.tup_down d (k + 1) z h5)

/-- The bound on the inner input, in N. -/
def cB (cl eA : PE) : PE :=
  .add (.add (.mul (.c 2) (.add (.add (.add (.mul (.c 2) .x) (.c 2)) (.mul .x cl)) .x)) (.c 2)) (.add eA (.c 1))

def bOut (A : RMN.Prog) (eA : PE) (z : List Bool) : List Bool :=
  tk (pk 3 z).length (optL (RMN.run A (pe eA (pk 1 z).length) (enc (enc (pk 1 z) (pk 0 z ++ pk 2 z)) (pk 4 z))))

theorem inner_le (N Y W A K E : Nat) (hW : W <= N) (hY : Y <= N * K) (hA : A <= E + 1) :
    (N + N + 2 + (Y + W)) + (N + N + 2 + (Y + W)) + 2 + A <= 2 * (2 * N + 2 + N * K + N) + 2 + (E + 1) := by
  have h1 : N + N + 2 + (Y + W) <= 2 * N + 2 + N * K + N := by
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hY hW) _) (Nat.le_of_eq ?_)
    generalize N * K = X
    lib_nat
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) hA) (Nat.le_of_eq ?_)
  generalize 2 * N + 2 + N * K + N = X
  lib_nat

theorem cf_bOut (A : RMN.Prog) (cl eA : PE) : CompF (IsBIn cl eA) (bOut A eA) := by
  let P := IsBIn cl eA
  have c0 := cf_pkB cl eA 0 4 rfl
  have c1 := cf_pkB cl eA 1 3 rfl
  have c2 := cf_pkB cl eA 2 2 rfl
  have c3 := cf_pkB cl eA 3 1 rfl
  have c4 := cf_pkB cl eA 4 0 rfl
  have cU : CompF P (fun z => enc (enc (pk 1 z) (pk 0 z ++ pk 2 z)) (pk 4 z)) :=
    cf_cons2 P _ _ (cf_cons2 P _ _ c1 (cf_app2 P _ _ c0 c2)) c4
  have cR0 := Found.Owf311.cf_runS (A.1 :: A.2) eA (cB cl eA) P (pk 1)
    (fun z => enc (enc (pk 1 z) (pk 0 z ++ pk 2 z)) (pk 4 z)) c1 cU (fun z => (pk 1 z).length)
    (fun z h => by
      have ⟨y0, N, w, L, aA, hz, _⟩ := h
      rw [hz, b1, tr_len])
    (fun z h => by
      have ⟨y0, N, w, L, aA, hz, hw, hy, ha⟩ := h
      rw [hz, b0, b1, b2, b4, tr_len]
      show (enc (enc (tr N) (y0 ++ w)) aA).length <= 2 * (2 * N + 2 + N * pe cl N + N) + 2 + (pe eA N + 1)
      rw [enc_len, enc_len, lenB_app, tr_len]
      exact inner_le N y0.length w.length aA.length (pe cl N) (pe eA N) hw hy ha)
  have cR : CompF P (fun z => optL (RMN.run A (pe eA (pk 1 z).length) (enc (enc (pk 1 z) (pk 0 z ++ pk 2 z)) (pk 4 z)))) :=
    cf_ext P _ _ cR0 (fun _ _ => rfl)
  exact cf_tk2 P (pk 3) _ c3 cR (fun z => (pk 3 z).length) (fun z h => by
    have ⟨y0, N, w, L, aA, hz, _⟩ := h
    rw [hz, b3, tr_len])

theorem m_le_ld (q : PE) : forall n, mlen q n <= Ld q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show mlen q (n + 1) <= (n + 1) * mlen q (n + 1)
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le n)))

/-- Ld (n + 1) as a polynomial in n. -/
def LdS (q : PE) : PE := .mul (.add .x (.c 1)) (.mul (.add (comp q (.add .x (.c 1))) (.c 1)) (.add .x (.c 1)))

theorem ldS_val (q : PE) (n : Nat) : pe (LdS q) n = Ld q (n + 1) := by
  show (n + 1) * ((pe (comp q (.add .x (.c 1))) n + 1) * (n + 1)) = (n + 1) * ((pe q (n + 1) + 1) * (n + 1))
  rw [pe_comp]
  rfl

/-- The length of B's input, in N. -/
def zB (cl eA : PE) : PE :=
  .add (.add (.mul (.c 2) (.mul .x cl)) (.c 2)) (.add (.add (.mul (.c 2) .x) (.c 2))
    (.add (.add (.mul (.c 2) .x) (.c 2)) (.add (.add (.mul (.c 2) .x) (.c 2))
      (.add (.mul (.c 2) (.add eA (.c 1))) (.c 4)))))

theorem zB_le (N Y W L A K E : Nat) (hY : Y <= N * K) (hW : W <= N) (hL : L <= N) (hA : A <= E + 1) :
    Y + Y + 2 + (N + N + 2 + (W + W + 2 + (L + L + 2 + (A + A + 2 + 0)))) <=
      (2 * (N * K) + 2) + ((2 * N + 2) + ((2 * N + 2) + ((2 * N + 2) + (2 * (E + 1) + 4)))) := by
  have e1 : forall a : Nat, a + a = 2 * a := fun a => (Nat.two_mul a).symm
  rw [e1 Y, e1 N, e1 W, e1 L, e1 A, Nat.add_zero]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hY) 2) (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hW) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL) 2)
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA) 2) (Nat.le_add_right _ 2)))) _)

set_option maxHeartbeats 1000000 in
theorem dp_law_rmn (f : List Bool -> List Bool) (_hf : Comp f) (lf : Nat -> Nat)
    (hlf : forall u, (f u).length = lf u.length) (cl : PE) (hcl : forall n, lf n <= pe cl n) (q : PE) :
    DPLaw RMN encN f q := by
  intro A eA
  have ⟨D, b, hD⟩ := Found.Owf310.comp_runP (IsBIn cl eA) (bOut A eA) (cf_bOut A cl eA)
  let e : PE := .add (comp b (comp (zB cl eA) (LdS q))) (comp eA (LdS q))
  have hN : forall n r, nOf (Ld q) (Ld q n + r) = n -> Ld q n + r <= pe (LdS q) n := fun n r h => by
    rw [ldS_val]
    have := nOf_max (Ld q) (ld_ge q) (Ld q n + r)
    rw [h] at this
    exact Nat.le_of_lt this
  refine Exists.intro D (Exists.intro e (And.intro ?_ ?_))
  · intro n r h
    show pe eA (Ld q n + r) <= pe (comp b (comp (zB cl eA) (LdS q))) n + pe (comp eA (LdS q)) n
    rw [pe_comp (LdS q) n eA]
    exact Nat.le_trans (pe_mono _ _ (hN n r h) eA) (Nat.le_add_left _ _)
  · intro n advA w hn
    let N := Ld q n + w.length
    let aA := Found.Owf141.tk (pe eA N + 1) advA
    refine Exists.intro (enc (tr N) (enc w (enc (tr (Ld q n)) (enc aA [])))) (fun u hu hA => ?_)
    have hm : (Fimg n f (mlen q n) u).length = mlen q n * lf n :=
      fimg_len f lf hlf n (mlen q n) u hu
    have hnN : n <= N := Nat.le_trans (ld_ge q n) (Nat.le_add_right _ _)
    have hy : (Fimg n f (mlen q n) u).length <= N * pe cl N := by
      rw [hm]
      exact Nat.mul_le_mul (Nat.le_trans (m_le_ld q n) (Nat.le_add_right _ _))
        (Nat.le_trans (hcl n) (pe_mono _ _ hnN cl))
    have haA : aA.length <= pe eA N + 1 := by
      show (Found.Owf141.tk (pe eA N + 1) advA).length <= pe eA N + 1
      rw [Found.Owf158.tk_eq]
      exact tk_le_n _ _
    have hz : IsBIn cl eA (bIn (Fimg n f (mlen q n) u) N w (Ld q n) aA) :=
      Exists.intro _ (Exists.intro N (Exists.intro w (Exists.intro _ (Exists.intro aA
        (And.intro rfl (And.intro (Nat.le_add_left _ _) (And.intro hy haA)))))))
    have hlen : (bIn (Fimg n f (mlen q n) u) N w (Ld q n) aA).length <= pe (zB cl eA) N := by
      unfold bIn
      rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len]
      exact zB_le N _ w.length (Ld q n) aA.length (pe cl N) (pe eA N) hy (Nat.le_add_left _ _)
        (Nat.le_add_right _ _) haA
    have hfuel : pe b (bIn (Fimg n f (mlen q n) u) N w (Ld q n) aA).length <= pe e n := by
      show _ <= pe (comp b (comp (zB cl eA) (LdS q))) n + pe (comp eA (LdS q)) n
      rw [pe_comp, pe_comp]
      exact Nat.le_trans (pe_mono _ _ (Nat.le_trans hlen (pe_mono _ _ (hN n w.length hn) (zB cl eA))) b)
        (Nat.le_add_right _ _)
    have hrun := RMN.fuel_mono D _ _ _ _ (hD _ hz) hfuel
    -- A's run with the cut advice
    have hfp : enc (tr N) (Fimg n f (mlen q n) u ++ w) = FP q f (u ++ w) := (fp_app q f n u w hu hn).symm
    have loc : RMN.run A (pe eA N) (enc (FP q f (u ++ w)) aA) = RMN.run A (pe eA N) (enc (FP q f (u ++ w)) advA) :=
      Found.Owf141.frun_local A.1 A.2 (pe eA N) _ _
        ((Found.Owf158.tk_eq _ _).trans ((Found.Owf166.pfx_eq (pe eA N + 1) advA _).trans (Found.Owf158.tk_eq _ _).symm))
    have hA' : invOut (FP q f) (u ++ w) (RMN.run A (pe eA N) (enc (FP q f (u ++ w)) advA)) = true := hA
    show Found.Owf18.okT n (mlen q n) f u (RMN.run D (pe e n) (enc (Fimg n f (mlen q n) u)
      (enc (tr N) (enc w (enc (tr (Ld q n)) (enc aA [])))))) = true
    have hb : enc (Fimg n f (mlen q n) u) (enc (tr N) (enc w (enc (tr (Ld q n)) (enc aA [])))) =
      bIn (Fimg n f (mlen q n) u) N w (Ld q n) aA := rfl
    rw [hb, hrun]
    have ho : bOut A eA (bIn (Fimg n f (mlen q n) u) N w (Ld q n) aA) =
        tk (Ld q n) (optL (RMN.run A (pe eA N) (enc (FP q f (u ++ w)) advA))) := by
      unfold bOut
      rw [b0, b1, b2, b3, b4, tr_len, tr_len, hfp, loc]
    rw [ho]
    cases hr : RMN.run A (pe eA N) (enc (FP q f (u ++ w)) advA) with
    | none =>
      rw [hr] at hA'
      cases hA'
    | some z =>
      rw [hr] at hA'
      have hq : FP q f z = FP q f (u ++ w) := beqL_eq _ _ hA'
      have ⟨h1, h2⟩ := fp_inv q f lf hlf n u w z hu hn hq
      show (Nat.beq (tk (Ld q n) z).length (n * mlen q n) && beqL (Fimg n f (mlen q n) (tk (Ld q n) z))
        (Fimg n f (mlen q n) u)) = true
      rw [h1, h2, beqL_refl]
      show (Nat.beq (n * mlen q n) (n * mlen q n) && true) = true
      rw [Found.Owf18.beq_self]
      rfl

end Found.Owf332

#print axioms Found.Owf332.b0
#print axioms Found.Owf332.b1
#print axioms Found.Owf332.b2
#print axioms Found.Owf332.b3
#print axioms Found.Owf332.b4
#print axioms Found.Owf332.tup_bIn
#print axioms Found.Owf332.cf_pkB
#print axioms Found.Owf332.inner_le
#print axioms Found.Owf332.cf_bOut
#print axioms Found.Owf332.m_le_ld
#print axioms Found.Owf332.ldS_val
#print axioms Found.Owf332.zB_le
#print axioms Found.Owf332.dp_law_rmn
