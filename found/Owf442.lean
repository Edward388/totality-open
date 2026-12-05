/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 442. found/Owf442 -- a one-way function makes the description threshold hard on
  average (T332, the forward direction of Liu--Pass for general one-way functions).

  For f computed, length-regular with |f x| <= cf(|x|), strongly one-way, with |f x| <= |x| and
  fibres of at least 2^13 points from some length on: the padded generator (Owf436) has a fixed
  decoder (I, Q).  For a decider D with advice bound b, the hybrid step (Owf434) for the test of
  Owf438 and no_heavy (Owf418) give thresholds; for m past 3 Nl(T+1) + 1, N = (spl m).2 has
  nOf N = n' + 1 with n' >= T, each copied tail gives Owf441.per_tail, the tails add up to the
  errors at length N + 1 (sum_tails, Owf355.err_eq), and Owf439.fin_arith gives
      2^m + 1 <= #errK (qF(m) + 1).
  Any computed, length-regular, strongly one-way g is turned into such an f by Owf433.fP.
    * sum_tails, N_up, m_up, owf_kt_core;
    * owf_kt: StrongOW g gives Exists I Q q, KtAvgHardB I Q q.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf441

namespace Found.Owf442

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf300 (spl spl_inv)
open Found.Owf364 (ql)
open Found.Owf436 (Np)

theorem sum_tails (h : List Bool -> Bool) (a e : Nat) :
    sumL (fun w => count (fun x => h (x ++ w)) (allBits a)) (allBits e) = count h (allBits (a + e)) := by
  rw [Found.Owf8.count_split e a]
  have e1 : sumL (fun w => count (fun x => h (x ++ w)) (allBits a)) (allBits e) =
      sumL (fun w => sumL (fun x => bv (h (x ++ w))) (allBits a)) (allBits e) :=
    Found.Owf18.sumL_congr_mem _ _ _ (fun w _ => (Found.Owf10.sumL_bv _ _).symm)
  rw [e1, <- Found.Owf14.sumL_swap]
  exact Found.Owf18.sumL_congr_mem _ _ _ (fun x _ => Found.Owf10.sumL_bv _ _)

/-- With nOf (Nl kI) N = n' + 1, N is at most 3 Np N + 5. -/
theorem N_up (N n' : Nat) (hn : nOf (Nl kI) N = n' + 1) : N <= 3 * Np N + 5 := by
  have h1 := Found.Owf48.nOf_max (Nl kI) Found.Owf436.nl_id N
  rw [hn, Found.Owf436.nl_succ] at h1
  rw [Found.Owf436.Np_at N n' hn]
  have e : (n' + 1 + ((n' + 1 + 1) * (n' + 1) + (n' + 1 + (n' + 1) + 2)) + 1) + (2 * (n' * n') + 6 * n' + 4) =
      3 * (n' + ((n' + 1) * n' + (n' + n' + 2))) + 6 := by lib_nat
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)))

theorem m_up (m n' : Nat) (hn : nOf (Nl kI) (spl m).2 = n' + 1) : m <= 12 * Np (spl m).2 + 19 := by
  have h1 := Found.Owf345.m_le_3N m
  have h2 := N_up _ n' hn
  refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1) ?_)
  have e : 3 * (3 * Np (spl m).2 + 5) + 1 + (3 * Np (spl m).2 + 3) = 12 * Np (spl m).2 + 19 := by
    generalize Np (spl m).2 = a
    lib_nat
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)

theorem owf_kt_core (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hfc : Comp f) (hw : Found.Owf27.StrongOWa RMN encN f) (T0 : Nat) (hLn : forall n, T0 <= n -> Lf n <= n)
    (hfib : forall n, T0 <= n -> forall x : List Bool, x.length = n -> pow2 13 <= Found.Owf360.fib f n x) :
    Exists fun I : List Found.Pnp20.Ins => Exists fun Q : PE => Exists fun q : PE =>
      Found.Owf343.KtAvgHardB I Q q := by
  have ⟨I, Q, hI⟩ := Found.Owf436.dec_GP f hfc
  refine Exists.intro I (Exists.intro Q (Exists.intro Found.Owf439.qF (fun D b => ?_)))
  have ⟨b0, hS⟩ := Found.Owf434.step_hybW f hfc Lf hlf cf hLf hw (Found.Owf431.jb f) Found.Owf432.cH
    (fun n => Found.Owf432.mP (Found.Owf431.jb f n)) (fun n => Found.Owf432.GP n)
    (Found.Owf421.TbZ (Found.Owf438.Tg D b)) (Found.Owf421.cf_TbZ _ (Found.Owf438.cf_Tg D b))
  have ⟨n0h, hH⟩ := hS (Found.Owf440.bF b0 cf b) Found.Owf441.eF
  have ⟨n0nh, hnh⟩ := Found.Owf418.no_heavy f Lf hlf cf hLf hw Found.Owf432.cH
  refine Exists.intro (3 * Nl kI (n0nh + n0h + T0 + 1) + 1) (fun m hm adv => Exists.intro ((spl m).2 + 1) ?_)
  have ha : (Found.Owf141.tk (pe b m + 1) adv).length <= pe b m + 1 := Found.Owf143.tk_len _ _
  have hNb : Nl kI (n0nh + n0h + T0 + 1) <= (spl m).2 := Found.Owf345.N_big m _ hm
  have hn1 : n0nh + n0h + T0 + 1 <= nOf (Nl kI) (spl m).2 :=
    Found.Owf48.nOf_ge (Nl kI) _ _ hNb (Nat.le_trans (Found.Owf436.nl_id _) hNb)
  have ⟨n', hn'0⟩ := Found.Owf10.exists_add _ _ (Nat.le_trans (Nat.le_add_left 1 _) hn1)
  have hn' : nOf (Nl kI) (spl m).2 = n' + 1 := hn'0.symm.trans (Nat.add_comm 1 n')
  have hT : n0nh + n0h + T0 <= n' := Nat.le_of_succ_le_succ (Nat.le_trans hn1 (Nat.le_of_eq hn'))
  have hT0 : T0 <= n' := Nat.le_trans (Nat.le_add_left _ _) hT
  have hTh : n0h <= n' := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hT
  have hTnh : n0nh <= n' := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hT
  have hNp := Found.Owf436.Np_form _ n' hn'
  have hnN : nOf (Nl kI) (n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n')))) = n' := by
    rw [<- hNp]; exact Found.Owf436.nOf_Np _ n' hn'
  have hNN : n' <= n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n'))) := Nat.le_add_right _ _
  have hfib' := hfib n' hT0
  have hc := Found.Owf431.jb_big f n' hfib'
  have hhigh := Found.Owf439.high_ok f n' (Found.Owf431.jb f n') Found.Owf432.cH (hnh n' hTnh) hc
  have hmu : m <= 12 * (n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n')))) + 19 := by
    rw [<- hNp]; exact m_up m n' hn'
  have hpt := fun (w : List Bool) (hw' : InL w (allBits (Found.Owf438.eN m))) =>
    Found.Owf441.per_tail f Lf hlf cf hLf I Q hI D b b0 n0h hH m n' (n' + n' + 2 - lgC n')
      (Found.Owf141.tk (pe b m + 1) adv) ha hNp (Nat.le_trans hTh hNN) hnN (hLn n' hT0) hfib' hhigh hmu w
      (allBits_len _ w hw')
  -- the layer parameters again
  have h12 := Found.Owf431.jb_ge f n' hfib'
  have hmG := Found.Owf432.mG n' (Found.Owf431.jb f n') h12
  have hKle : Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n' <= n' := by
    rw [hmG]; exact Found.Owf432.K_le n' _ hhigh
  have hKd := Found.Owf432.Kd n' _ hKle
  have hR := Found.Owf432.R_eq n' _ _ _ (n' + n' + 2 - lgC n') (Found.Owf432.split_n n' _ _ hKd)
  -- summing the tails
  let K0 := 64 * (2 * (1 + 2 * 63))
  have hsum0 : sumL (fun _ => 57 * (count (fun x => ql f n' (Found.Owf431.jb f n') (f x)) (allBits n') *
      Found.Owf416.Rv n' (Found.Owf432.mP (Found.Owf431.jb f n')) (Found.Owf432.GP n')
        (n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n')) (n' + n' + 2 - lgC n')))
      (allBits (Found.Owf438.eN m)) <=
      sumL (fun w => count (fun x => Found.Owf342.errB (Found.Owf292.kOf (Found.Owf301.Rdec I Q m) (spl m).2)
        (Found.Owf355.outD D b m (Found.Owf141.tk (pe b m + 1) adv)) (x ++ w))
        (allBits (n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n'))) + 1)) * K0) (allBits (Found.Owf438.eN m)) :=
    Found.Owf296.sumL_le _ _ _ (fun w hw' => Nat.le_trans (hpt w hw') (Nat.le_of_eq (by
      generalize count _ _ = X
      show 64 * (2 * (1 + 2 * 63) * X) = X * (64 * (2 * (1 + 2 * 63)))
      generalize (64 : Nat) = c1
      generalize (2 * (1 + 2 * 63) : Nat) = c2
      lib_nat)))
  rw [Found.Owf20.sumL_const_eq, Found.Owf8.len_allBits, Found.Owf9.sumL_mulR, sum_tails] at hsum0
  have hNe : (spl m).2 = (n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n')))) + Found.Owf438.eN m := by
    have := Found.Owf379.sub_ok _ _ (Found.Owf436.Np_le (spl m).2)
    show (spl m).2 = _ + ((spl m).2 - Np (spl m).2)
    rw [hNp] at this ⊢
    exact this.symm
  have hlen : n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n'))) + 1 + Found.Owf438.eN m = (spl m).2 + 1 := by
    rw [hNe]
    generalize n' + ((n' + 1) * n' + (lgC n' + (n' + n' + 2 - lgC n'))) = a
    generalize Found.Owf438.eN m = c
    lib_nat
  rw [hlen] at hsum0
  have eE : count (Found.Owf342.errB (Found.Owf292.kOf (Found.Owf301.Rdec I Q m) (spl m).2)
      (Found.Owf355.outD D b m (Found.Owf141.tk (pe b m + 1) adv))) (allBits ((spl m).2 + 1)) =
      count (Found.Owf317.errK I Q D b m (Found.Owf141.tk (pe b m + 1) adv)) (allBits ((spl m).2 + 1)) :=
    Found.Owf3.count_ext _ _ (fun x => (Found.Owf355.err_eq I Q D b m _ x).symm) _
  rw [eE] at hsum0
  have hsum : pow2 (Found.Owf438.eN m) * (57 * (count (fun x => ql f n' (Found.Owf431.jb f n') (f x)) (allBits n') *
      Found.Owf416.Rv n' (Found.Owf432.mP (Found.Owf431.jb f n')) (Found.Owf432.GP n')
        (n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n')) (n' + n' + 2 - lgC n'))) <=
      64 * (254 * count (Found.Owf317.errK I Q D b m (Found.Owf141.tk (pe b m + 1) adv)) (allBits ((spl m).2 + 1))) := by
    refine Nat.le_trans hsum0 (Nat.le_of_eq ?_)
    generalize count _ _ = X
    show X * (64 * (2 * (1 + 2 * 63))) = 64 * (254 * X)
    generalize (64 : Nat) = c1
    have e254 : 2 * (1 + 2 * 63) = 254 := rfl
    rw [e254]
    generalize (254 : Nat) = c2
    lib_nat
  have hlg : pow2 (lgC n') <= 2 * (n' + 2) := by
    have h := Found.Owf123.dl_le n'
    refine Found.Pnp101.cancel_r (Nat.le_succ 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ 2)) (Nat.le_trans h ?_))
    exact Nat.le_of_eq (by generalize n' + 2 = a; lib_nat)
  have hpm : pow2 m <= 2 * ((spl m).2 + 1) * pow2 (spl m).2 := by
    have e : pow2 m = pow2 (spl m).1 * pow2 (spl m).2 := by rw [<- Found.Owf5.pow2_add, (spl_inv m).1]
    rw [e]
    exact Nat.mul_le_mul_right _ (Found.Owf345.spl_up m)
  have hNm : (spl m).2 <= m := Found.Owf353.N_le m
  exact Found.Owf439.fin_arith n' (Found.Owf438.eN m) (n' + n' + 2 - lgC n') (lgC n') _ _ _ m (spl m).2 hc hR hsum hNe
    hlg hpm (Nat.le_trans hNN (Nat.le_trans (Nat.le_of_eq (hNp.symm)) (Nat.le_trans (Found.Owf436.Np_le _) hNm))) hNm

theorem owf_kt (g : List Bool -> List Bool) (Lg : Nat -> Nat) (hlg : forall n u, u.length = n -> (g u).length = Lg n)
    (cg : PE) (hLg : forall n, Lg n <= pe cg n) (hgc : Comp g) (hw : Found.Owf27.StrongOWa RMN encN g) :
    Exists fun I : List Found.Pnp20.Ins => Exists fun Q : PE => Exists fun q : PE =>
      Found.Owf343.KtAvgHardB I Q q :=
  owf_kt_core (Found.Owf433.fP g cg) (Found.Owf433.LP Lg cg) (Found.Owf433.len_fP g Lg hlg cg) cg
    (Found.Owf433.LP_bound Lg cg hLg) (Found.Owf433.comp_fP g cg hgc) (Found.Owf433.fP_strong g Lg hlg cg hLg hw)
    (pe cg 0 + 13) (fun n h => Found.Owf433.LP_le Lg cg hLg n h)
    (fun n h x hx => by
      have ⟨t, ht⟩ := Found.Owf10.exists_add 13 n (Nat.le_trans (Nat.le_add_left 13 _) h)
      rw [<- ht] at hx ⊢
      exact Found.Owf433.fib_fP g cg t x hx)

end Found.Owf442

#print axioms Found.Owf442.sum_tails
#print axioms Found.Owf442.N_up
#print axioms Found.Owf442.m_up
#print axioms Found.Owf442.owf_kt_core
#print axioms Found.Owf442.owf_kt
