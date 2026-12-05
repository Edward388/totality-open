/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 441. found/Owf441 -- one copied tail of the closing theorem
  (T332, Liu--Pass forward for general one-way functions, B6-f 24).

  HybOK is the conclusion of Owf434.step_hybW after its threshold.  For m with
  nOf (Nl kI) N = n' + 1 (N = (spl m).2, N' = Np N = n' + ((n'+1) n' + (lgC n' + r1))) and a tail
  w of e(m) = N - N' bits, the advice word W = <g0, 1^d, Wv b m w adv> carries the guess, the
  copied tail and the decider's parameters; the hybrid bound for W (fuel from Owf440.fuel_ok), the
  parameters of the chosen layer (Owf432) and Owf429.fwd_errs, applied to the decoder Rw of the
  tail (Owf437) and the decider's answers outL (those of outW on strings of length N' + 1),
  bound the layer by the errors of the decider on the strings x ++ w:
    * HybOK, outL, outL_at, outL_off, per_tail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf440

namespace Found.Owf441

open Found.Pnp3 (PE pe pe_mono comp pe_comp)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf292 (hit kOf)
open Found.Owf300 (spl spl_inv)
open Found.Owf342 (okB errB)
open Found.Owf364 (ql)
open Found.Owf387 (hh)
open Found.Owf391 (q6)
open Found.Owf393 (adv)
open Found.Owf394 (layF)
open Found.Owf420 (Gz)
open Found.Owf436 (Np)

def HybOK (f : List Bool -> List Bool) (Lf : Nat -> Nat) (jf : Nat -> Nat) (dP : PE) (mF GF : Nat -> Nat)
    (Tb : List Bool -> Bool) (b0 b e : PE) (n0 : Nat) : Prop :=
  forall n r1 : Nat, forall WF : List Bool, Found.Owf226.IsTupF 3 WF ->
      n0 <= n + ((n + 1) * n + (lgC n + r1)) -> nOf (Nl kI) (n + ((n + 1) * n + (lgC n + r1))) = n ->
      mF n + GF n <= n + 1 -> pow2 (mF n + GF n) <= pe dP n * pow2 (jf n) -> mF n + GF n <= pow2 (lgC n) ->
      (forall U u : List Bool, U.length = GF n ->
        u.length = n + (((n + 1) * n + (lgC n + r1)) + (Lf n + ((n + 1) + ((n + ((n + 1) * n + (lgC n + r1))) + 1))) + 1) ->
        pe b0 (encN (adv n ((n + 1) * n + (lgC n + r1)) (Lf n) ((n + 1) * n) (lgC n) (mF n + GF n)
          (pow2 (lgC n)) U WF) u).length <= pe b (n + ((n + 1) * n + (lgC n + r1)))) ->
      hh (fun x s2 z p v => Tb (q6 (f x) s2 z p v WF)) (layF f jf n) n r1 ((n + 1 - (mF n + GF n)) * n) (mF n) (GF n)
          (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) (GF n) * pow2 (GF n) *
          ((pe e (n + ((n + 1) * n + (lgC n + r1))) + 2) + (pe e (n + ((n + 1) * n + (lgC n + r1))) + 2)) <=
        hh (fun x s2 z p v => Tb (q6 (f x) s2 z p v WF)) (layF f jf n) n r1 ((n + 1 - (mF n + GF n)) * n) (mF n) (GF n)
          (pow2 n * pow2 ((n + 1) * n + (lgC n + r1))) 0 *
          ((pe e (n + ((n + 1) * n + (lgC n + r1))) + 2) + (pe e (n + ((n + 1) * n + (lgC n + r1))) + 2)) +
        pow2 (GF n) * (pow2 (n + ((n + 1) * n + (lgC n + r1))) * pow2 (n + ((n + 1) * n + (lgC n + r1))) * 2)

def outL (out : List Bool -> Option (List Bool)) (N' : Nat) (x : List Bool) : Option (List Bool) :=
  match Nat.beq x.length (N' + 1) with
  | true => out x
  | false => none

theorem outL_at (out : List Bool -> Option (List Bool)) (N' : Nat) (x : List Bool) (hx : x.length = N' + 1) :
    outL out N' x = out x := by
  unfold outL
  rw [hx, Found.Owf316.beq_refl']

theorem outL_off (kv : List Bool -> Nat) (out : List Bool -> Option (List Bool)) (N' : Nat) (x : List Bool)
    (h : okB kv (outL out N') x = true) : x.length = N' + 1 := by
  cases e : Nat.beq x.length (N' + 1) with
  | true => exact Found.Pnp2.beq_eq _ _ e
  | false =>
    unfold okB outL at h
    rw [e] at h
    exact absurd h (fun h' => Bool.noConfusion h')

def eF : PE := .mul (.c 32) (.mul (.add .x (.c 2)) (.add .x (.c 2)))

theorem e16 (n N : Nat) (hn : n <= N) : 16 * (n + 1) * pow2 (lgC n) <= pe eF N + 2 := by
  have hpw : pow2 (lgC n) <= 2 * (n + 2) := by
    have h := Found.Owf123.dl_le n
    refine Found.Pnp101.cancel_r (Nat.le_succ 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ 2)) (Nat.le_trans h ?_))
    exact Nat.le_of_eq (by generalize n + 2 = a; lib_nat)
  refine Nat.le_trans (Nat.mul_le_mul_left _ hpw) (Nat.le_trans ?_ (Nat.le_add_right _ 2))
  show 16 * (n + 1) * (2 * (n + 2)) <= 32 * ((N + 2) * (N + 2))
  have h1 : (n + 1) * (n + 2) <= (N + 2) * (N + 2) :=
    Nat.mul_le_mul (Nat.le_trans (Nat.succ_le_succ hn) (Nat.le_succ _)) (Nat.add_le_add_right hn 2)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left 32 h1)
  generalize n + 1 = a
  generalize n + 2 = c
  lib_nat

theorem errL (R : List Bool -> Option (List Bool)) (G : List Bool -> List Bool) (N N' : Nat)
    (out : List Bool -> Option (List Bool)) (w x : List Bool) (hx : x.length = N' + 1) :
    errB (kOf (Found.Owf437.Rw G N') N') (outL (Found.Owf437.outW R G N N' out w) N') x =
      errB (kOf R N) out (x ++ w) := by
  have e1 : errB (kOf (Found.Owf437.Rw G N') N') (outL (Found.Owf437.outW R G N N' out w) N') x =
      errB (kOf (Found.Owf437.Rw G N') N') (Found.Owf437.outW R G N N' out w) x := by
    unfold errB okB
    rw [outL_at _ _ x hx]
  rw [e1]
  exact Found.Owf437.err_w R G N N' out w x

theorem per_tail (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (I : List Found.Pnp20.Ins) (Q : PE)
    (hI : forall m d, d.length <= m -> Found.Owf301.Rdec I Q m d = some (Found.Owf436.GP f d))
    (D : RMN.Prog) (b b0 : PE) (n0 : Nat)
    (hH : HybOK f Lf (Found.Owf431.jb f) Found.Owf432.cH (fun n => Found.Owf432.mP (Found.Owf431.jb f n))
      (fun n => Found.Owf432.GP n) (Found.Owf421.TbZ (Found.Owf438.Tg D b)) b0 (Found.Owf440.bF b0 cf b) eF n0)
    (m n' r1 : Nat) (adv' : List Bool) (ha : adv'.length <= pe b m + 1)
    (hNp : Np (spl m).2 = n' + ((n' + 1) * n' + (lgC n' + r1)))
    (h0 : n0 <= n' + ((n' + 1) * n' + (lgC n' + r1)))
    (hnN : nOf (Nl kI) (n' + ((n' + 1) * n' + (lgC n' + r1))) = n')
    (hLn : Lf n' <= n') (hfib : forall x : List Bool, x.length = n' -> pow2 13 <= Found.Owf360.fib f n' x)
    (hhigh : pow2 (Found.Owf431.jb f n') * (pe Found.Owf432.cH n' + 2) <= pow2 n')
    (hm : m <= 12 * (n' + ((n' + 1) * n' + (lgC n' + r1))) + 19)
    (w : List Bool) (hw : w.length = Found.Owf438.eN m) :
    57 * (count (fun x => ql f n' (Found.Owf431.jb f n') (f x)) (allBits n') *
      Found.Owf416.Rv n' (Found.Owf432.mP (Found.Owf431.jb f n')) (Found.Owf432.GP n')
        (n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n')) r1) <=
    64 * (2 * (1 + 2 * 63) * count (fun x => errB (kOf (Found.Owf301.Rdec I Q m) (spl m).2)
      (Found.Owf355.outD D b m adv') (x ++ w)) (allBits (n' + ((n' + 1) * n' + (lgC n' + r1)) + 1))) := by
  have h12 := Found.Owf431.jb_ge f n' hfib
  have hc := Found.Owf431.jb_big f n' hfib
  have hmG := Found.Owf432.mG n' (Found.Owf431.jb f n') h12
  have hKle : Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n' <= n' := by
    rw [hmG]; exact Found.Owf432.K_le n' _ hhigh
  have hKd := Found.Owf432.Kd n' _ hKle
  have ⟨g0, hg0, hK⟩ := Found.Owf439.g0_ex n' _ (Nat.le_succ_of_le hKle)
  have hWF : Found.Owf226.IsTupF 3 (Found.Owf391.t3 g0 (tr (n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') +
      Found.Owf432.GP n'))) (Found.Owf438.Wv b m w adv')) :=
    Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro))
  have hSH := hH n' r1 _ hWF h0 hnN (Nat.le_succ_of_le hKle)
    (by rw [hmG]; exact Found.Owf432.K_pw n' _)
    (Nat.le_trans (Nat.le_succ_of_le hKle) (Nat.le_of_lt (Found.Owf123.lgC_big n')))
    (fun U u hU hu => Found.Owf440.fuel_ok b0 cf b n' ((n' + 1) * n' + (lgC n' + r1)) _ (Lf n') _ m _ U g0 w adv' u
      rfl (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (Nat.le_trans (hLf n') (pe_mono _ _ (Nat.le_add_right _ _) cf)) (Nat.le_succ_of_le hKle) hU hu hm
      (Found.Owf379.sub_le' _ _) hg0 hw ha)
  have hNe : (spl m).2 = (n' + ((n' + 1) * n' + (lgC n' + r1))) + Found.Owf438.eN m := by
    have := Found.Owf379.sub_ok _ _ (Found.Owf436.Np_le (spl m).2)
    show (spl m).2 = _ + ((spl m).2 - Np (spl m).2)
    rw [hNp] at this ⊢
    exact this.symm
  have hR' : forall d, d.length <= (spl m).2 -> Found.Owf301.Rdec I Q m d = some (Found.Owf436.GP f d) :=
    fun d hd => hI m d (Nat.le_trans hd (Found.Owf353.N_le m))
  have hsp : forall u v, u.length = n' + ((n' + 1) * n' + (lgC n' + r1)) -> v.length = Found.Owf438.eN m ->
      Found.Owf436.GP f (u ++ v) = Gz f u ++ v := fun u v hu hv =>
    Found.Owf436.GP_split f (spl m).2 u v (hu.trans hNp.symm) (by rw [Found.Owf37.len_app, hu, hv, <- hNe])
  have hfe := Found.Owf429.fwd_errs f n' (Found.Owf432.mP (Found.Owf431.jb f n')) (Found.Owf432.GP n')
    (n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n')) (Lf n')
    ((n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n')) * n' -
      (n' + 1 - (Found.Owf432.mP (Found.Owf431.jb f n') + Found.Owf432.GP n')) * Lf n')
    r1 (Found.Owf431.jb f n') (pe eF (n' + ((n' + 1) * n' + (lgC n' + r1))) + 2) (Found.Owf438.Tg D b)
    (Found.Owf438.Wv b m w adv') g0 (Found.Owf437.Rw (Gz f) (n' + ((n' + 1) * n' + (lgC n' + r1))))
    (outL (Found.Owf437.outW (Found.Owf301.Rdec I Q m) (Gz f) (spl m).2 (n' + ((n' + 1) * n' + (lgC n' + r1)))
      (Found.Owf355.outD D b m adv') w) (n' + ((n' + 1) * n' + (lgC n' + r1))))
    rfl hKd (Found.Owf432.split_n n' _ _ hKd) (Found.Owf432.pow_n n' _ _ hKd) (hlf n') hLn
    (Found.Owf379.sub_ok _ _ (Nat.mul_le_mul_left _ hLn))
    (by show nOf (Nl kI) ((n' + (n' + 1) * n') + (lgC n' + r1)) = n'; rw [Nat.add_assoc]; exact hnN)
    hg0 hK (Nat.le_succ_of_le hKle)
    (by
      show Found.Owf432.mP (Found.Owf431.jb f n') + 12 <= Found.Owf431.jb f n'
      unfold Found.Owf432.mP
      rw [Nat.add_comm, Found.Owf379.sub_ok _ _ h12]
      exact Nat.le_refl _)
    (by
      rw [hmG]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 13) _) (Nat.le_add_right _ _))
    (Found.Owf432.Kl_ok n' (Found.Owf431.jb f n') _ _ (by rw [<- hmG]; exact hKd) hc)
    (Nat.le_add_left 1 _)
    (Found.Owf432.P_ok n' _ _ _ r1 _ _ (Found.Owf432.split_n n' _ _ hKd) hc
      (e16 n' _ (Nat.le_add_right _ _)))
    hSH
    (fun x hok => by
      have hx := outL_off _ _ _ x hok
      have hok' := hok
      unfold okB at hok'
      rw [outL_at _ _ x hx] at hok'
      rw [Found.Owf438.Tg_val D b m x w adv' hw ha]
      exact Found.Owf437.ok_w (Found.Owf301.Rdec I Q m) (Found.Owf436.GP f) (Gz f) (spl m).2 _ (Found.Owf438.eN m)
        hNe hR' (Found.Owf436.len_GP f) (Found.Owf420.len_Gz f) hsp (Found.Owf355.outD D b m adv')
        (Found.Owf354.testT D b m adv') (fun z hz => Found.Owf355.t_ok D b m adv' _ z hz) w x hx hw hok')
    (fun x dd hx hd h => Found.Owf437.hR_w (Gz f) _ x dd hx hd h)
    (fun s hs => Found.Owf437.hG_w (Gz f) _ s hs)
  refine Nat.le_trans hfe (Nat.le_of_eq ?_)
  refine congrArg (fun t => 64 * (2 * (1 + 2 * 63) * t)) ?_
  exact Found.Owf3.count_ext_len _ _ _ (fun x hx => errL _ _ _ _ _ w x hx)

end Found.Owf441

#print axioms Found.Owf441.outL_at
#print axioms Found.Owf441.outL_off
#print axioms Found.Owf441.e16
#print axioms Found.Owf441.errL
#print axioms Found.Owf441.per_tail
