/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 393. found/Owf393 -- a step distinguisher program that meets the step specification
  (T332, Liu--Pass forward for general one-way functions, C2e (b4) 5).

  Let Tb be a test on 6-tuples that is computed (as a bit).  The program Dst runs Owf391.out and
  then Tb; on the advice a = adv n S Lf H L mG 2^L U W (so that encN a u = dI u ...) and with fuel
  t >= pe b0 |encN a u| its answer on the FG output of x ++ (hc ++ (g ++ s2)), followed by
  (rx ++ r') ++ [b'], is Tb <f x, s2, zOf, JA .., bits, W> (Owf392.out_val).  Hence the distinguisher
  d u = acc RMN Dst t (encN a u) meets Owf388.Spec for Tz x s2 z p v = Tb <f x, s2, z, p, v, W>:
    * IsQ6, cf_tb, dist_run: the program and its answer on IsD;
    * adv, fg_y: the FG output with the tail is Owf392.yOf; len_y;
    * spec_D: Spec d (FG (kfG lgC) f) Tz lay n L r1 m G U.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf392
import found.Owf354

namespace Found.Owf393

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf3 (acc)
open Found.Owf7 (xb)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf)
open Found.Owf58 (ones Nl)
open Found.Owf81 (padTo kI)
open Found.Owf91 (FG)
open Found.Owf99 (valB cl)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf219 (CompF cf_comp)
open Found.Owf226 (IsTupF)
open Found.Owf272 (pk)
open Found.Owf305 (bitv)
open Found.Owf384 (win)
open Found.Owf388 (Spec tl aOf ROf zOf)
open Found.Owf391 (dI IsD out cf_out q6)
open Found.Owf392 (sOf yOf zIn out_val isD_at)

def IsQ6 (q : List Bool) : Prop :=
  Exists fun A => Exists fun B => Exists fun C => Exists fun D => Exists fun E => Exists fun F => q = q6 A B C D E F /\ IsTupF 3 F

section
variable (Tb : List Bool -> Bool) (hT : CompF IsQ6 (fun q => tr (bitv (Tb q))))
include hT

theorem cf_tb : CompF IsD (fun z => tr (bitv (Tb (out z)))) :=
  cf_comp IsD IsQ6 out _ cf_out hT (fun z h => by
    have ⟨y, n, S, Lf, H, L, mG, U, W, hz, _, hW⟩ := h
    refine Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro (pk 9 z)
      (And.intro rfl ?_))))))
    rw [hz, Found.Owf391.e9]
    exact hW)

theorem dist_run : Exists fun Dst : RMN.Prog => Exists fun b0 : PE =>
    forall z t, IsD z -> pe b0 z.length <= t -> acc RMN Dst t z = Tb (out z) := by
  have ⟨Dst, b0, h⟩ := Found.Owf310.comp_runP IsD _ (cf_tb Tb hT)
  refine Exists.intro Dst (Exists.intro b0 (fun z t hz ht => ?_))
  have hr := RMN.fuel_mono Dst _ t _ _ (h z hz) ht
  show Found.Owf3.bitOut (RMN.run Dst t z) = _
  rw [hr]
  exact Found.Owf354.bit_tr _
end

def adv (n S Lf H L mG pw : Nat) (U W : List Bool) : List Bool :=
  enc (tr n) (enc (tr S) (enc (tr Lf) (enc (tr H) (enc (tr L) (enc (tr mG) (enc (tr pw) (enc U (enc W []))))))))

theorem enc_adv (u : List Bool) (n S Lf H L mG pw : Nat) (U W : List Bool) :
    encN (adv n S Lf H L mG pw U W) u = dI u n S Lf H L mG pw U W := rfl

theorem assoc5 (O s a b R : List Bool) :
    (O ++ false :: (s ++ (a ++ b))) ++ R = O ++ false :: (s ++ (a ++ (b ++ R))) := by
  rw [Found.Owf13.app_assoc']
  show O ++ false :: ((s ++ (a ++ b)) ++ R) = _
  rw [Found.Owf13.app_assoc', Found.Owf13.app_assoc']

theorem fg_y (f : List Bool -> List Bool) (x hc g s2 rx r' : List Bool) (b' : Bool) (n L r1 : Nat)
    (hx : x.length = n) (hh : hc.length = (n + 1) * n) (hg : g.length = L) (hs : s2.length = r1)
    (hnN : nOf (Nl kI) (n + ((n + 1) * n + (L + r1))) = n) (hL : lgC n = L) (hk : valB g <= n + 1) :
    FG (kfG lgC) f (x ++ (hc ++ (g ++ s2))) ++ ((rx ++ r') ++ [b']) = yOf x hc g s2 (f x) rx r' b' n := by
  have hw : (x ++ (hc ++ (g ++ s2))).length = n + ((n + 1) * n + (L + r1)) := by
    rw [Found.Owf140.lenB_app, hx, <- Found.Owf392.len_s hc g s2 n L r1 hh hg hs]
    rfl
  have hn : nOf (Nl kI) (x ++ (hc ++ (g ++ s2))).length = n := by rw [hw, hnN]
  have hK : kfG lgC n (hc ++ (g ++ s2)) = valB g := by
    rw [Found.Owf110.kfG_at lgC n hc g s2 hh (by rw [hg, hL])]
    exact Found.Owf99.cl_eq _ _ hk
  unfold FG
  rw [hn, tk_app' n x _ hx, dp_app' n x _ hx]
  unfold Found.Owf91.hG
  rw [hK]
  exact assoc5 _ _ _ _ _

theorem len_ones : forall n : Nat, (ones n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_ones n)

theorem len_y (x hc g s2 fx rx r' : List Bool) (b' : Bool) (n Lf L r1 : Nat)
    (hh : hc.length = (n + 1) * n) (hg : g.length = L) (hs : s2.length = r1) (hf : fx.length = Lf)
    (hrx : rx.length = n) (hr : r'.length = (n + 1) * n + (L + r1)) (hk : valB g <= n + 1) :
    (yOf x hc g s2 fx rx r' b' n).length =
      n + (((n + 1) * n + (L + r1)) + (Lf + ((n + 1) + ((n + ((n + 1) * n + (L + r1))) + 1))) + 1) := by
  have hsl := Found.Owf392.len_s hc g s2 n L r1 hh hg hs
  have hpl : (padTo (n + 1) (rT (valB g) x (sOf hc g s2))).length = n + 1 :=
    Found.Owf81.len_padTo _ _ (Nat.le_trans (Found.Owf146.len_rT_le _ _ _) hk)
  unfold yOf
  rw [Found.Owf140.lenB_app, len_ones]
  show n + ((sOf hc g s2 ++ (fx ++ (padTo (n + 1) (rT (valB g) x (sOf hc g s2)) ++ ((rx ++ r') ++ [b'])))).length + 1) = _
  rw [Found.Owf140.lenB_app, Found.Owf140.lenB_app, Found.Owf140.lenB_app, Found.Owf140.lenB_app,
    Found.Owf140.lenB_app, hsl, hf, hpl, hrx, hr]
  rfl

theorem spec_D (Tb : List Bool -> Bool) (Dst : RMN.Prog) (b0 : PE)
    (hD : forall z t, IsD z -> pe b0 z.length <= t -> acc RMN Dst t z = Tb (out z))
    (f : List Bool -> List Bool) (lay : List Bool -> Bool) (n Lf L r1 m G t : Nat) (U W : List Bool)
    (hW : IsTupF 3 W)
    (hlf : forall x : List Bool, x.length = n -> (f x).length = Lf)
    (hnN : nOf (Nl kI) (n + ((n + 1) * n + (L + r1))) = n) (hL : lgC n = L) (hmn : m + G <= n + 1)
    (hfuel : forall u : List Bool,
      u.length = n + (((n + 1) * n + (L + r1)) + (Lf + ((n + 1) + ((n + ((n + 1) * n + (L + r1))) + 1))) + 1) ->
      pe b0 (encN (adv n ((n + 1) * n + (L + r1)) Lf ((n + 1) * n) L (m + G) (pow2 L) U W) u).length <= t) :
    Spec (fun u => acc RMN Dst t (encN (adv n ((n + 1) * n + (L + r1)) Lf ((n + 1) * n) L (m + G) (pow2 L) U W) u))
      (FG (kfG lgC) f) (fun x s2 z p v => Tb (q6 (f x) s2 z p v W)) lay n L r1 m G U := by
  intro x hc g s2 rx r' hx hh hg hs _ hw hrx hr' b'
  have ⟨_, hk1⟩ := Found.Owf388.win_k m G (valB g) hw
  have hk : valB g <= n + 1 := Nat.le_trans (Nat.le_succ _) (Nat.le_trans hk1 hmn)
  have hsl := Found.Owf392.len_s hc g s2 n L r1 hh hg hs
  have hr : r'.length = (n + 1) * n + (L + r1) := by rw [hr', <- hsl]; rfl
  show acc RMN Dst t (encN _ (FG (kfG lgC) f (x ++ (hc ++ (g ++ s2))) ++ ((rx ++ r') ++ [b']))) = _
  rw [fg_y f x hc g s2 rx r' b' n L r1 hx hh hg hs hnN hL hk, enc_adv]
  have hz := (isD_at x hc g s2 (f x) rx r' U W b' n Lf L r1 (m + G) hh hg hs hW).1
  show acc RMN Dst t (zIn x hc g s2 (f x) rx r' U W b' n Lf L r1 (m + G)) = _
  rw [hD _ t hz ?_]
  · show Tb (out (zIn x hc g s2 (f x) rx r' U W b' n Lf L r1 (m + G))) = _
    rw [out_val x hc g s2 (f x) rx r' U W b' n Lf L r1 (m + G) hx hh hg hs (hlf x hx) hrx hr hk1 hmn hW]
    rfl
  · exact hfuel _ (len_y x hc g s2 (f x) rx r' b' n Lf L r1 hh hg hs (hlf x hx) hrx hr hk)

end Found.Owf393

#print axioms Found.Owf393.cf_tb
#print axioms Found.Owf393.dist_run
#print axioms Found.Owf393.enc_adv
#print axioms Found.Owf393.assoc5
#print axioms Found.Owf393.fg_y
#print axioms Found.Owf393.len_ones
#print axioms Found.Owf393.len_y
#print axioms Found.Owf393.spec_D
