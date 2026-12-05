/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 421. found/Owf421 -- the test on 6-tuples for the generator Gz
  (T332, Liu--Pass forward for general one-way functions, B6-f 4).

  As Owf395 with the second hash read from z: for a bit test Tg on pairs and W = <gW, 1^dd, Wt>,
      TbZ <fx, s2, z, h, v, W> = Tg <((h ++ z) ++ (gW ++ s2)) ++ (v ++ rT dd fx z), Wt>,
  computed when Tg is; with v = rT K x h it is Tg on the generator output Gz f (Owf420.Gz_at).
    * smpZ, TbZ, cf_TbZ, TbZ_val, gz_smp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf420

namespace Found.Owf421


open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (padTo kI)
open Found.Owf99 (valB cl)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf305 (bitv)
open Found.Owf325 (pk0 pkS)
open Found.Owf387 (hh)
open Found.Owf391 (q6 t3)
open Found.Owf395 (s0 s1 s2' s3 s4 s5 w0 w1 w2 cf_pkQ cf_pkW)
open Found.Owf393 (IsQ6)

def smpZ (q : List Bool) : List Bool :=
  ((pk 3 q ++ pk 2 q) ++ (pk 0 (pk 5 q) ++ pk 1 q)) ++ (pk 4 q ++ rT (pk 1 (pk 5 q)).length (pk 0 q) (pk 2 q))

def TbZ (Tg : List Bool -> Bool) (q : List Bool) : Bool := Tg (enc (smpZ q) (enc (pk 2 (pk 5 q)) []))

theorem cf_TbZ (Tg : List Bool -> Bool) (hTg : CompF Found.Owf222.IsP (fun y => tr (bitv (Tg y)))) :
    CompF IsQ6 (fun q => tr (bitv (TbZ Tg q))) := by
  have c0 := cf_pkQ 0 5 rfl
  have c1 := cf_pkQ 1 4 rfl
  have c2 := cf_pkQ 2 3 rfl
  have c3 := cf_pkQ 3 2 rfl
  have c4 := cf_pkQ 4 1 rfl
  have d0 := cf_pkW 0 2 rfl
  have d1 := cf_pkW 1 1 rfl
  have d2 := cf_pkW 2 0 rfl
  have cL : CompF IsQ6 (fun q => tr (pk 1 (pk 5 q)).length) :=
    cf_comp IsQ6 (fun _ => True) _ _ d1 (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cR : CompF IsQ6 (fun q => rT (pk 1 (pk 5 q)).length (pk 0 q) (pk 2 q)) := by
    have cIn : CompF IsQ6 (fun q => t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 2 q)) :=
      cf_cons2 IsQ6 _ _ cL (cf_cons2 IsQ6 _ _ c0 (cf_cons2 IsQ6 _ _ c2 (Found.Owf222.cf_nil IsQ6)))
    have c := cf_comp IsQ6 Found.Owf224.IsRT _ _ cIn Found.Owf224.cf_rT (fun _ _ =>
      Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
    exact cf_ext IsQ6 _ _ c (fun q _ => by
      show rT (pk 1 (pk 5 q)).length (pk 0 q) (pk 2 q) =
        rT (Found.Owf219.fE (t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 2 q))).length
          (Found.Owf219.fE (Found.Owf219.sE (t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 2 q))))
          (Found.Owf219.fE (Found.Owf219.sE (Found.Owf219.sE (t3 (tr (pk 1 (pk 5 q)).length) (pk 0 q) (pk 2 q)))))
      unfold t3
      rw [Found.Owf219.sE_enc, Found.Owf219.sE_enc, Found.Owf219.fE_enc, Found.Owf219.fE_enc,
        Found.Owf219.fE_enc, tr_len])
  have cS : CompF IsQ6 smpZ :=
    cf_app2 IsQ6 _ _ (cf_app2 IsQ6 _ _ (cf_app2 IsQ6 _ _ c3 c2) (cf_app2 IsQ6 _ _ d0 c1)) (cf_app2 IsQ6 _ _ c4 cR)
  have cP : CompF IsQ6 (fun q => enc (smpZ q) (enc (pk 2 (pk 5 q)) [])) :=
    cf_cons2 IsQ6 _ _ cS (cf_cons2 IsQ6 _ _ d2 (Found.Owf222.cf_nil IsQ6))
  exact cf_comp IsQ6 Found.Owf222.IsP _ _ cP hTg (fun _ _ => Exists.intro _ (Exists.intro _ rfl))

theorem TbZ_val (Tg : List Bool -> Bool) (fx s2 z h v gW Wt : List Bool) (dd : Nat) :
    TbZ Tg (q6 fx s2 z h v (t3 gW (tr dd) Wt)) =
      Tg (enc (((h ++ z) ++ (gW ++ s2)) ++ (v ++ rT dd fx z)) (enc Wt [])) := by
  unfold TbZ smpZ
  rw [s0, s1, s2', s3, s4, s5, w0, w1, w2, tr_len]

theorem gz_smp (f : List Bool -> List Bool) (Tg : List Bool -> Bool) (n r1 K : Nat) (x h z gW s2 Wt : List Bool)
    (hx : x.length = n) (hh : h.length = K * n) (hz : z.length = (n + 1 - K) * n) (hg : gW.length = lgC n)
    (hs2 : s2.length = r1) (hK : valB gW = K) (hKn : K <= n + 1) (hfx : (f x).length <= n)
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    TbZ Tg (q6 (f x) s2 z h (rT K x h) (t3 gW (tr (n + 1 - K)) Wt)) =
      Tg (enc (Found.Owf420.Gz f (x ++ ((h ++ z) ++ (gW ++ s2)))) (enc Wt [])) := by
  rw [TbZ_val, Found.Owf420.Gz_at f n r1 K x h z gW s2 hx hh hz hg hs2 hK hKn hfx hn, Found.Owf140.app_assoc']

end Found.Owf421

#print axioms Found.Owf421.cf_TbZ
#print axioms Found.Owf421.TbZ_val
#print axioms Found.Owf421.gz_smp
